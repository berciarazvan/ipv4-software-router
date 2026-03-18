#include "protocols.h"
#include "queue.h"
#include "lib.h"
#include <unistd.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <arpa/inet.h>

#define ROUTE_TABLE_SIZE 100000
#define ARP_TABLE_SIZE 100
#define ARP_REQUEST 1
#define ARP_REPLY 2
#define ROUTER_MAX_INTERFACES 4

typedef struct trie_node {
    struct trie_node *children[2];
    struct route_table_entry *route;
} trie_node;
int get_mask_length(uint32_t mask) {
    int len = 0;
    while (mask) {
        len += mask & 1;
        mask >>= 1;
    }
    return len;
}

typedef struct {
    char buf[MAX_PACKET_LEN];
    size_t len;
    int interface;
    uint32_t next_hop; 
} queued_packet;

trie_node *trie_root = NULL;
struct route_table_entry *rtable;
int rtable_len;

struct arp_table_entry arp_table[ARP_TABLE_SIZE];
int arp_table_len = 0;

typedef struct pending_arp_entry {
    uint32_t ip;
} pending_arp_entry;

#define MAX_PENDING_ARP ARP_TABLE_SIZE
pending_arp_entry pending_arp_table[MAX_PENDING_ARP];
int pending_arp_len = 0;

queue arp_request_queue;

int is_pending_arp(uint32_t ip) {
    for (int i = 0; i < pending_arp_len; i++) {
        if (pending_arp_table[i].ip == ip)
            return 1;
    }
    return 0;
}

void mark_pending_arp(uint32_t ip) {
    if (pending_arp_len < MAX_PENDING_ARP) {
        pending_arp_table[pending_arp_len].ip = ip;
        pending_arp_len++;
    }
}

void unmark_pending_arp(uint32_t ip) {
    for (int i = 0; i < pending_arp_len; i++) {
        if (pending_arp_table[i].ip == ip) {
            pending_arp_table[i] = pending_arp_table[pending_arp_len - 1];
            pending_arp_len--;
            break;
        }
    }
}

void insert_route(trie_node **root, struct route_table_entry *entry) {
    /* Convertim prefixul și masca din network order în host order */
    uint32_t prefix = ntohl(entry->prefix);
    uint32_t mask = ntohl(entry->mask);
    
    /* Calculăm lungimea prefixului (numărul de biți de 1 în mască) */
    int mask_len = get_mask_length(mask);

    /* Dacă rădăcina trie-ului nu există, o alocăm */
    if (!*root)
        *root = calloc(1, sizeof(trie_node));
    trie_node *node = *root;
    
    /* Inserăm în trie, mergând de la bitul cel mai semnificativ până la 32 - mask_len */
    for (int i = 31; i >= 32 - mask_len; i--) {
        int bit = (prefix >> i) & 1;
        if (!node->children[bit])
            node->children[bit] = calloc(1, sizeof(trie_node));
        node = node->children[bit];
    }
    /* La final, stocăm pointer-ul către intrarea de rutare */
    node->route = entry;
}

struct route_table_entry *get_best_route(uint32_t ip) {
    ip = ntohl(ip);
    trie_node *node = trie_root;
    struct route_table_entry *best = NULL;
    for (int i = 31; i >= 0; i--) {
        if (!node)
            break;
        if (node->route)
            best = node->route;
        int bit = (ip >> i) & 1;
        node = node->children[bit];
    }
    return best;
}

void add_arp_entry(uint32_t ip, uint8_t *mac) {
    for (int i = 0; i < arp_table_len; ++i)
        if (arp_table[i].ip == ip)
            return;
    if (arp_table_len >= ARP_TABLE_SIZE)
        return;
    arp_table[arp_table_len].ip = ip;
    memcpy(arp_table[arp_table_len].mac, mac, 6);
    arp_table_len++;
}

struct arp_table_entry *get_mac_entry(uint32_t ip) {
    for (int i = 0; i < arp_table_len; ++i)
        if (arp_table[i].ip == ip)
            return &arp_table[i];
    return NULL;
}

void send_arp_request(uint32_t ip, int iface) {
    char buf[MAX_PACKET_LEN] = {0};
    struct ether_hdr *eth = (struct ether_hdr *)buf;
    struct arp_hdr *arp = (struct arp_hdr *)(buf + sizeof(struct ether_hdr));

    get_interface_mac(iface, eth->ethr_shost);
    memset(eth->ethr_dhost, 0xFF, 6);
    eth->ethr_type = htons(0x0806);

    arp->hw_type = htons(1);
    arp->proto_type = htons(0x0800);
    arp->hw_len = 6;
    arp->proto_len = 4;
    arp->opcode = htons(ARP_REQUEST);

    get_interface_mac(iface, arp->shwa);
    arp->sprotoa = inet_addr(get_interface_ip(iface));
    memset(arp->thwa, 0, 6);
    arp->tprotoa = ip;

    send_to_link(sizeof(struct ether_hdr) + sizeof(struct arp_hdr), buf, iface);
}

void send_icmp(uint8_t type, uint8_t code, struct ip_hdr *old_ip, int iface,
               uint8_t *src_mac, uint8_t *dst_mac) {
    char buffer[MAX_PACKET_LEN];
    memset(buffer, 0, MAX_PACKET_LEN);

    struct ether_hdr *eth_hdr = (struct ether_hdr *)buffer;
    struct ip_hdr *ip_hdr = (struct ip_hdr *)(buffer + sizeof(struct ether_hdr));
    struct icmp_hdr *icmp_hdr = (struct icmp_hdr *)(buffer + sizeof(struct ether_hdr) + sizeof(struct ip_hdr));
    char *icmp_payload = (char *)(icmp_hdr + 1);
    memcpy(eth_hdr->ethr_shost, src_mac, 6);
    memcpy(eth_hdr->ethr_dhost, dst_mac, 6);
    eth_hdr->ethr_type = htons(0x0800);
    ip_hdr->ver = 4;
    ip_hdr->ihl = 5;
    ip_hdr->tos = 0;
    ip_hdr->id = htons(0);
    ip_hdr->frag = 0;
    ip_hdr->ttl = 64;
    ip_hdr->proto = 1; 
    ip_hdr->source_addr = inet_addr(get_interface_ip(iface));
    ip_hdr->dest_addr = old_ip->source_addr;

    if (type == 0) {
        struct icmp_hdr *old_icmp = (struct icmp_hdr *)((char *)old_ip + old_ip->ihl * 4);
        int old_len = ntohs(old_ip->tot_len) - old_ip->ihl * 4;

        memcpy(icmp_hdr, old_icmp, old_len);
        icmp_hdr->mtype = 0;
        icmp_hdr->mcode = 0;
        icmp_hdr->check = 0;
        icmp_hdr->check = htons(checksum((uint16_t *)icmp_hdr, old_len));

        ip_hdr->tot_len = htons(sizeof(struct ip_hdr) + old_len);
        ip_hdr->checksum = 0;
        ip_hdr->checksum = htons(checksum((uint16_t *)ip_hdr, ip_hdr->ihl * 4));

        send_to_link(sizeof(struct ether_hdr) + sizeof(struct ip_hdr) + old_len, buffer, iface);
    } else {
        memcpy(icmp_payload, old_ip, old_ip->ihl * 4 + 8);
        int icmp_payload_len = old_ip->ihl * 4 + 8;
        int icmp_total_len = sizeof(struct icmp_hdr) + icmp_payload_len;

        icmp_hdr->mtype = type;
        icmp_hdr->mcode = code;
        icmp_hdr->check = 0;
        icmp_hdr->check = htons(checksum((uint16_t *)icmp_hdr, icmp_total_len));

        ip_hdr->tot_len = htons(sizeof(struct ip_hdr) + icmp_total_len);
        ip_hdr->checksum = 0;
        ip_hdr->checksum = htons(checksum((uint16_t *)ip_hdr, ip_hdr->ihl * 4));

        send_to_link(sizeof(struct ether_hdr) + sizeof(struct ip_hdr) + icmp_total_len, buffer, iface);
    }
}

void handle_packet(char *buf, size_t len, int interface) {
    struct ether_hdr *eth_hdr = (struct ether_hdr *)buf;

    if (ntohs(eth_hdr->ethr_type) == 0x0806) {
        struct arp_hdr *arp = (struct arp_hdr *)(buf + sizeof(struct ether_hdr));

        if (ntohs(arp->opcode) == ARP_REPLY) {
            add_arp_entry(arp->sprotoa, arp->shwa);
            unmark_pending_arp(arp->sprotoa);
            queue temp_queue = create_queue();
            while (!queue_empty(arp_request_queue)) {
                queued_packet *qp = (queued_packet *)queue_deq(arp_request_queue);
                if (qp->next_hop == arp->sprotoa) {
                    struct ether_hdr *eth_hdr_qp = (struct ether_hdr *)qp->buf;
                    memcpy(eth_hdr_qp->ethr_dhost, arp->shwa, 6);
                    get_interface_mac(qp->interface, eth_hdr_qp->ethr_shost);
                    send_to_link(qp->len, qp->buf, qp->interface);
                    free(qp);
                } else {
                    queue_enq(temp_queue, qp);
                }
            }
            free(arp_request_queue);
            arp_request_queue = temp_queue;
        } else if (ntohs(arp->opcode) == ARP_REQUEST) {
            // Verificăm dacă tprotoa e una dintre adresele IP ale interfețelor
            for (int i = 0; i < ROUTER_MAX_INTERFACES; i++) {
                char *ip_str = get_interface_ip(i);
                if (!ip_str) continue;
                uint32_t ip = inet_addr(ip_str);
                if (ip == arp->tprotoa) {
                    char reply_buf[MAX_PACKET_LEN] = {0};
                    struct ether_hdr *eth_reply = (struct ether_hdr *)reply_buf;
                    struct arp_hdr *arp_reply = (struct arp_hdr *)(reply_buf + sizeof(struct ether_hdr));

                    get_interface_mac(i, eth_reply->ethr_shost);
                    memcpy(eth_reply->ethr_dhost, eth_hdr->ethr_shost, 6);
                    eth_reply->ethr_type = htons(0x0806);

                    arp_reply->hw_type = htons(1);
                    arp_reply->proto_type = htons(0x0800);
                    arp_reply->hw_len = 6;
                    arp_reply->proto_len = 4;
                    arp_reply->opcode = htons(ARP_REPLY);

                    get_interface_mac(i, arp_reply->shwa);
                    arp_reply->sprotoa = arp->tprotoa;
                    memcpy(arp_reply->thwa, arp->shwa, 6);
                    arp_reply->tprotoa = arp->sprotoa;

                    send_to_link(sizeof(struct ether_hdr) + sizeof(struct arp_hdr), reply_buf, i);
                    break;
                }
            }
        }
        return;
    }

    if (ntohs(eth_hdr->ethr_type) != 0x0800)
        return;

    struct ip_hdr *ip_hdr = (struct ip_hdr *)(buf + sizeof(struct ether_hdr));
    if (checksum((uint16_t *)ip_hdr, ip_hdr->ihl * 4) != 0)
        return;

    if (ip_hdr->ttl <= 1) {
        uint8_t src_mac[6], dst_mac[6];
        get_interface_mac(interface, src_mac);
        memcpy(dst_mac, eth_hdr->ethr_shost, 6);
        send_icmp(11, 0, ip_hdr, interface, src_mac, dst_mac);
        return;
    }

    if (ip_hdr->proto == 1) {
        struct icmp_hdr *icmp = (struct icmp_hdr *)(buf + sizeof(struct ether_hdr) + ip_hdr->ihl * 4);
        if (icmp->mtype == 8) {
            uint8_t src_mac[6], dst_mac[6];
            get_interface_mac(interface, src_mac);
            memcpy(dst_mac, eth_hdr->ethr_shost, 6);
            send_icmp(0, 0, ip_hdr, interface, src_mac, dst_mac);
            return;
        }
    }

    struct route_table_entry *route = get_best_route(ip_hdr->dest_addr);
    if (!route) {
        uint8_t src_mac[6], dst_mac[6];
        get_interface_mac(interface, src_mac);
        memcpy(dst_mac, eth_hdr->ethr_shost, 6);
        send_icmp(3, 0, ip_hdr, interface, src_mac, dst_mac);
        return;
    }

    uint32_t next_hop_ip = route->next_hop;
    if (next_hop_ip == 0)
        next_hop_ip = ip_hdr->dest_addr;

    struct arp_table_entry *mac_entry = get_mac_entry(next_hop_ip);
    if (!mac_entry) {
        if (!is_pending_arp(next_hop_ip)) {
            send_arp_request(next_hop_ip, route->interface);
            mark_pending_arp(next_hop_ip);
        }

        ip_hdr->ttl--;
        ip_hdr->checksum = 0;
        ip_hdr->checksum = htons(checksum((uint16_t *)ip_hdr, ip_hdr->ihl * 4));

        queued_packet *qp = malloc(sizeof(queued_packet));
        memcpy(qp->buf, buf, len);
        qp->len = len;
        qp->interface = route->interface;
        qp->next_hop = next_hop_ip;
        queue_enq(arp_request_queue, qp);
        return;
    }

    ip_hdr->ttl--;
    ip_hdr->checksum = 0;
    ip_hdr->checksum = htons(checksum((uint16_t *)ip_hdr, ip_hdr->ihl * 4));

    memcpy(eth_hdr->ethr_dhost, mac_entry->mac, 6);
    get_interface_mac(route->interface, eth_hdr->ethr_shost);
    send_to_link(len, buf, route->interface);
}


int main(int argc, char *argv[]) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <rtable.txt> <interfaces...>\n", argv[0]);
        return 1;
    }

    init(argv + 2, argc - 2);

    rtable = malloc(sizeof(struct route_table_entry) * ROUTE_TABLE_SIZE);
    DIE(!rtable, "rtable malloc");

    rtable_len = read_rtable(argv[1], rtable);
    for (int i = 0; i < rtable_len; i++)
        insert_route(&trie_root, &rtable[i]);

    arp_request_queue = create_queue();

    char buf[MAX_PACKET_LEN];
    while (1) {
        size_t len;
        int interface = recv_from_any_link(buf, &len);
        DIE(interface < 0, "recv_from_any_link");
        handle_packet(buf, len, interface);
    }

    return 0;
}
