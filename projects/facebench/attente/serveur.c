#include <arpa/inet.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>
#define CAP (1 << 18)
static long keys[CAP], values[CAP];
static long slot(long k) {
    long s = (uint64_t)k * 0x9E3779B97F4A7C15u >> 46;
    while (keys[s] && keys[s] != k + 1) s = (s + 1) & (CAP - 1);
    return s;
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    long k, v;
    while (fscanf(f, "%ld %ld", &k, &v) == 2) {
        long s = slot(k);
        keys[s] = k + 1;
        values[s] = v;
    }
    fclose(f);
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in addr = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
    socklen_t len = sizeof addr;
    bind(fd, (struct sockaddr *)&addr, len);
    getsockname(fd, (struct sockaddr *)&addr, &len);
    printf("%d\n", ntohs(addr.sin_port));
    fflush(stdout);
    char buf[64], reply[32];
    for (;;) {
        ssize_t n = recv(fd, buf, sizeof buf - 1, 0);
        if (n <= 0 || buf[0] == 'q') break;
        buf[n] = 0;
        char *p;
        addr.sin_port = htons(strtol(buf, &p, 10));
        long s = slot(strtol(p, NULL, 10));
        int m = sprintf(reply, "%ld", keys[s] ? values[s] : -1L);
        sendto(fd, reply, m, 0, (struct sockaddr *)&addr, sizeof addr);
    }
}
