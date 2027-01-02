// Times a command from its launch: to the first byte of its answer, and in all.
//   mesure fois N CMD...          N launches; medians, and a hash of the output
//   mesure serveur QUESTIONS CMD...   starts the server, asks the questions in turn
#include <arpa/inet.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
extern char **environ;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
static int order(const void *a, const void *b) {
    double d = *(const double *)a - *(const double *)b;
    return d < 0 ? -1 : d > 0;
}
static double at(double *v, int n, double q) {
    qsort(v, n, sizeof *v, order);
    return v[(int)(q * (n - 1))];
}
static pid_t start(char **argv, int *out) {
    int fd[2];
    pid_t pid;
    posix_spawn_file_actions_t a;
    if (pipe(fd)) exit(2);
    posix_spawn_file_actions_init(&a);
    posix_spawn_file_actions_adddup2(&a, fd[1], 1);
    posix_spawn_file_actions_addclose(&a, fd[0]);
    posix_spawn_file_actions_addclose(&a, fd[1]);
    if (posix_spawnp(&pid, argv[0], &a, NULL, argv, environ)) exit(2);
    posix_spawn_file_actions_destroy(&a);
    close(fd[1]);
    *out = fd[0];
    return pid;
}
int main(int argc, char **argv) {
    static char buf[1 << 16];
    if (!strcmp(argv[1], "fois")) {
        int n = atoi(argv[2]), status;
        double *first = malloc(n * sizeof *first), *all = malloc(n * sizeof *all);
        uint64_t hash = 0, before = 0;
        for (int i = 0; i < n; i++) {
            int out;
            double t = now();
            pid_t pid = start(argv + 3, &out);
            ssize_t got = read(out, buf, sizeof buf);
            first[i] = now() - t;
            hash = 14695981039346656037u;
            while (got > 0) {
                for (ssize_t k = 0; k < got; k++) hash = (hash ^ (unsigned char)buf[k]) * 1099511628211u;
                got = read(out, buf, sizeof buf);
            }
            close(out);
            waitpid(pid, &status, 0);
            all[i] = now() - t;
            if (status || (i && hash != before)) {
                printf("FAILED status %d\n", status);
                return 1;
            }
            before = hash;
        }
        printf("premier %.0f total %.0f us sortie %016llx\n", at(first, n, 0.5), at(all, n, 0.5), (unsigned long long)hash);
        return 0;
    }
    FILE *q = fopen(argv[2], "r");
    static long keys[100000];
    static double each[100000];
    int count = 0;
    while (count < 100000 && fscanf(q, "%ld", &keys[count]) == 1) count++;
    int fd = socket(AF_INET, SOCK_DGRAM, 0), out, status;
    struct sockaddr_in me = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
    socklen_t len = sizeof me;
    struct timeval limit = { 2, 0 };
    bind(fd, (struct sockaddr *)&me, len);
    getsockname(fd, (struct sockaddr *)&me, &len);
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &limit, sizeof limit);
    double t = now(), first = 0;
    pid_t pid = start(argv + 3, &out);
    char line[32] = { 0 };
    for (int i = 0; i < 31 && read(out, line + i, 1) == 1 && line[i] != '\n'; i++) {}
    struct sockaddr_in server = me;
    server.sin_port = htons(atoi(line));
    uint64_t hash = 14695981039346656037u;
    for (int i = 0; i < count; i++) {
        int m = sprintf(buf, "%d %ld", ntohs(me.sin_port), keys[i]);
        double asked = now();
        sendto(fd, buf, m, 0, (struct sockaddr *)&server, sizeof server);
        ssize_t got = recv(fd, buf, sizeof buf, 0);
        each[i] = now() - asked;
        if (got <= 0) {
            printf("FAILED no reply to question %d\n", i);
            kill(pid, 9);
            return 1;
        }
        if (!i) first = now() - t;
        for (ssize_t k = 0; k < got; k++) hash = (hash ^ (unsigned char)buf[k]) * 1099511628211u;
        hash = (hash ^ ';') * 1099511628211u;
    }
    sendto(fd, "q", 1, 0, (struct sockaddr *)&server, sizeof server);
    waitpid(pid, &status, 0);
    double median = at(each, count, 0.5), tail = at(each, count, 0.99);
    printf("premier %.0f mediane %.1f c99 %.1f us sortie %016llx\n", first, median, tail, (unsigned long long)hash);
    return 0;
}
