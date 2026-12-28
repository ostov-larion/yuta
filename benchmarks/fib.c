#include <stdio.h>
#include <stdint.h>

static uint64_t fib(uint64_t n) {
    uint64_t a = 0, b = 1;
    for (uint64_t i = 0; i < n; i++) {
        uint64_t t = a + b;
        a = b;
        b = t;
    }
    return a;
}

int main(void) {
    volatile uint64_t sum = 0;
    for (uint64_t i = 0; i < 1000000; i++) {
        sum += fib(40);
    }
    printf("%llu\n", (unsigned long long)(sum % 10));
    return 0;
}
