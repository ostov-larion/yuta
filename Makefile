CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wextra

LIBS = lib/ccc.yu lib/ccc-x86_64.yu lib/bits.yu lib/bits-x86_64.yu lib/io.yu lib/io-x86_64.yu lib/elaborates.yu

all: yuta

yuta: src/yuta.c
	$(CC) $(CFLAGS) -o $@ src/yuta.c

hello: yuta
	./yuta $(LIBS) examples/hello.yu -o /tmp/yuta-hello.s
	$(CC) -nostdlib -o /tmp/yuta-hello /tmp/yuta-hello.s
	/tmp/yuta-hello

echo: yuta
	./yuta $(LIBS) examples/echo.yu -o /tmp/yuta-echo.s
	$(CC) -nostdlib -o /tmp/yuta-echo /tmp/yuta-echo.s
	printf 'Hello, yuta!' | /tmp/yuta-echo

test: yuta
	sh tests/run_tests.sh

clean:
	rm -f yuta

.PHONY: all hello echo test clean
