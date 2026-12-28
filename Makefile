CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wextra

LIBS = lib/ccc.yu lib/ccc-x86_64.yu lib/bits.yu lib/bits-x86_64.yu lib/io.yu lib/io-x86_64.yu lib/elaborates.yu

all: yuta gasm smasm

yuta: src/yuta.c
	$(CC) $(CFLAGS) -o $@ src/yuta.c

gasm: tools/gasm.c
	$(CC) -std=gnu11 -O2 -Wall -Wextra -o $@ $<

smasm: tools/smasm.c
	$(CC) -std=gnu11 -O2 -Wall -Wextra -o $@ $<

hello: yuta gasm
	./yuta $(LIBS) examples/hello.yu -o /tmp/yuta-hello.asm
	./gasm /tmp/yuta-hello.asm -o /tmp/yuta-hello
	/tmp/yuta-hello

echo: yuta gasm
	./yuta $(LIBS) examples/echo.yu -o /tmp/yuta-echo.asm
	./gasm /tmp/yuta-echo.asm -o /tmp/yuta-echo
	printf 'Hello, yuta!' | /tmp/yuta-echo

test: yuta gasm
	sh tests/run_tests.sh

clean:
	rm -f yuta gasm smasm

.PHONY: all hello echo test clean
