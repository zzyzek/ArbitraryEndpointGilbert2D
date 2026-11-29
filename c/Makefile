# SPDX-License-Identifier: CC0-1.0

CC     ?= cc
CFLAGS ?= -O2 -std=c11 -Wall -Wextra

all: stgilbert

stgilbert: cli.c stgilbert.c stgilbert.h zzn.c zzn.h
	$(CC) $(CFLAGS) -o $@ cli.c stgilbert.c zzn.c

clean:
	rm -f stgilbert

.PHONY: all clean
