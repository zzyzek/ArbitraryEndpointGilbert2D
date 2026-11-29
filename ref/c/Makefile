# SPDX-License-Identifier: CC0-1.0
CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra -std=c99

all: stgfull vectors units

stgfull_tables.o: stgfull_tables.c stgfull_tables.h
	$(CC) $(CFLAGS) -c stgfull_tables.c

stgfull.o: stgfull.c stgfull.h stgfull_tables.h
	$(CC) $(CFLAGS) -c stgfull.c

stgfull: cli.c stgfull.o stgfull_tables.o
	$(CC) $(CFLAGS) -o stgfull cli.c stgfull.o stgfull_tables.o

vectors: vectors.c stgfull.o stgfull_tables.o
	$(CC) $(CFLAGS) -o vectors vectors.c stgfull.o stgfull_tables.o

units: units.c stgfull.c stgfull.h stgfull_tables.o
	$(CC) $(CFLAGS) -Wno-unused-function -o units units.c stgfull_tables.o

clean:
	rm -f stgfull vectors units *.o
