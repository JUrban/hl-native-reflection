SHELL := /bin/bash
CFLAGS ?= -O2 -Wall -Wextra -Werror
.PHONY: setup overlay test-monitor

setup:
	scripts/setup.sh

overlay: build/monitor
	python3 scripts/overlay.py

build/monitor: src/monitor.c
	mkdir -p build
	$(CC) $(CFLAGS) $< -o $@

build/monitor-test: src/monitor.c
	mkdir -p build
	$(CC) $(CFLAGS) -DTIME_LIMIT=1 $< -o $@

test-monitor: build/monitor-test
	python3 scripts/test_monitor.py

.PHONY: prove check verify-pin
prove:
	scripts/replay.sh stock

check: test-monitor build/monitor
	scripts/replay.sh native

verify-pin:
	scripts/replay.sh bootstrap
