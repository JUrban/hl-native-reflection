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

check: test-monitor test-transport build/monitor
	scripts/replay.sh native

verify-pin:
	scripts/replay.sh bootstrap

.PHONY: test-transport test-altered cosim bench

test-transport: build/monitor
	python3 scripts/test_transport.py

test-altered: build/monitor
	scripts/replay.sh altered

build/mini.bin: build/mini.o
	objcopy -O binary --only-section=.text $< $@

cosim: build/mini.bin build/vm.bin
	scripts/cosim.sh

build/ncbench.cmo: scripts/ncbench.ml
	OCAMLPATH="$(CURDIR)/build/local" ocamlfind ocamlc -package zarith -c -o $@ $<

CPU ?= $(shell python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
bench: build/monitor build/ncbench.cmo
	taskset -c $(CPU) scripts/replay.sh bench

.PHONY: candle mini mini-stock
candle:
	scripts/candle.sh

build/mini.o: src/mini.S
	mkdir -p build
	$(CC) -c $< -o $@

mini-stock: build/mini.o
	python3 scripts/mini.py --cpu $(CPU) --stock

mini: build/mini.o overlay
	python3 scripts/mini.py --cpu $(CPU)

.PHONY: fly corpus nl-sources
fly:
	mkdir -p build
	scripts/fly.sh

corpus: fly
	python3 scripts/corpus.py

# Requires the Candle checkout from make candle.
nl-sources: fly
	python3 scripts/formal.py
	python3 scripts/kepler.py
	python3 scripts/port.py

.PHONY: mini-scale
mini-scale: build/mini.o overlay
	python3 scripts/mini.py --cpu $(CPU) --scale

.PHONY: vm-test jet-sample
build/vm.o: src/vm.S
	mkdir -p build
	$(CC) -c $< -o $@

build/vm.bin: build/vm.o
	objcopy -O binary --only-section=.text $< $@

vm-test: build/monitor build/vm.bin
	python3 scripts/test_vm.py

jet-sample: build/monitor build/vm.bin
	python3 scripts/test_vm.py --sample

.PHONY: jet-proof
jet-proof: corpus nl-sources vm-test
	python3 scripts/jet_fixture.py
	scripts/jet.sh
	python3 scripts/test_vm.py --sample

.PHONY: nl-proof
nl-proof: corpus nl-sources vm-test
	python3 scripts/jet_fixture.py
	scripts/nl-proof.sh
	python3 scripts/test_vm.py --sample

.PHONY: nl-source-proof
nl-source-proof: corpus nl-sources vm-test
	python3 scripts/jet_fixture.py
	scripts/nl-source-proof.sh
	python3 scripts/test_vm.py --source

.PHONY: vm-proof
vm-proof: nl-sources vm-test
	scripts/vm-proof.sh

.PHONY: nl-native
nl-native: corpus nl-sources vm-test overlay
	python3 scripts/nl_jobs.py
	taskset -c $(CPU) scripts/nl-native.sh
	python3 scripts/nl_results.py build/nl-native.log > build/nl-native.json

.PHONY: fleet-overlay
build/monitor-fleet: src/monitor.c
	mkdir -p build
	$(CC) $(CFLAGS) -DTIME_LIMIT=900 $< -o $@

fleet-overlay: build/monitor-fleet
	python3 scripts/overlay.py --fleet

.PHONY: tame-bench
tame-bench: fly
	python3 scripts/tame_bench.py --cpu $(CPU) > build/tame-bench.json

.PHONY: nl-fleet
WORKERS ?= 4
FOLDER ?= v4
nl-fleet: corpus nl-sources vm-test fleet-overlay
	scripts/nl-fleet.sh "$(WORKERS)" "$(FOLDER)"

.PHONY: tame-sources tame-stock tame-native
tame-sources: nl-sources
	python3 scripts/tame.py

tame-stock: tame-sources build/vm.bin
	scripts/tame-proof.sh stock

tame-native: tame-sources build/vm.bin fleet-overlay
	taskset -c $(CPU) scripts/tame-proof.sh native

.PHONY: lp-survey lp-proof lp-products
lp-survey: fly
	python3 scripts/lp_inventory.py > build/lp.tsv
	diff -u results/lp.tsv build/lp.tsv

lp-proof:
	scripts/lp-proof.sh

lp-products: nl-sources
	scripts/lp-products.sh

.PHONY: tame-parts
CASE ?= 0
tame-parts: tame-sources build/vm.bin fleet-overlay
	scripts/tame-parts.sh "$(CASE)" "$(WORKERS)"

.PHONY: tame-archive tame-identify
tame-archive: fly
	scripts/tame-archive.sh

tame-identify: tame-archive tame-sources
	scripts/tame-identify.sh

.PHONY: kepler-graph-bridge
kepler-graph-bridge: tame-archive tame-sources
	python3 scripts/kepler_defs.py
	scripts/tame-identify.sh flyspeck

.PHONY: nl-profile
PROFILE ?= profile
PERF ?=
nl-profile: corpus nl-sources vm-test fleet-overlay
	taskset -c $(CPU) scripts/nl-profile.sh "$(PROFILE)"
	python3 scripts/vm_profile.py --prefix "$(PROFILE)" --cpu "$(CPU)" --log build/nl-$(PROFILE).log $(PERF) >build/vm-$(PROFILE).json

.PHONY: tame-path-test
tame-path-test: tame-sources build/vm.bin fleet-overlay
	scripts/tame-path-test.sh "$(WORKERS)"

.PHONY: nl-many nl-series
nl-series: corpus nl-sources vm-test fleet-overlay
	taskset -c $(CPU) scripts/nl-many.sh series

nl-many: corpus nl-sources vm-test fleet-overlay
	taskset -c $(CPU) scripts/nl-many.sh

.PHONY: nl-join
GROUP ?= small
METHOD ?= standard
nl-join: corpus nl-sources vm-test fleet-overlay
	scripts/nl-join.sh "$(WORKERS)" "$(GROUP)" "$(METHOD)"

.PHONY: nl-prepare
nl-prepare: corpus nl-sources
	taskset -c $(CPU) scripts/nl-prepare.sh

.PHONY: nl-routes
nl-routes: corpus nl-sources
	taskset -c $(CPU) scripts/nl-prepare.sh routes

.PHONY: kepler-archive
kepler-archive: tame-archive
	python3 scripts/formal.py
	scripts/kepler-archive.sh

.PHONY: nl-reassemble
nl-reassemble: corpus nl-sources vm-test fleet-overlay
	scripts/nl-join.sh "$(WORKERS)" all series reassemble

.PHONY: kepler
kepler: corpus tame-sources vm-test fleet-overlay
	scripts/tame-parts.sh all "$(WORKERS)" prepare
	scripts/nl-join.sh "$(WORKERS)" all series kepler

.PHONY: kepler-probe
STOP ?= hypermap
kepler-probe: nl-sources fleet-overlay
	scripts/kepler-probe.sh "$(STOP)"

.PHONY: paper
paper:
	$(MAKE) -C paper pdf
