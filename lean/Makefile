# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(wildcard FrameEnergy/*.lean)
d = $(patsubst %,$(OUT)/FrameEnergy/%.olean,$(1))

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call d,Rows Rank): $(call d,Statement)
$(call d,Bound): $(call d,Rows Rank)
$(call d,Main): $(call d,Bound)
$(call d,TransitionStatement): $(call d,Statement)
$(call d,Transition): $(call d,Main TransitionStatement)
$(call d,Audit): $(call d,Transition)
.PHONY: all
