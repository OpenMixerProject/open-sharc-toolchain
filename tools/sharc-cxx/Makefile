# SPDX-License-Identifier: GPL-3.0-or-later
LLVM_CONFIG ?= llvm-config
LIB := $(shell $(LLVM_CONFIG) --libdir)
CXXFLAGS += $(shell $(LLVM_CONFIG) --cxxflags) -std=c++20 -O2
LDLIBS := -L$(LIB) -Wl,-rpath,$(LIB) -lLLVM
OUT := ../../target/release
all: $(OUT)/sharc-layout.so $(OUT)/sharc-lower

$(OUT):
	mkdir -p $@

$(OUT)/sharc-layout.so: layout.cpp | $(OUT)
	$(CXX) $(CXXFLAGS) -shared -fPIC $< -o $@ -lclang-cpp $(LDLIBS)

$(OUT)/sharc-lower: lower.cpp | $(OUT)
	$(CXX) $(CXXFLAGS) $< -o $@ $(LDLIBS)
