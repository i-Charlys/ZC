LLVM_CONFIG ?= $(shell for c in llvm-config-21 llvm-config-20 llvm-config-19 llvm-config-18 llvm-config; do command -v $$c 2>/dev/null && break; done)
ifeq ($(origin CXX),default)
CXX := $(shell for c in clang++-21 clang++-20 clang++-19 clang++-18 clang++; do command -v $$c 2>/dev/null && break; done)
endif

ifeq ($(LLVM_CONFIG),)
$(error llvm-config not found; install llvm-dev and libclang-dev)
endif

LLVM_CXXFLAGS := $(shell $(LLVM_CONFIG) --cxxflags)
LLVM_LDFLAGS  := $(shell $(LLVM_CONFIG) --ldflags)
LLVM_LIBDIR   := $(shell $(LLVM_CONFIG) --libdir)

LLVM_INCFLAGS := $(subst -I,-isystem ,$(filter -I%,$(LLVM_CXXFLAGS)))
LLVM_OTHER    := $(filter-out -W% -O% -std=% -I%,$(LLVM_CXXFLAGS))
CXXFLAGS := -std=c++17 -O2 -fPIC -shared -Wall -Wextra -Werror -fno-rtti $(LLVM_INCFLAGS) $(LLVM_OTHER)
LDFLAGS  := $(LLVM_LDFLAGS) -Wl,-rpath,$(LLVM_LIBDIR)

TARGET := zc_clang_plugin.so
SRC    := zc_clang_plugin.cpp

all: $(TARGET)

$(TARGET): $(SRC)
	$(CXX) $(CXXFLAGS) -o $@ $< $(LDFLAGS)
	$(CXX) --version | head -n1 > zc_clang_plugin.version

clean:
	rm -f $(TARGET) zc_clang_plugin.version

.PHONY: all clean
