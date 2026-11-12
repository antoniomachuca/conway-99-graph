CXX = clang++
CXXFLAGS = -O3 -std=c++17 -Wall -Wextra

BIN_DIR = $(HOME)/conway_scratch/custom_search_20261101/bin
TARGET = $(BIN_DIR)/z2_search

SRCS = search_core.cpp main.cpp
HEADERS = search_core.h

all: $(TARGET)

$(TARGET): $(SRCS) $(HEADERS)
	@mkdir -p $(BIN_DIR)
	$(CXX) $(CXXFLAGS) $(SRCS) -o $(TARGET)

clean:
	rm -f $(TARGET)

.PHONY: all clean
