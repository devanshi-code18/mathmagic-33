#!/bin/bash
# build: needs g++ (any recent); on the agent node a wrapper ~/bin/cxx points at a local toolchain
CXX=${CXX:-$HOME/bin/cxx}
$CXX -O3 -march=native -mcx16 -fopenmp -std=c++17 -Wall -Wno-unused-result src/rsolve.cpp -o rsolve
