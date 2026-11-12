# z2_custom_search: Orderly Quotient Search Engine
Build: make (compiles binary to ~/conway_scratch/custom_search_20261101/bin/z2_search with Apple Clang C++17).
Usage: python3 driver.py --graph-type [gamma3|gamma4|r19|r18|r02|kdeg3] --mode [solve|count|probe] [--max-depth D].
Purpose: High-performance quotient generation with (U)/(Ue) pruning, G_r canonical augmentation, and Knuth tree sizing.
