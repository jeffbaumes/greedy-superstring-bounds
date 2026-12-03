#!/bin/bash
arr=("$@")
for a in "${arr[@]}"; do ( read k A m s mn seed <<< "$a"; timeout 58 ./block $k $A $m ${s:-45} ${mn:-1} ${seed:-7} > b_$k.txt ) & done; wait
for a in "${arr[@]}"; do read k r <<< "$a"; for m in 1 2 3 4; do grep " m=$m " b_$k.txt | tail -1; done; done
