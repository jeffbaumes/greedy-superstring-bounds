#!/bin/bash
# args: "d m secs seed str"
i=0; for a in "$@"; do read d m s sd st <<< "$a"; (timeout 58 ./words $d $m $s $sd $st > wo_${d}_${m}.txt) & done; wait
for a in "$@"; do read d m r <<< "$a"; echo "k=$((d+1)) m=$m best: $(grep score wo_${d}_${m}.txt | tail -1)"; done
