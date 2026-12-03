#!/bin/bash
# sweep.sh tag secs its hostsfile
tag=$1; secs=$2; its=$3; f=$4
shuf --random-source=<(yes) $f > runs/$tag.hosts
for k in 0 1 2 3; do awk -v k=$k 'NR%4==k' runs/$tag.hosts | nice ./nf $secs $((100+k)) $its 2 runs/$tag.$k.db 2.3999 > runs/$tag.$k.txt & done; wait
