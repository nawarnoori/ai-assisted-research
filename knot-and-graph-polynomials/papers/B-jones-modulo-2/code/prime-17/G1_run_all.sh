#!/bin/bash
# Runs all planned searches one vector after another (each vector in 4 parts at once). See G1-prime-17.md, section 4.
cd "$(dirname "$0")"
bash G1_run.sh i4c8k0 15 21 "1:3,2:8"
bash G1_run.sh i4c9k0 15 20 "1:16,2:9"
bash G1_run.sh i13c2k0 15 20 "1:9,2:2"
bash G1_run.sh i13c15k0 15 20 "1:10,2:15"
bash G1_run.sh i4c8k1 15 20 "1:1,2:2,3:8"
bash G1_run.sh i4c8km1 15 20 "0:2,1:9"
echo all done
