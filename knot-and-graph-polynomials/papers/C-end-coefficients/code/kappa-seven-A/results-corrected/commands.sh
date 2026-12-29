# Used for: Proposition prop:values, rank 7, program A.
# Build and run: cargo build --release --offline; ./target/release/kappa7 7 0 end 1 OUT.
# A is a copy of the folder kappa-seven-A, built with cargo build --release --offline
for r in 3 4 5 6; do nice A/target/release/kappa7 $r 0 end 1 A$r.txt; done
for i in 0 1 2; do nice timeout 7200 A/target/release/kappa7 7 $i end 3 A7_$i.txt & done; wait
