# Real GTZ bounds, ranks three through six

This directory contains the Lean sources and exploratory calculations for the CJS paper. The paper's separate source package contains the exact arithmetic verifier in `anc/verify_gtz_cjs.py`. Run that verifier from the source package with `python -B -O anc/verify_gtz_cjs.py`.

## Verify and extract

Use Python 3.9 or later with the standard library. Run the following in this directory, substituting `python3` or `py -3` for `python` as appropriate.

~~~sh
python -B -O unpack.py 4.32.0
python -B -O unpack.py 4.33.1
python -B -O unpack.py 4.32.0 replay432
python -B -O unpack.py 4.33.1 replay433
~~~

The first two commands check the archives in memory. The last two create independent Lake projects in new directories and read back each file. The extractor refuses to overwrite an existing directory. It verifies the SHA-256 digest of `lean_gtz_sources.txt`, the ten original payload hashes and the exact list of paths. For 4.33.1 it also checks the digest and context of `lean_gtz_v433.patch`, applies the three changes to the simplifier steps, and checks the resulting hashes for SchurCjs and Duality. It changes no mathematical statements. No shell, external patch tool or network connection is needed for extraction.

The archive and patch are byte-sensitive. Preserve their LF endings when copying them. The file `SHA256SUMS` records all companion files except itself. On systems with GNU coreutils, `sha256sum -c SHA256SUMS` checks the whole directory.

## Replay the Lean proofs

Use Elan and Git. Run each group from this directory. The Lake commands use the network for dependencies and compiled Mathlib cache files.

### Lean 4.32.0

The original archive contains the full dependency manifest. Mathlib 4.32.0 is pinned at `81a5d257c8e410db227a6665ed08f64fea08e997`.

~~~sh
cd replay432
lake exe cache get
lake build GtzCjs GtzCjs.Audit
lake env lean GtzCjs/Audit.lean
cd ..
~~~

### Lean 4.33.1

The second project uses Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The extractor writes nine files, omitting the 4.32.0 manifest. Generate the matching manifest in this fresh directory.

~~~sh
cd replay433
lake update
lake exe cache get
lake build GtzCjs GtzCjs.Audit
lake env lean GtzCjs/Audit.lean
cd ..
~~~

Compare the nine axiom reports with [the saved output](logs/lean_audit.txt). The expected list for each is `[propext, Classical.choice, Quot.sound]`. The audit includes the weighted thresholds, rank descent and the rank-three and corank-three inverse bounds. The sharper Weyl–Ramsey estimate in Section 5 is a written argument with exact arithmetic checks. The Lean results concern the CJS coefficients. The sharp real GTZ conjecture remains open.

## Numerical experiments in Section 7

The [saved run log](logs/front1_final_log.txt) is historical program output for a subset of the runs. In particular, its wording about unconditional certification should be read with the qualification in Section 7. These C++ experiments use floating-point arithmetic, outward padding and heuristic searches. They do not establish rigorous bounds and the formal proofs do not depend on them.

The following example commands assume GCC, C++17, Eigen 3 headers in `/usr/include/eigen3` and OpenMP. Adjust the include path if needed. Avoid fast-math optimizations.

~~~sh
cd exploratory
g++ -std=c++17 -O2 -fopenmp -I/usr/include/eigen3 gtz63_certifier.cpp -o search
g++ -std=c++17 -O2 -fopenmp -I/usr/include/eigen3 gtz_opt.cpp -o optimize
g++ -std=c++17 -O2 -fopenmp -I/usr/include/eigen3 gtz_interior_and_verify.cpp -o interior
g++ -std=c++17 -O2 -I/usr/include/eigen3 gtz_complex_control.cpp -o complex_control
./search 0.7794 1000000 6 0 0
./optimize 3 6 0 2
./complex_control 3 6 2
cd ..
~~~

Arguments for `search` are the threshold, node budget, thread count, unweighted flag and small-row flag. The fourth argument is 0 for weighted and 1 for unweighted. The fifth argument is 0 for the main runs and 1 for diagnostics using the additional five-row bound. The optional sixth argument sets verbosity.

The `optimize` program takes rank, row count, weighted flag and trial count. The `complex_control` program takes rank, row count and trial count. The `interior` program runs a fixed suite without arguments. Larger runs may require substantial time and memory. Timing and floating-point results can depend on the compiler, processor and library versions.
