# Finite verification for Conjecture 4.1

The eligible primes below the Lean cutoff are 7, 13, 19, 23, 31, 37, 43 and 47. Maran, Reddy, Sharma and Tripathi give the first case in their Table 3. HBreitkreutz published certificates for the other seven. The lower bound for every eligible prime is the authors’ Theorem 2.1. [Original paper](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [HBreitkreutz’s certificate archive](https://github.com/HBreitkreutz/open-math-agents/tree/72d259dc526d90fc2468217c22f93bedc6dd236d/research/erdos142/mixed-composite)

Run the following from this directory. The first two commands require Python 3.9 or newer. The certificate replay runs on Linux or WSL with Python 3, a C compiler named `cc`, `curl`, and GNU `sha256sum`.

```sh
python3 check_small.py
python3 check_arithmetic.py
sh check_certificates.sh
```

`check_small.py` verifies the eight specified marks on the board of length 58, then explores all possible hitting sets of size at most eight on the board of length 59. It branches on an unhit progression and prunes when more disjoint progressions remain than there are marks left. The search visits 320,450 distinct states. [Exhaustive search](check_small.py)

`check_arithmetic.py` checks the four-distance obstruction at 53, 61, 67 and 73, as well as the finite base cases and induction constants of the least-common-multiple bound. [Integer calculation](check_arithmetic.py)

`check_certificates.sh` downloads HBreitkreutz’s original verifier, encoder and seven certificate files at commit `72d259dc526d90fc2468217c22f93bedc6dd236d`. It downloads the DRAT-trim source by Marijn Heule and Nathan Wetzler at commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. It checks every file’s SHA-256 before compiling or executing it. The original files and their licenses remain in their respective archives. [Replay script](check_certificates.sh) · [File digests](certificate-sha256.txt) · [DRAT-trim source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

For 13, 19 and 23, the upstream verifier regenerates the full Boolean formulas and checks the compressed unit-propagation hints directly. For the other four primes it regenerates formulas for the selected common differences, uses DRAT-trim in RUP-only mode to recover LRAT hints, and checks those hints independently in Python. Any marking that hit every progression would also hit the selected progressions and supply consistent values for the counter variables. The verified contradictions exclude such a marking. The verifier also checks explicit lower constructions. [Upstream encoding and replay details](https://github.com/HBreitkreutz/open-math-agents/blob/72d259dc526d90fc2468217c22f93bedc6dd236d/research/erdos142/mixed-composite/README.md)

| Prime | First impossible board | Derived clauses | Verified propagation hints |
|---:|---:|---:|---:|
| 13 | 185 | 3,141 | 206,738 |
| 19 | 383 | 8,603 | 676,477 |
| 23 | 555 | 20,712 | 2,090,533 |
| 31 | 995 | 36,916 | 5,020,879 |
| 37 | 1,409 | 46,560 | 8,375,818 |
| 43 | 1,895 | 62,825 | 15,136,251 |
| 47 | 2,259 | 170,247 | 37,536,108 |
