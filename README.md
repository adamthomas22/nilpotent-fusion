# Nilpotent orbits in maximal subgroups of exceptional groups

These Magma programs compute the tables in A. R. Thomas, *Nilpotent orbits in the Lie algebras of maximal subgroups of exceptional algebraic groups*. They were run with Magma V2.29-10. The output of each run is in `output/`.

## What is computed

Let $M$ be a reductive maximal connected subgroup of an exceptional group $G$, and let $p$ be a prime.
- **Nilpotent orbits.** Every nilpotent orbit of $L(M)$ is met by a sum of root elements of a simple factor of $M$ over a linearly independent set of roots. For each such orbit the programs find the orbit of $G$ containing it, and print a line `ROW`.
- **Unipotent classes.** The programs do the same with products of root group elements, and print a line `UROW`. In `unipotent.out` and `e6-unipotent.out` these lines are also `ROW`.
- **Large primes and characteristic 0.** `elementary-divisors.m` takes the representatives above in characteristic 0, together with Stewart's representatives of the orbits of $G$. For each one it finds the primes at which its Jordan blocks on $L(G)$ and $V_{\min}$ differ from those in characteristic 0. These are the primes dividing a denominator, or the last nonzero elementary divisor of a power of its integral matrix. For $G_2$ and $A_2$ in $E_6$ the matrices are taken over $\mathbb Z$ by restriction of scalars. It also prints the label of each element in characteristic 0 and the label in the tables at the largest prime computed.

An orbit of $G$ is recognised by the invariants of Korhonen–Stewart–Thomas, Theorem 1.2 and Table 5. They are computed for the representatives of Stewart, arXiv:1508.02918v6, which are in `data.m` and `data-e8.m`. Stewart's tables of Jordan blocks are used only to check the computed blocks.

A line has the form `ROW G M p=... | [orbits of the factors of M] | orbit of G`.

## Running

Run each driver from `magma/` with `magma -b <driver>`. Some drivers read a list of cases and a list of primes from the environment variables `NF_CASES` and `NF_PRIMES`, both comma-separated. Such a run can be split into one process per prime.

| Driver | Subgroups | Environment | Output |
|---|---|---|---|
| `run-maxrank.m` | maximal rank in $G_2$, $F_4$ | | `maxrank.out` |
| `run-nonmaxrank.m` | $A_1G_2<F_4$; $G_2<F_4$, $p=7$ | | `nonmaxrank.out` |
| `run-unipotent.m` | unipotent classes for $G_2$, $F_4$ | | `unipotent.out` |
| `e6-nilpotent.m` | $A_1A_5$, $A_2^3$, $F_4$, $C_4$, $A_2G_2$, $G_2$, $A_2$ in $E_6$ | | `e6-nilpotent.out` |
| `e6-unipotent.m` | the same, unipotent classes | | `e6-unipotent.out` |
| `e6-integral.m` | $G_2$, $A_2$ in $E_6$ | | `e6-integral.out` |
| `e7-maxrank.m` | $A_7$, $A_2A_5$, $A_1D_6$ | | `e7-maxrank.out` |
| `e7-nonmaxrank.m` | $A_1F_4$, $G_2C_3$, $A_1G_2$, $A_2$, $A_1A_1$ | `NF_CASES=1,2,3,4,5` | `e7-nonmaxrank.out` |
| `e8-maxrank.m` | $A_8$, $A_4^2$, $A_2E_6$, $A_1E_7$, $D_8$ | `NF_CASES=1,2,3,4,5 NF_PRIMES=2,3,5,...,31` | `e8-maxrank.out` |
| `e8-nonmaxrank.m` | $G_2F_4$, $B_2$, $A_1A_2$, $F_4$ ($p=3$) | `NF_CASES=1,2,3,4 NF_PRIMES=2,3,5,...,31` | `e8-nonmaxrank.out` |
| `maximal-a1.m` | the maximal subgroups $A_1$ | `NF_CASES=1,...,7 NF_PRIMES=7,11,...,67` | `maximal-a1.out` |
| `gaps-integral.m` | $A_1G_2<F_4$, $A_2G_2<E_6$ | `NF_CASES=1,2` | `gaps-integral.out` |
| `identify.m` | the identification of the constructed subgroups with $M$ | `NF_CASES=1,...,14 NF_PRIMES=all` | `identify.out` |
| `elementary-divisors.m` | every $M$ that exists for infinitely many $p$, and Stewart's representatives | `NF_ED_CASE=<case> NF_ED_RESULTS=../output` | `elementary-divisors.out` |

`elementary-divisors.m` runs one case per process.
- **Cases:**
  - Stewart's representatives: `ref:G2`, `ref:F4`, `ref:E6`, `ref:E7`, `ref:E8`;
  - $G_2$ and $F_4$: `G2F4:maxrank`, `G2:A1`, `F4:A1`, `F4:A1G2`;
  - $E_6$: `E6:maxrank`, `E6:A2G2`, `E6:G2`, `E6:A2`;
  - $E_7$: `E7:maxrank`, `E7:nonmax:1` to `E7:nonmax:5`, `E7:A1a`, `E7:A1b`;
  - $E_8$: `E8:max:1` to `E8:max:5`, `E8:G2F4`, `E8:B2`, `E8:A1A2`, `E8:A1a`, `E8:A1b`, `E8:A1c`.
- **Output:** lines `REF`, `ED`, `SUMMARY` and `ABOVE`. `ABOVE` lists the bad primes above the range computed for the tables. The only ones are 17 and 19, for the regular class of $F_4<E_6$. Its representative is the sum of the simple root elements of $E_6$, which is Stewart's representative of the regular orbit.

The subgroups $A_1G_2<F_4$ and $A_2G_2<E_6$ are computed twice. `run-nonmaxrank.m` and `e6-nilpotent.m` use the fixed points of triality, and `gaps-integral.m` uses the method of Section 3 of the paper. The nilpotent rows agree, and only `gaps-integral.m` gives all their unipotent rows.

`identify.m` prints lines `IDENT`. For each subgroup built from a torus and the relations of a Chevalley basis, they record the checks behind its identification with $M$:
- the character of its torus on $L(G)$;
- the divided powers of its root elements;
- the roots met by its simple root elements;
- the composition factors on $L(G)$ of a finite subgroup.

In `identify.out` the running times at the ends of the lines have been removed.

Running times on one core: $G_2$ and $F_4$ take about two minutes in all, and $E_6$ and $E_7$ a few minutes each. For $E_8$, maximal rank takes about two minutes per prime. `identify.m` takes about ten minutes on 28 cores. For `elementary-divisors.m`, `E8:G2F4` takes about five minutes and every other case under a minute.

## Tables

`tables/` holds the tables of the paper, generated from the files in `output/`.
- `tables.tex`: the table for each subgroup $M$, in LaTeX. They use the `ftable` environment and the macros `\ftx`, `\ftflush`, `\ftgridbegin` and `\ftgridend` from the paper's preamble. An orbit for exceptional primes is given in brackets after the generic one, as in `\ftx{$E_7(a_5)$}{$A_5A_1$ if $p=3$}`.
- `compare.tex`: the table in the proof of the corollary on labels, which lists the classes of $M$ whose nilpotent orbit and unipotent class lie in an orbit and a class of $G$ with different labels.
- `tables.txt`: the tables for the subgroups $M$ in plain text, with the names of the programs. In these, classes of $G$ have Lawther's additive names, `tA1` is $\tilde A_1$, and `0` is the zero orbit of a factor.

`tools/flatten_arxiv.pl` makes the single-file arXiv source of the paper. It writes the paper's style file into the preamble, pastes `compare.tex` and `tables.tex` in at their `\input` lines, and drops comment lines. Run `perl tools/flatten_arxiv.pl DIR`, where `DIR` holds `nilpotent-fusion.tex`, `compare.tex` and `tables.tex`. The paper's own source is not in this repository.

## The other files

- `core.m`: the Chevalley algebra over $\mathbb F_p$ from the integral structure constants, $V_{\min}$ from an admissible lattice, and invariants of nilpotent elements.
- `data.m`, `data-e8.m`: Stewart's representatives (Tables 4 and 5, and for $E_8$ Tables 8 and 10).
- `reference.m`: the invariants of each representative, and the check that they separate the orbits. Every driver builds this table at the start of a run.
- `hesselink.m`: Hesselink's index function in characteristic 2.
- `subgroups.m`: orbit representatives for the simple factors of $M$, and the fusion.
- `dtype.m`, `dtype8.m`: factors of type $D_6$ and $D_8$.
  - **$D_6$:** the two classes with the same label are numbered `#1` and `#2` in the output. The paper marks them $'$ or $''$ according to the mark of the class of $E_7$ containing them.
  - **$D_8$:** the marks $'$ and $''$ are Lawther's (J. Algebra 322 (2009), Table 22: $(A_7)'$ lies in $E_6(a_1)$). They were changed to this on 1 December 2026.
- `torus.m`: the embeddings of a maximal torus of $M$ in a maximal torus of $G$ with given weights.
- `chevalley.m`: root elements of $L(M)$ from the relations of a Chevalley basis.
- `nonregular.m`: the same when the torus of $M$ is not regular ($A_1A_2$ and $B_2$ in $E_8$).
- `integral.m`: root elements over a number field, conjugated to be integral at a prime over $p$, then reduced modulo it.
- `product.m`: data for a product of simple types.
- `fold.m`: fixed points of a graph automorphism, for $F_4$ and $C_4$ in $E_6$ and for triality.
- `unipotent.m`, `ufactor.m`: unipotent elements and the unipotent classes of the factors.
