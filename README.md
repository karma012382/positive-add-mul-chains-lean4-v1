# Counting additions in positive integer chains

KΛRMA Research · Release v1.0.4 · MIT License

Starting with 1, append the sum or product of two earlier entries. When multiplication is free, the minimum number of additions to reach $n$ is asymptotic to $\sqrt{8L(n)}$ for almost all $n$, where $L(n)=\log n/\log\log n$. Every large $n$ has a single chain with $(\sqrt8+o(1))\sqrt{L(n)}$ additions and total length $(1+o(1))L(n)$, and both leading constants are optimal for almost all $n$. The leading term $L(n)$ of the total length is a theorem of Moreira (1997). The addition count and the attainment of both leading terms in one chain are the new theorems. The paper also counts the integers that meet two simultaneous budgets and gives a geometric application over $\mathbf F_p$.

Sections 1–6 of MANUSCRIPT.md contain the complete proofs of Theorems 1–4, and Section 7 describes the certificates. MANUSCRIPT.pdf is the typeset version, produced from MANUSCRIPT.tex by two passes of pdfLaTeX. The finite core is formalized in 21 Lean modules.

**Table 1. Finite core verified in Lean 4.37.1 (21 modules, no Mathlib, zero axiom dependencies)**

| Topic | Scope |
|---|---|
| Fact 7 | Generator representation, recovery and $4\prod_j g_j^{\vert v_j\vert }\le g_i^2$ for row $i$. |
| Chebyshev | For $B=\binom{2n}{n}$, $4^n\le (2n+1)B$ and $\prod_{n<p\le 2n,\,p\ {\rm prime}}p\le B\le 4^n$. |
| Double counting | $\sum_{u\in G}\vert C\cap uC\vert =\vert C\vert ^2$ in a finite group and the resulting cover step. |
| Pair counts | If $\sum\nu\le RT$, then $2M+U=\sum\nu\le RT$. Thus $2M+U\le R^2$ when $T\le R$. The group bounds give $2hF\le R^2$ separately. |
| Chains | 18 witnesses, 3,167 steps and 954 additions. Each uses only earlier values, uses every intermediate result and reaches its stated target. |
| Lifts | $\mathrm{no\_lift}$ allows unit scaling without assuming primality. All eight planes pass the certificate check, with 3,091 dual rows in total. |

**Table 2. Scope of the Formalization**

| Topic | Scope |
|---|---|
| Theorems 1–4 | Complete analytic proofs, including the passage to limits, in Sections 1–6. The Lean modules cover the finite statements of Table 1. |
| Integer replay | verify.py checks primality using [9], the line counts $j$, affine maps and three specific covers in exact arithmetic. |
| Chain lengths | The 18 chains are explicit upper-bound witnesses for their targets. |
| Kernel checks | leanchecker and nanoda accept all 1476 safe declarations and their dependencies with no axioms permitted. |

## Check the data

From the extracted directory use Python 3.10 or later. Only the standard library is needed. Use python3 where no python command exists.

~~~sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
~~~

A successful replay prints FloatOps=0 BAD=0 and exits with 0. The second run plants 16 faults in copies in memory. Expect 16/16 rejections, BAD=1 and exit 1. Older Python 3 versions exit with 2. Check the entire distribution with sha256sum -c SHA256SUMS.txt before building. The manifest lists every file except itself.

The two JSON files in data use decimal strings with underscores for large integers. Chain operations have the form [flag, left, right] with 1 for addition and 0 for multiplication. Index 0 denotes the initial one. Each plane lists point vectors and rows [triple, weight] with zero-based indices. The verifier checks the data hashes, runs the operations, checks the weighted determinants and gradients, and tests inequalities with integers or exact fractions.

## Build the Lean sources

Use a fresh copy with Lean 4.37.1 installed. The shell below reads lean/modules.txt in dependency order. The first four modules provide arithmetic and finite sums. PositiveChain contains eight general or linking modules and nine files of concrete data. The last module imports the chain and plane checks.

~~~sh
set -eu
cd lean
export LEAN_PATH="$PWD"
lean --version
while IFS= read -r module
do
  path=$(printf '%s' "$module" | tr . /)
  lean -o "$path.olean" "$path.lean"
done < modules.txt
~~~

The build takes about two minutes and prints no messages. Lean reports a missing proof as a warning, so check the messages as well as the exit code.

To inspect the proofs, start with fact7_row_bound in Rows, prodP_le_cb in Count, er_double_count in Cover, pippenger_MU and pair_F_bound in Pair, and no_lift in Lift. Chains and Plane0 through Plane7 instantiate the tests. The command #print axioms displays the axiom dependencies of any of these theorems.

## Contact

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
