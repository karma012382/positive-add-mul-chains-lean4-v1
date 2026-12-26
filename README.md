# Counting additions in positive integer chains

KΛRMA Research · Release v1.0.0 · MIT License

Starting with 1, append the sum or product of two earlier entries. The paper asks how few additions one chain can use while keeping its total length small. Read Sections 1–6 of MANUSCRIPT.md or typeset MANUSCRIPT.tex twice with pdfLaTeX. Section 7 explains how to read the certificates. The original formal development supplies the finite results below. We make no priority claim.

**Table 1. Original Lean 4.37.1 kernel checks (no Mathlib, zero axiom dependencies)**

| Topic | Scope |
|---|---|
| Fact 7 | Generator representation, recovery and $4\prod_j g_j^{\vert v_j\vert }\le g_i^2$ for row $i$. |
| Chebyshev | For $B=\binom{2n}{n}$, $4^n\le (2n+1)B$ and $\prod_{n<p\le 2n,\,p\ {\rm prime}}p\le B\le 4^n$. |
| Double counting | $\sum_{u\in G}\vert C\cap uC\vert =\vert C\vert ^2$ in a finite group and the resulting cover step. |
| Pair counts | If $\sum\nu\le RT$, then $2M+U=\sum\nu\le RT$. Thus $2M+U\le R^2$ when $T\le R$, a one-line consequence of pippenger_MU. The group bounds give $2hF\le R^2$ separately. |
| Chains | 18 witnesses, 3,167 steps and 954 additions. Each uses only earlier values, uses every intermediate result and reaches its stated target. |
| Lifts | $\mathrm{no\_lift}$ allows unit scaling without assuming primality. All eight planes pass the certificate check, with 3,091 dual rows in total. |

**Table 2. Limits of the formal results and pending checks**

| Topic | Scope |
|---|---|
| Theorems 1–4 | The asymptotic claims and the passage to limits have paper proofs only. |
| Finite tests | Python checks primality using [9], the line counts $j$, affine maps and three specific covers. These tests lie outside the kernel claims. |
| Minimality | The chains give upper bounds. Their individual minimality remains open here. |
| Version 2 | The tables refer to the original development. The renamed sources were then rebuilt twice from an empty directory with Lean 4.37.1 on macOS arm64. All 21 object files agreed byte for byte. leanchecker and nanoda accepted all 1476 safe declarations and their dependencies with no axioms permitted. |

## Check the data

From the extracted directory use Python 3.10 or later. Only the standard library is needed. Use python3 where no python command exists.

~~~sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
~~~

A successful replay prints FloatOps=0 BAD=0 and exits with 0. The second run changes copies in memory. Expect 16/16 rejections, BAD=1 and exit 1. Older Python 3 versions exit with 2. Check the entire distribution with sha256sum -c SHA256SUMS.txt before building. The manifest excludes itself.

The two JSON files in data use decimal strings with underscores for large integers. Chain operations have the form [flag, left, right] with 1 for addition and 0 for multiplication. Index 0 denotes the initial one. Each plane lists point vectors and rows [triple, weight] with zero-based indices. The verifier checks the data hashes, runs the operations, checks the weighted determinants and gradients, and tests inequalities with integers or exact fractions. It does not compile Lean.

## Rebuild the sources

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

The build takes about two minutes and prints no messages. Lean only warns about a missing proof, so check the messages as well as the exit code.

To inspect the proofs, start with fact7_row_bound in Rows, prodP_le_cb in Count, er_double_count in Cover, pippenger_MU and pair_F_bound in Pair, and no_lift in Lift. Chains and Plane0 through Plane7 instantiate the tests. A successful compilation alone does not check the axiom dependencies. The audit above covers this edition. Repeat it after any change to the sources.
