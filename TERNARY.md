# Moving to the field of three elements

This is an informal adaptation of the proof. The Lean rigidity theorem is binary.

Use oracles in $\\mathbb F_3^{\\mathbb N}$ and computable finite rows
$c_n+\\sum_i a_{ni} x_i$, with computable constants and no uniform bound on
support size. A repeated query can encode coefficient 2. Collect coefficients
before testing whether a row depends on a coordinate.

## Coding and graphs

Use signed graphs $\\Gamma(f)=\\{a-f(a)\\}$ in the direct sum of the
source and target. Composition eliminates the middle coordinate by addition

$$
(b-d(b))+(d(b)-f(d(b)))=b-f(d(b)).
$$

[Graph](LinearDegrees/Graph.lean) proves the submodule identity over
arbitrary rings. The concrete order test must carry the same signs through
its graph witnesses and use subtraction to compare readings.

Keep disjoint computably inseparable c.e. sets P and Q and a marker H
equal to 1 on P and 0 on Q. Encode symbol c by the column cH and use
three fixed comparison tags, one per symbol. For two readings with a common
global error, different symbols c and d in the same column would give

$$
(c-d)H+e=0\\quad\\text{on }P\\cup Q
$$

for a computable column e. Then $-e/(c-d)$ is 1 on P and 0 on Q,
a computable separation. In the variation argument changing a free
coordinate by 1 changes any row having a nonzero coefficient there.

## Generic lift and decoding

The countable-section argument needs a split between two distinct outputs.
One can encode ternary sequences by two bits per symbol using 00, 01 and
10, a closed subspace of Cantor space. Decode unused pairs as 0 to get
a total continuous decoder. Use the coding for analytic covering only.
Run the category arguments in the ternary product itself, since the coded
subspace is nowhere dense in Cantor space.

Use translations with inverse translation by the negative element and
take differences $F(x+h)-F(x)$. The identity

$$
F(x+h+k)-F(x)=(F(x+h+k)-F(x+h))+(F(x+h)-F(x))
$$

gives additivity of the generic constant differences. Additivity implies
linearity over the prime field since $L(2x)=L(x)+L(x)$.
This step alone would not give linearity over an extension field.

For a triangular equation $y_j=a_r x_r+\\sum_{i<r} a_i x_i$ with
$a_r\\ne 0$, solve for $x_r$ by subtracting the earlier terms and multiplying
by $a_r^{-1}$. Both 1 and 2 are their own inverses. Recursive substitution
still produces computable finite weighted rows. Finite prefix correction
and the final application to the inverse automorphism are unchanged.
