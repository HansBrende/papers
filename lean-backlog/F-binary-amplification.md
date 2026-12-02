# F. Characteristic two blocks tensor amplification of storage codes

**Open for formalization.** The statements typecheck with `sorry` in [`StatementsF.lean`](StatementsF.lean).
The proofs below are written but not refereed. Exact computer checks agree with them on small cases.

## Why these statements matter

[High-Rate Separated Storage Codes](../High-Rate-Separated-Storage-Codes-and-Tape-Transposition/) amplifies a seed
code above rate ½ to rates near 1 with a majority tensor operator, and that operator divides by 2. The statements
below show that this route has no characteristic-two analogue among polynomial tensor operators:

- **F1 and F2.** The majority operator, and any threshold code containing C ⊗ ⋯ ⊗ V ⊗ ⋯ ⊗ C, fail in characteristic
  two at every position and for every choice of recovery coefficients.
- **F4.** Seeds whose recovery operator is an involution (A² = 1, the square-zero gains) are never amplified by
  odd-move polynomials in the factor operators.
- **F3.** This identity measures how far a non-bipartite graph lets a binary code rise above ½.

Together they leave exactly one polynomial amplifier in characteristic two: seeds whose recovery operator is
idempotent. A zero-diagonal idempotent on a graph of odd girth at least 5 is zero.

## Statements and proofs

Throughout, K is a field. Characteristic two is assumed where stated.

**F1 (`even_anf_sum`, characteristic two).** For f on subsets of [m], put a_S = Σ_{B⊆S} f(B). Then

  Σ_{|S| even} a_S = Σ_{|B| = m−1} f(B) + [m even]·f([m]).

*Proof.* Exchange the sums: Σ_{|S| even} a_S = Σ_B f(B)·#{S ⊇ B : |S| even}.
- For |B| < m the count is 2^{m−|B|−1}. That is even unless |B| = m − 1, where it is 1.
- For B = [m] the count is 1 if m is even and 0 otherwise. ∎

**F1′ (`not_one_on_cosingletons`).** Let m be odd. If a_S = 0 for every even S, then f is not 1 at every
co-singleton.

*Proof.* The left side of F1 is 0. The right side is m·1 = 1. ∎

*Reading.* With the normal form f(x) = Σ_S a_S x^S, odd-only monomials are what keep odd girth in an odd-move tensor
product. A threshold operator must take the value 1 on all patterns of weight m − 1, so it does not exist.

**F2 (`witness_vanishes_on_odd_moves`, characteristic two, m odd).** Choose positions p_j and vectors c_j with
c_j(p_j) = 1, and set

  x(w) = Σ_i [w_i = p_i]·Π_{j≠i} c_j(w_j),

the coordinates of Σ_i c_1 ⊗ ⋯ ⊗ e_{p_i} ⊗ ⋯ ⊗ c_m. Then x(p) = 1, and x(w) = 0 whenever w differs from p in an odd
number of places.

*Proof.* Every term at w = p equals 1, so x(p) = m = 1. Let M = {i : w_i ≠ p_i} have odd size. A term i is nonzero
only if i ∉ M. Its product is Π_{j∈M} c_j(w_j), because the other factors are c_j(p_j) = 1. So
x(w) = (m − |M|)·Π_{j∈M} c_j(w_j), and m − |M| is even. ∎

*Reading.* If every c_j lies in a code C, then x lies in the threshold code Σ_i C ⊗ ⋯ ⊗ V ⊗ ⋯ ⊗ C. No position p
of any linear code containing it can be recovered from its odd-move neighbours: recovery would give 1 = 0. In odd
characteristic the factor m − |M| is a nonzero integer, and the majority construction works.

**F3 (`two_mul_rank_one_add_bipartite`, any field).** For U = [[0, P], [Q, 0]] on X ⊕ Y,

  2·rank(1 + U) = |X| + |Y| + rank(1 − U²).

*Proof.*
- The Schur complement of the identity block gives rank(1 + U) = |X| + rank(1_Y − QP).
- Also 1 − U² = diag(1_X − PQ, 1_Y − QP).
- The nullities of 1 − PQ and 1 − QP are equal (x ↦ Qx and y ↦ Py map the kernels injectively into each other).
  Call the common value ν.
- Then 2·rank(1 + U) = 2|X| + 2(|Y| − ν) = |X| + |Y| + (|X| − ν) + (|Y| − ν). ∎

*Reading.* Over F₂, 1 − U² = (1 + U)². So the code ker(1 + U) of a bipartite graph has dimension
N/2 − rank((1 + U)²)/2 ≤ N/2. On any graph, the *twist defect* τ = N/2 + rank((1+U)²)/2 − rank(1 + U) bounds the
excess of the code's dimension over N/2.

**F4 (`involution_no_amplification_three`, characteristic two). This is the case m = 3 of the following.**

*Theorem.*
- Setting: A² = 1 on K^n, with C = ker(1 + A) of dimension ρn.
- For any c_S ∈ K, let Z = Σ_{|S| odd} c_S A^{⊗S}, with A on the factors in S and 1 on the others.
- Claim: dim ker(1 + Z) ≤ ρ·n^m. Equality holds for Z = A ⊗ 1 ⊗ ⋯ ⊗ 1.

*Proof.*
1. **Expansion.** Put N = 1 + A, so N² = 0. Expanding A^{⊗S} = Π_{i∈S}(1 + N_i) gives Z = Σ_T d_T N^{⊗T}, with
   d_T = Σ_{S ⊇ T, |S| odd} c_S.
2. **Parity.** Σ_i d_{i} = Σ_{|S| odd} |S|·c_S = Σ_{|S| odd} c_S = d_∅.
3. **The case d_∅ ≠ 1.** Then 1 + Z = (1 + d_∅)·1 + Σ_{T≠∅} d_T N^{⊗T}. The N^{⊗T} with T ≠ ∅ commute and square to
   zero, so 1 + Z is a nonzero scalar plus a nilpotent, hence injective, and its kernel is 0.
4. **The case d_∅ = 1.** Then 1 + Z = Σ_{T≠∅} d_T N^{⊗T}, and some d_{i} ≠ 0 by step 2. Let I₁ be the nonempty set
   of such i.
5. **Jordan form.** K^n splits into Jordan blocks of size 1 (where N = 0) and size 2. Their dimension fractions
   are α = 2ρ − 1 and β = 2 − 2ρ.
6. **The summand at P.** Take the tensor summand whose factors are size-2 blocks exactly at P ⊆ [m]. On it, 1 + Z
   is multiplication by g_P = Σ_{∅≠T⊆P} d_T y^T in R_P = K[y_i : i ∈ P]/(y_i²).
7. **Kernel fraction.** In characteristic two every element of the maximal ideal of R_P squares to zero.
   - If i ∈ P ∩ I₁, then y_i ↦ g_P (other generators fixed) is an automorphism of R_P. The kernel of g_P is
     therefore half of R_P.
   - Otherwise the kernel fraction is at most 1.
8. **Summing.** dim ker(1 + Z)/n^m ≤ Σ_P β^{|P|}α^{m−|P|}·(½ if P ∩ I₁ ≠ ∅, else 1).
   This equals ½ + α^{|I₁|}/2 ≤ (1 + α)/2 = ρ. ∎

*Checks (not part of the proof).*
- On the Clebsch graph's F₂ code (A² = 1, rate 5/8), all 16 odd polynomials at m = 3 have rate at most 5/8.
- An equivariant scan of 224 supports on the odd-move cube of the Clebsch graph finds the same maximum.
- The idempotent seed of K₃ (A² = A) does amplify, from 2/3 to 20/27, through f = A₂ + A₃ + A₁A₂A₃.
