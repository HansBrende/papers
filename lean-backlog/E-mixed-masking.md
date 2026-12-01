# E. Antidiagonal operators: rank(F + Fᵀ) = rank(1 + F²), and a masking consequence

**Status:** open (added 1 December 2026). Statements typecheck in [`StatementsE.lean`](StatementsE.lean)
with three `sorry` obligations (E1–E3). The proofs below are complete and short. The exact numerical
checks are described at the end. Nothing here is refereed.

## Setting

Let K be any field, n a finite type, P and R in M_n(K). Write F = [[0, P], [R, 0]], an operator on K^n ⊕ K^n
(the first block row reads the second block, and vice versa). This is the shape of the *mixed presentation* of a
matched Tanner code: P is the coordinate selection along a spanning subgraph H (a permutation matrix), and R
collects the rank-one blocks on the other edges. The kernel of 1 + F is the Tanner code (over characteristic 2).

## Statements and proofs

**E3.** rank(1 + F²) = 2·rank(1 + RP).

*Proof.* F² = diag(PR, RP), so rank(1 + F²) = rank(1 + PR) + rank(1 + RP). The nullities of 1 + PR and 1 + RP are
equal (x ↦ Rx maps ker(1 + PR) injectively into ker(1 + RP), and y ↦ Py maps back), so the ranks are equal. ∎

**E1.** If PᵀP = 1, then rank(F + Fᵀ) = rank(1 + F²).

*Proof.* F + Fᵀ = [[0, P + Rᵀ], [R + Pᵀ, 0]], and the off-diagonal blocks are transposes, so
rank(F + Fᵀ) = 2·rank(P + Rᵀ). Since Pᵀ = P⁻¹, P + Rᵀ = P(1 + PᵀRᵀ) = P(1 + (RP)ᵀ), so
rank(P + Rᵀ) = rank(1 + RP). Conclude with E3. ∎

**E2.** rank F ≥ rank P.

*Proof.* F is block-antidiagonal, so rank F = rank P + rank R. ∎

## Consequence (masking)

Mask an alternating block matrix A = F + Fᵀ by the orientation (keep block (u, v) iff u reads v). For the operator
above, mask(A) = F. So, by E1–E2, rank(mask A)/rank A ≥ rank P / rank(1 + F²) = (N/2)/(N − 2·dim ker(1 + F)) when
P is an N/2 × N/2 permutation (N = 2n).
- Any family of such operators on oriented, high-girth, bounded-degree supports whose normalized nullity
  dim ker(1 + F)/N tends to 1/2 has an unbounded masking ratio.
- That refutes a uniform binary masking inequality "rank(mask A) ≤ C·rank A + o(N) at girth ≥ g(degree)".

## Numerical checks (exact, over F_{Q²}, characteristic 2)

Goren–Oort Tanner codes of weight (2, Q − 1) on level-ℓ quotients of the (Q² + 1)-regular Bruhat–Tits tree.
- Q = 4, ℓ = 29 (simple, girth 4): N = 4872, dim ker(1 + F) = 814, rank(F + Fᵀ) = 3244, rank F = 4872,
  ratio 1.50 = (Q + 2)/4.
- Q = 8, ℓ = 41 (simple, girth 4): dim ker(1 + F) = 18204 = 6·V₁, so rank(F + Fᵀ) = 24272 = 4N/(Q + 2), and
  rank F ≥ N/2. The ratio is therefore at least 1.25, and 2.5 if R has full rank.
- At Q = 8, ℓ = 29 the same numbers give ratio 2.50, but that graph has doubled edges. Some doubled pairs receive one
  H-edge and one non-H edge, so it is not an oriented instance.

The growth in Q is conditional on the characteristic-2 Goren–Oort dimension law, normalized nullity
1/2 − 2/(Q + 2), at unbounded Q and growing girth. It is checked at Q = 4 and Q = 8 only.
