# E. Antidiagonal operators: rank(F + Fᵀ) = rank(1 + F²), and a masking consequence

**E1–E3 and the stronger stability and masking bounds are proved in Lean over any field.** The proofs are in
[`LeanMachine.BlockAntidiagonal`](../lean-machine/LeanMachine/BlockAntidiagonal.lean)
and use only `propext`, `Classical.choice` and `Quot.sound`.
The original theorem names and statements are available in [`StatementsE.lean`](StatementsE.lean).
The Goren–Oort family application below is conditional. Nothing here is refereed.

## Setting

Let K be any field, n a finite type, P and R in M_n(K). Write F = [[0, P], [R, 0]], an operator on K^n ⊕ K^n
(the first block row reads the second block, and vice versa). This is the shape of the *mixed presentation* of a
matched Tanner code: P is the coordinate selection along a spanning subgraph H (a permutation matrix), and R
collects the rank-one blocks on the other edges. The kernel of 1 + F is the Tanner code (over characteristic 2).

## Statements and proofs

**E3.** rank(1 + F²) = 2·rank(1 + RP).

*Proof.* The product of F and G = [[0, S], [T, 0]] is diag(PT, RS). Thus
rank(1 + FG) = rank(1 + PT) + rank(1 + RS) (`rank_one_add_antiDiag_mul_antiDiag`).
Take G = F. The nullities of 1 + PR and 1 + RP are equal (x ↦ Rx maps ker(1 + PR) injectively
into ker(1 + RP), and y ↦ Py maps back), so their ranks are equal. ∎

**Sharp stability.** Write a = rank(F + Fᵀ), s = rank(1 + F²), and d = rank(1 − PᵀP).
Then |s − 2d| ≤ a ≤ s + 2d (`rank_triangle`).

*Proof.* Set B = Pᵀ + R, C = 1 + RP, and D = 1 − PᵀP. The two off-diagonal blocks of
F + Fᵀ are transposes, giving a = 2·rank B. E3 gives s = 2·rank C.
Since C = BP + D, rank C ≤ rank B + d and d ≤ rank C + rank B. For the third inequality,
B = CPᵀ + R(1 − PPᵀ) and rank(1 − PPᵀ) = d by the same nullity argument as in E3.
Thus rank B ≤ rank C + d. Taking R = −Pᵀ gives a = 0 and s = 2d for every P
(`attain_rank_error`). ∎

**E1.** If PᵀP = 1, then rank(F + Fᵀ) = rank(1 + F²).

*Proof.* Orthogonality gives d = 0 in the stability bound, hence a = s. ∎

**E2.** rank F ≥ rank P.

*Proof.* F is block-antidiagonal, so rank F = rank P + rank R. ∎

**Partial and perfect matchings.** Put N = 2·|n|. If PPᵀP = P, as for a partial permutation
matrix, then a ≤ 2s and rank F ≥ N − s (`partial_matching_bounds`). When PᵀP = 1 the
stronger bound is rank F ≥ N − a/2 (`twice_size_le_twice_rank_add_rank_symmetrization`).

*Proof.* The partial-matching hypothesis gives (1 + RP)(1 − PᵀP) = 1 − PᵀP, so
d ≤ rank(1 + RP) = s/2 and the stability bound gives a ≤ 2s.
The identity 1 = (1 + RP) − RP gives |n| ≤ s/2 + min(rank P, rank R).
Adding the bounds for P and R gives rank F ≥ N − s. For orthogonal P we have rank P = |n|
and a = s, so the bound for R gives rank F ≥ N − a/2. ∎

## Consequence (masking)

In characteristic two, mask the alternating matrix A = F + Fᵀ by the orientation (keep block
(u, v) iff u reads v). Then mask(A) = F. Write k = dim ker(1 + F). The map y ↦ (Py, y)
identifies ker(1 + RP) with ker(1 + F), so E3 gives s = N − 2k. For a partial permutation
block, s = o(N) therefore gives rank A = o(N) and rank(mask A) = N − o(N).
For a permutation block and a > 0 the finite bound gives rank(mask A)/a ≥ N/a − 1/2.

- Any family of such operators on oriented, high-girth, bounded-degree supports whose normalized nullity
  dim ker(1 + F)/N tends to 1/2 has an unbounded masking ratio.
- That refutes a uniform binary masking inequality "rank(mask A) ≤ C·rank A + o(N) at girth ≥ g(degree)".

## Numerical checks (exact, over F_{Q²}, characteristic 2)

Goren–Oort Tanner codes of weight (2, Q − 1) on level-ℓ quotients of the (Q² + 1)-regular Bruhat–Tits tree.
- Q = 4, ℓ = 29 (simple, girth 4): N = 4872, dim ker(1 + F) = 814, rank(F + Fᵀ) = 3244, rank F = 4872,
  ratio 4872/3244 = 1218/811 ≈ 1.502.
- At Q = 8, ℓ = 41 (simple, girth 4), N = 60680 and dim ker(1 + F) = 18204 = 6·V₁.
  Thus rank(F + Fᵀ) = 24272 and rank F ≥ 60680 − 24272/2 = 48544. The ratio is at least 2,
  and equals 2.5 if R has full rank.
- At Q = 8, ℓ = 29 the same numbers give ratio 2.50, but that graph has doubled edges. Some doubled pairs receive one
  H-edge and one non-H edge, so it is not an oriented instance.

At any level with normalized nullity 1/2 − 2/(Q + 2), a = 4N/(Q + 2), so the masking
ratio is at least N/a − 1/2 = Q/4. Growth in Q is conditional on this characteristic-2
Goren–Oort dimension law at unbounded Q and growing girth. The listed Q = 8 figures agree with
the formula. At the listed Q = 4 level, it predicts nullity 4872/6 = 812, two below the reported 814.
