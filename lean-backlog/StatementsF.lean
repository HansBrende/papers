/-
Backlog item F: characteristic-2 obstructions to amplifying storage codes by tensor products.
Written proofs: `F-binary-amplification.md`. These statements typecheck with `sorry`; they are open
for formalization. From `lean-machine/`, run `lake env lean ../lean-backlog/StatementsF.lean`.
-/
import Mathlib

open Matrix Finset
open scoped Kronecker

namespace LeanBacklog.F

/-- F1 (parity of the even coefficients). Over a field of characteristic two, write the algebraic
normal form coefficients of `f` as `a S = ∑ B ⊆ S, f B`. Their sum over even `S` equals the sum of
`f` over the co-singletons, plus `f univ` when `m` is even. -/
theorem even_anf_sum {K : Type*} [Field K] [CharP K 2] {m : ℕ} (f : Finset (Fin m) → K) :
    (∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => Even S.card),
        ∑ B ∈ S.powerset, f B) =
      (∑ B ∈ (univ : Finset (Finset (Fin m))).filter (fun B => B.card + 1 = m), f B) +
        (if Even m then f univ else 0) := by
  sorry

/-- F1′. For odd `m`, a function whose normal form has only odd monomials cannot equal one at
every co-singleton. -/
theorem not_one_on_cosingletons {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : Odd m)
    (f : Finset (Fin m) → K)
    (hodd : ∀ S : Finset (Fin m), Even S.card → ∑ B ∈ S.powerset, f B = 0)
    (hone : ∀ B : Finset (Fin m), B.card + 1 = m → f B = 1) : False := by
  sorry

/-- F2 (the parity witness). For odd `m`, choose `p` and vectors `c j` with `c j (p j) = 1`.
The vector `x = ∑ i, c 0 ⊗ ⋯ ⊗ e (p i) ⊗ ⋯ ⊗ c (m-1)` (the factor `e (p i)` in place `i`)
equals one at `p` and vanishes at every `w` that differs from `p` in an odd number of places.
With `c j` in a code `C`, `x` lies in the threshold tensor code `∑ i, C ⊗ ⋯ ⊗ V ⊗ ⋯ ⊗ C`. -/
theorem witness_vanishes_on_odd_moves {K : Type*} [Field K] [CharP K 2] {m n : ℕ}
    (hm : Odd m) (p : Fin m → Fin n) (c : Fin m → Fin n → K) (hc : ∀ j, c j (p j) = 1) :
    let x : (Fin m → Fin n) → K := fun w =>
      ∑ i, if w i = p i then ∏ j ∈ univ.erase i, c j (w j) else 0
    x p = 1 ∧ ∀ w : Fin m → Fin n, Odd (univ.filter (fun i => w i ≠ p i)).card → x w = 0 := by
  sorry

/-- F3 (bipartite rank identity, any field). For `U = [[0, P], [Q, 0]]` on `X ⊕ Y`,
`2 * rank (1 + U) = |X| + |Y| + rank (1 - U * U)`. -/
theorem two_mul_rank_one_add_bipartite {K : Type*} [Field K] {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (P : Matrix X Y K) (Q : Matrix Y X K) :
    2 * (1 + fromBlocks 0 P Q 0).rank =
      Fintype.card X + Fintype.card Y + (1 - fromBlocks 0 P Q 0 * fromBlocks 0 P Q 0).rank := by
  sorry

/-- F4 (involution seeds do not amplify, three factors). Over a field of characteristic two, let
`A * A = 1` and let `Z` be an odd-move polynomial in the three factor copies of `A`. Then the
nullity of `1 + Z` is at most the nullity of `1 + A` times `n²`: the tensor code is no denser
than the seed. -/
theorem involution_no_amplification_three {K : Type*} [Field K] [CharP K 2] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n K) (hA : A * A = 1) (c₁ c₂ c₃ c₄ : K) :
    Fintype.card n ^ 3 -
        (1 + (c₁ • ((A ⊗ₖ (1 : Matrix n n K)) ⊗ₖ (1 : Matrix n n K)) +
          c₂ • (((1 : Matrix n n K) ⊗ₖ A) ⊗ₖ (1 : Matrix n n K)) +
          c₃ • (((1 : Matrix n n K) ⊗ₖ (1 : Matrix n n K)) ⊗ₖ A) +
          c₄ • ((A ⊗ₖ A) ⊗ₖ A))).rank ≤
      (Fintype.card n - (1 + A).rank) * Fintype.card n ^ 2 := by
  sorry

end LeanBacklog.F
