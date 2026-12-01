/-
Item E of the backlog: for a block-antidiagonal operator F = [[0, P], [R, 0]] with P orthogonal
(Pᵀ P = 1, for example a permutation matrix), rank (F + Fᵀ) = rank (1 + F F), and rank F ≥ rank P.
Over any field. Statements only; every `sorry` is an open obligation. See `E-mixed-masking.md`.
Run `lake env lean ../lean-backlog/StatementsE.lean` from `lean-machine/`.
-/
import Mathlib

open Matrix

namespace LeanBacklog.E

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The mixed-presentation operator `F = [[0, P], [R, 0]]` on `n ⊕ n`. -/
def antiDiag (P R : Matrix n n K) : Matrix (n ⊕ n) (n ⊕ n) K :=
  Matrix.fromBlocks 0 P R 0

/-- E1. If `Pᵀ * P = 1`, then `rank (F + Fᵀ) = rank (1 + F * F)`. -/
theorem rank_add_transpose_eq_rank_one_add_mul_self (P R : Matrix n n K) (hP : Pᵀ * P = 1) :
    (antiDiag P R + (antiDiag P R)ᵀ).rank = (1 + antiDiag P R * antiDiag P R).rank := by
  sorry

/-- E2. The rank of `F` is at least the rank of `P` (so at least half the size when `P` is invertible). -/
theorem rank_le_rank_antiDiag (P R : Matrix n n K) :
    P.rank ≤ (antiDiag P R).rank := by
  sorry

/-- E3. `rank (1 + F * F) = 2 * rank (1 + R * P)`. -/
theorem rank_one_add_mul_self_antiDiag (P R : Matrix n n K) :
    (1 + antiDiag P R * antiDiag P R).rank = 2 * (1 + R * P).rank := by
  sorry

end LeanBacklog.E
