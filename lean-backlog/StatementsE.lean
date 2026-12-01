/-
The original statements of backlog item E follow over any field from the rank triangle,
the exact rank of a block-antidiagonal matrix, and the product formula in
`LeanMachine.BlockAntidiagonal`.
From `lean-machine/`, run `lake build LeanMachine.BlockAntidiagonal` and then
`lake env lean ../lean-backlog/StatementsE.lean`.
-/
import Mathlib
import LeanMachine.BlockAntidiagonal

open Matrix

namespace LeanBacklog.E

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The mixed-presentation operator `F = [[0, P], [R, 0]]` on `n ⊕ n`. -/
def antiDiag (P R : Matrix n n K) : Matrix (n ⊕ n) (n ⊕ n) K :=
  LeanMachine.BlockAntidiagonal.antiDiag P R

/-- E1. If `Pᵀ * P = 1`, then `rank (F + Fᵀ) = rank (1 + F * F)`. -/
theorem rank_add_transpose_eq_rank_one_add_mul_self (P R : Matrix n n K) (hP : Pᵀ * P = 1) :
    (antiDiag P R + (antiDiag P R)ᵀ).rank = (1 + antiDiag P R * antiDiag P R).rank :=
  LeanMachine.BlockAntidiagonal.rank_add_transpose_eq_rank_one_add_mul_self P R hP

/-- E2. The rank of `F` is at least the rank of `P` (so at least half the size when `P` is invertible). -/
theorem rank_le_rank_antiDiag (P R : Matrix n n K) :
    P.rank ≤ (antiDiag P R).rank :=
  LeanMachine.BlockAntidiagonal.rank_le_rank_antiDiag P R

/-- E3. `rank (1 + F * F) = 2 * rank (1 + R * P)`. -/
theorem rank_one_add_mul_self_antiDiag (P R : Matrix n n K) :
    (1 + antiDiag P R * antiDiag P R).rank = 2 * (1 + R * P).rank :=
  LeanMachine.BlockAntidiagonal.rank_one_add_mul_self_antiDiag P R

end LeanBacklog.E
