import LeanMachine.MatrixRankCertificate

/-!
# Ranks of block-antidiagonal matrices

For `F = [[0, P], [R, 0]]`, the rank of `F` is the sum of the block ranks and
the rank of `1 + F²` is twice the rank of `1 + RP`. The ranks of `F + Fᵀ` and
`1 + F²` differ by at most twice the rank of `1 - PᵀP`, and this bound is sharp.
Partial permutation blocks suffice for the bounds in `partial_matching_bounds`.
All results hold over any field.
-/

open Matrix Module
open LeanMachine.MatrixRankCertificate (rank_add_le)

namespace LeanMachine.BlockAntidiagonal

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The mixed-presentation operator `F = [[0, P], [R, 0]]` on `n ⊕ n`. -/
def antiDiag (P R : Matrix n n K) : Matrix (n ⊕ n) (n ⊕ n) K :=
  Matrix.fromBlocks 0 P R 0

private theorem rank_blockDiagonal (A B : Matrix n n K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let b := Pi.basisFun K n
  have h := LinearMap.toMatrix_prodMap b b (A.toLin b b) (B.toLin b b)
  rw [LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin] at h
  rw [← h, rank_eq_finrank_range_toLin _ (b.prod b) (b.prod b), toLin_toMatrix,
    LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    A.rank_eq_finrank_range_toLin b b, B.rank_eq_finrank_range_toLin b b]

/-- Swapping the two block columns gives a block-diagonal matrix with blocks `P` and `R`. -/
theorem rank_antiDiag (P R : Matrix n n K) :
    (antiDiag P R).rank = P.rank + R.rank := by
  have h := (fromBlocks P 0 0 R).rank_submatrix (Equiv.refl _) (Equiv.sumComm n n)
  change ((fromBlocks P 0 0 R).submatrix id Sum.swap).rank = _ at h
  simpa only [fromBlocks_submatrix_sum_swap_right, submatrix_id_id, antiDiag]
    using h.trans (rank_blockDiagonal P R)

/-- E2. The upper-right block contributes its full rank to `F`. -/
theorem rank_le_rank_antiDiag (P R : Matrix n n K) :
    P.rank ≤ (antiDiag P R).rank := by
  rw [rank_antiDiag]
  exact Nat.le_add_right _ _

private theorem rank_one_add_mul_comm (P R : Matrix n n K) :
    (1 + P * R).rank = (1 + R * P).rank := by
  -- Multiplication by B embeds ker(1 + AB) into ker(1 + BA), since x = -ABx on the kernel.
  have nullity_le (A B : Matrix n n K) :
      finrank K (LinearMap.ker (1 + A * B).mulVecLin) ≤
        finrank K (LinearMap.ker (1 + B * A).mulVecLin) := by
    let f : LinearMap.ker (1 + A * B).mulVecLin →ₗ[K] LinearMap.ker (1 + B * A).mulVecLin :=
      B.mulVecLin.restrict fun x hx => by
        simpa only [LinearMap.mem_ker, mulVecLin_add, mulVecLin_mul, mulVecLin_one,
          LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_zero]
          using congrArg B.mulVecLin (LinearMap.mem_ker.mp hx)
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext ?_
    have hBx : B.mulVecLin x = 0 := congrArg Subtype.val hx
    simpa [mulVecLin_add, mulVecLin_mul, mulVecLin_one, hBx]
      using LinearMap.mem_ker.mp x.property
  have hker := le_antisymm (nullity_le P R) (nullity_le R P)
  have hPR := (1 + P * R).mulVecLin.finrank_range_add_finrank_ker
  have hRP := (1 + R * P).mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at hPR
  exact Nat.add_right_cancel (hPR.trans hRP.symm)

/-- For two antidiagonal matrices `F` and `G`, the two diagonal blocks of `1 + FG`
contribute their ranks independently. -/
theorem rank_one_add_antiDiag_mul_antiDiag (P R S T : Matrix n n K) :
    (1 + antiDiag P R * antiDiag S T).rank = (1 + P * T).rank + (1 + R * S).rank := by
  rw [← fromBlocks_one (l := n) (m := n)]
  simp only [antiDiag, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, rank_blockDiagonal]

/-- E3. When `G = F`, the two diagonal blocks of `1 + FG` have equal rank. -/
theorem rank_one_add_mul_self_antiDiag (P R : Matrix n n K) :
    (1 + antiDiag P R * antiDiag P R).rank = 2 * (1 + R * P).rank := by
  rw [rank_one_add_antiDiag_mul_antiDiag, rank_one_add_mul_comm P R, two_mul]

private theorem rank_symmetrization (P R : Matrix n n K) :
    (antiDiag P R + (antiDiag P R)ᵀ).rank = 2 * (Pᵀ + R).rank := by
  have h : antiDiag P R + (antiDiag P R)ᵀ = antiDiag (Pᵀ + R)ᵀ (Pᵀ + R) := by
    simp [antiDiag, fromBlocks_transpose, fromBlocks_add, add_comm]
  rw [h, rank_antiDiag, rank_transpose, two_mul]

/-- The three quantities `rank(F + Fᵀ)`, `rank(1 + F²)` and twice the rank of `1 - PᵀP`
satisfy all three triangle inequalities. -/
theorem rank_triangle (P R : Matrix n n K) :
    let F := antiDiag P R
    let d := (1 - Pᵀ * P).rank
    (F + Fᵀ).rank ≤ (1 + F * F).rank + 2 * d ∧
      (1 + F * F).rank ≤ (F + Fᵀ).rank + 2 * d ∧
      2 * d ≤ (F + Fᵀ).rank + (1 + F * F).rank := by
  dsimp only
  rw [rank_symmetrization, rank_one_add_mul_self_antiDiag]
  let B := Pᵀ + R
  let C := 1 + R * P
  let D := 1 - Pᵀ * P
  have hGram : (1 - P * Pᵀ).rank = D.rank := by
    simpa [D, sub_eq_add_neg] using rank_one_add_mul_comm P (-Pᵀ)
  have hB : B = C * Pᵀ + R * (1 - P * Pᵀ) := by
    simp only [B, C, add_mul, one_mul, mul_sub, mul_one, Matrix.mul_assoc]
    abel
  have hC : C = B * P + D := by
    simp only [B, C, D, add_mul]
    abel
  have hBC : B.rank ≤ C.rank + D.rank := calc
    B.rank = (C * Pᵀ + R * (1 - P * Pᵀ)).rank := congrArg Matrix.rank hB
    _ ≤ (C * Pᵀ).rank + (R * (1 - P * Pᵀ)).rank := rank_add_le _ _
    _ ≤ C.rank + D.rank :=
      Nat.add_le_add (rank_mul_le_left _ _) ((rank_mul_le_right _ _).trans_eq hGram)
  have hCB : C.rank ≤ B.rank + D.rank := calc
    C.rank = (B * P + D).rank := congrArg Matrix.rank hC
    _ ≤ (B * P).rank + D.rank := rank_add_le _ _
    _ ≤ B.rank + D.rank := Nat.add_le_add_right (rank_mul_le_left _ _) _
  have hD : D = C + B * (-P) := by
    rw [hC, Matrix.mul_neg]
    abel
  have hDB : D.rank ≤ C.rank + B.rank := calc
    D.rank = (C + B * (-P)).rank := congrArg Matrix.rank hD
    _ ≤ C.rank + (B * (-P)).rank := rank_add_le _ _
    _ ≤ C.rank + B.rank := Nat.add_le_add_left (rank_mul_le_left _ _) _
  change 2 * B.rank ≤ 2 * C.rank + 2 * D.rank ∧ 2 * C.rank ≤ 2 * B.rank + 2 * D.rank ∧
    2 * D.rank ≤ 2 * B.rank + 2 * C.rank
  omega

/-- E1. Orthogonality makes the defect in `rank_triangle` zero. -/
theorem rank_add_transpose_eq_rank_one_add_mul_self (P R : Matrix n n K) (hP : Pᵀ * P = 1) :
    (antiDiag P R + (antiDiag P R)ᵀ).rank = (1 + antiDiag P R * antiDiag P R).rank := by
  obtain ⟨hupper, hlower, _⟩ := rank_triangle P R
  exact le_antisymm (by simpa [hP] using hupper) (by simpa [hP] using hlower)

/-- For each fixed `P`, the choice `R = -Pᵀ` attains the algebraic error bound. -/
theorem attain_rank_error (P : Matrix n n K) :
    let F := antiDiag P (-Pᵀ)
    (F + Fᵀ).rank = 0 ∧ (1 + F * F).rank = 2 * (1 - Pᵀ * P).rank := by
  dsimp only
  rw [rank_symmetrization, rank_one_add_mul_self_antiDiag]
  simp [sub_eq_add_neg]

private theorem size_le_rank_sums (P R : Matrix n n K) :
    Fintype.card n ≤ (1 + R * P).rank + R.rank ∧
      Fintype.card n ≤ (1 + R * P).rank + P.rank := by
  have hI : (1 : Matrix n n K) = (1 + R * P) + R * (-P) := by simp
  have h := rank_add_le (1 + R * P) (R * (-P))
  rw [← hI, rank_one] at h
  constructor
  · exact h.trans (Nat.add_le_add_left (rank_mul_le_left _ _) _)
  · rw [Matrix.mul_neg, ← Matrix.neg_mul] at h
    exact h.trans (Nat.add_le_add_left (rank_mul_le_right _ _) _)

/-- A partial permutation satisfies `P * Pᵀ * P = P`. Under this weaker condition,
`rank (F + Fᵀ) ≤ 2 * rank (1 + F²)` and `2n ≤ rank F + rank (1 + F²)`. -/
theorem partial_matching_bounds (P R : Matrix n n K) (hP : P * Pᵀ * P = P) :
    let F := antiDiag P R
    (F + Fᵀ).rank ≤ 2 * (1 + F * F).rank ∧
      2 * Fintype.card n ≤ F.rank + (1 + F * F).rank := by
  have hzero : P * (1 - Pᵀ * P) = 0 := by
    rw [mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hP, sub_self]
  have hfactor : (1 + R * P) * (1 - Pᵀ * P) = 1 - Pᵀ * P := by
    rw [add_mul, Matrix.one_mul, Matrix.mul_assoc, hzero, Matrix.mul_zero, add_zero]
  have hdefect : (1 - Pᵀ * P).rank ≤ (1 + R * P).rank := calc
    _ = ((1 + R * P) * (1 - Pᵀ * P)).rank := congrArg Matrix.rank hfactor.symm
    _ ≤ _ := rank_mul_le_left _ _
  have hsym := (rank_triangle P R).1
  obtain ⟨hR, hPsize⟩ := size_le_rank_sums P R
  dsimp only at hsym ⊢
  rw [rank_one_add_mul_self_antiDiag] at hsym ⊢
  rw [rank_antiDiag]
  omega

/-- If the matching block is orthogonal and `N = 2 * card n`, then
`2 * N ≤ 2 * rank F + rank (F + Fᵀ)`. -/
theorem twice_size_le_twice_rank_add_rank_symmetrization (P R : Matrix n n K) (hP : Pᵀ * P = 1) :
    let F := antiDiag P R
    4 * Fintype.card n ≤ 2 * F.rank + (F + Fᵀ).rank := by
  have hsize := (size_le_rank_sums P R).1
  dsimp only
  rw [rank_add_transpose_eq_rank_one_add_mul_self P R hP, rank_one_add_mul_self_antiDiag,
    rank_antiDiag, rank_of_det_ne_zero (det_ne_zero_of_left_inverse hP)]
  omega

end LeanMachine.BlockAntidiagonal
