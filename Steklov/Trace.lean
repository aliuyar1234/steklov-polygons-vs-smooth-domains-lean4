module

public import Steklov.Modes
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! Input from the boundary problem: the weak Steklov equation, the conjugation isometry,
and the arclength Fourier identities. No product or angle inequalities are assumed. -/

@[expose] public section

noncomputable section

namespace Steklov

open Module Real
open scoped RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The compact spectral theorem supplies an energy-orthonormal basis of weak
Steklov eigenfunctions in increasing order, with repetitions. -/
structure TraceSystem (M : Modes H B) (σ : ℕ → ℝ) where
  mono : Monotone fun j => σ (j + 1)
  energy : HilbertBasis ℕ ℝ H
  weak : ∀ j x, ⟪energy j, x⟫ = σ (j + 1) * ⟪M.tr (energy j), M.tr x⟫

variable {σ : ℕ → ℝ} {M : Modes H B} (S : TraceSystem M σ)

include S in
theorem TraceSystem.pos (j : ℕ) : 0 < σ (j + 1) := by
  have he := S.weak j (S.energy j)
  rw [real_inner_self_eq_norm_sq, S.energy.orthonormal.1, one_pow,
    real_inner_self_eq_norm_sq] at he
  exact pos_of_mul_pos_left (he ▸ zero_lt_one) (sq_nonneg _)

def TraceSystem.boundary (j : ℕ) := √(σ (j + 1)) • M.tr (S.energy j)

lemma TraceSystem.eigen (j : ℕ) : M.tr (S.energy j) = (√(σ (j + 1)))⁻¹ • S.boundary j := by
  rw [boundary, inv_smul_smul₀ (Real.sqrt_pos.mpr (S.pos j)).ne']

lemma TraceSystem.orthonormal : Orthonormal ℝ S.boundary := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [boundary, boundary, real_inner_smul_left, real_inner_smul_right]
  by_cases hij : i = j
  · subst j
    rw [← mul_assoc, Real.mul_self_sqrt (S.pos i).le, ← S.weak]
    exact orthonormal_iff_ite.mp S.energy.orthonormal i i
  · have h := (S.weak i (S.energy j)).symm.trans (S.energy.orthonormal.inner_eq_zero hij)
    rw [((mul_eq_zero.mp h).resolve_left (S.pos i).ne'), mul_zero, mul_zero, ite_eq_right hij]

lemma TraceSystem.dual_norm (j : ℕ) (x : H) (v : B)
    (h : ∀ y, ⟪x, y⟫ = ⟪v, M.tr y⟫)
    (hz : ∀ i < j, ⟪v, S.boundary i⟫ = 0) :
    ‖x‖ ^ 2 ≤ (σ (j + 1))⁻¹ * ‖v‖ ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.orthonormal.tsum_inner_products_le v)
    (inv_nonneg.mpr (S.pos j).le))
  refine hasSum_le ?_ (S.energy.hasSum_norm_inner_sq x)
    ((S.orthonormal.inner_products_summable v).hasSum.mul_left _)
  intro i
  simp only [real_inner_comm x, h, S.eigen, real_inner_smul_right,
    real_inner_comm v, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (S.pos i).le]
  rcases lt_or_ge i j with hij | hij
  · simp [hz i hij]
  · exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (S.pos j) (S.mono hij)) (sq_nonneg _)

variable [CompleteSpace B]

include S

/-- The energy of low modes against a high remainder, controlled by the first
`2*n` positive eigenvalues. `P` is not required to be energy-orthogonal. -/
theorem TraceSystem.low_high (n : ℕ) (f g : H) :
    ratio σ n ≤ 1 ∧
    |⟪M.P n f, g - M.P n g⟫| ≤ √(1 - ratio σ n ^ 2) * ‖M.P n f‖ * ‖g - M.P n g‖ := by
  by_cases hn : n = 0
  · simp [hn, M.zero, ratio]
  let C := M.cut n
  have hd : finrank ℝ C.V = Fintype.card (Fin (2 * n)) :=
    C.primitive.finrank_eq.symm.trans finrank_euclideanSpace
  let : FiniteDimensional ℝ C.V := C.primitive.finiteDimensional
  let I := C.V.subtypeₗᵢ
  let J := M.J.comp I
  let z (i : Fin (2 * n)) := ContinuousLinearMap.adjoint C.deriv.toContinuousLinearMap
    (S.boundary i.val)
  apply angle_bound J I hd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn))
    (ratio σ n) _ (⟨M.P n f, C.low f⟩ : C.V) (g - M.P n g)
  · intro w
    obtain ⟨u, rfl⟩ := C.primitive.surjective w
    exact (C.stokes u _).trans (C.high u g)
  · intro b
    apply ratio_le_det J I b C.primitive.toLinearMap z σ S.pos
    · intro i u hu
      have hh : ∀ j < i.val, ⟪C.deriv u, S.boundary j⟫ = 0 := by
        intro j hj
        have ht := hu ⟨j, hj.trans i.isLt⟩ hj
        unfold z at ht
        rw [ContinuousLinearMap.adjoint_inner_right] at ht
        exact ht
      have ht := S.dual_norm i.val (M.J (C.primitive u)) (C.deriv u) (C.stokes u) hh
      rw [M.J.norm_map, C.deriv.norm_map] at ht
      exact ht
    · ext i j
      exact (C.stokes _ _).trans (C.fourier i j)

def defect (A : H → H) (x y : H) : ℝ := ⟪A x, y⟫ - ⟪x, A y⟫

theorem TraceSystem.defect_le (n : ℕ) (f g : H) {C : ℝ}
    (hf : ‖M.P n f‖ ≤ C) (hf' : ‖f - M.P n f‖ ≤ C)
    (hg : ‖M.P n g‖ ≤ C) (hg' : ‖g - M.P n g‖ ≤ C) :
    |defect (M.P n) f g| ≤ 2 * C ^ 2 * √(1 - ratio σ n ^ 2) := by
  have hC := (norm_nonneg _).trans hf
  have hd : defect (M.P n) f g = ⟪M.P n f, g - M.P n g⟫ - ⟪M.P n g, f - M.P n f⟫ := by
    rw [defect, inner_sub_right, real_inner_comm (f - M.P n f), inner_sub_left]; ring
  rw [hd]
  refine (abs_sub _ _).trans <| (add_le_add (S.low_high n f g).2 (S.low_high n g f).2).trans ?_
  calc
    _ ≤ √(1 - ratio σ n ^ 2) * C * C + √(1 - ratio σ n ^ 2) * C * C := by gcongr
    _ = _ := by ring

end Steklov
