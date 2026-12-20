module

public import Steklov.Projection
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The energy excess of a pair of arclength modes is a squared residual.
No spectral remainder, determinant formula or pseudodifferential calculus
is used to estimate how much mass crosses a spectral cutoff. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real Filter Finset Modes
open scoped Topology RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

namespace Modes

variable (D : Modes H B)

/-- Parseval for the arclength sines and cosines in mean-zero boundary L². -/
def Full := ∀ x : B, HasSum (fun i => ⟪D.tr (D.v i), x⟫ ^ 2) (‖x‖ ^ 2)

def dual (i : Mode) : H :=
  if i.1 = 0 then D.J (primitive D.v (1, i.2)) else -D.J (primitive D.v (0, i.2))

def err (i : Mode) := D.v i - freq i • D.dual i

lemma dual_inner (i : Mode) (x : H) : ⟪D.dual i, x⟫ = ⟪D.tr (D.v i), D.tr x⟫ := by
  obtain ⟨a, k⟩ := i
  fin_cases a <;> simp [dual, inner_neg_left, D.stokes, velocity, Fin.rev]

lemma err_sq (a : Fin 2) (k : ℕ) :
    ‖D.err (a, k)‖ ^ 2 = ‖D.v (0,k)‖ ^ 2 + ‖D.v (1,k)‖ ^ 2 - 2 * ((k : ℝ) + 1) := by
  have h : ⟪D.dual (a, k), D.v (a, k)⟫ = 1 := by
    rw [D.dual_inner]
    exact (orthonormal_iff_ite.mp D.ortho _ _).trans (ite_eq_left rfl)
  rw [err, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, h, norm_smul]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  fin_cases a <;> simp [dual, D.J.norm_map, primitive, norm_smul, freq, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (k : ℝ) + 1), hk] <;> ring

lemma band_top : Tendsto band atTop atTop := by
  refine tendsto_atTop_finset_of_monotone ?_ (fun i => ⟨i.2+1, by simp⟩)
  intro m n h i hi
  exact (mem_band i n).mpr (lt_of_lt_of_le ((mem_band i m).mp hi) h)

end Modes

lemma tail_zero {f : Mode → ℝ} (h : Summable f) :
    Tendsto (fun n => ∑' i : ↑(↑(band n) : Set Mode)ᶜ, f i) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := ∑' i, f i)).sub (h.hasSum.comp band_top)
  rw [sub_self] at ht
  exact ht.congr fun n => (sub_eq_of_eq_add' h.sum_add_tsum_compl.symm)

namespace TraceSystem

variable {D : Modes H B} {σ : ℕ → ℝ} (S : TraceSystem D σ)

def entry (i : Mode) (j : ℕ) := ⟪D.tr (D.v i), S.boundary j⟫

lemma column (h : D.Full) (j : ℕ) : HasSum (fun i => S.entry i j ^ 2) 1 := by
  simpa only [entry, S.orthonormal.1 j, one_pow] using h (S.boundary j)

lemma dual_entry (i : Mode) (j : ℕ) :
    ⟪D.dual i, S.energy j⟫ = (√(σ (j+1)))⁻¹ * S.entry i j := by
  rw [D.dual_inner, S.eigen, real_inner_smul_right, entry]

lemma mode_entry (i : Mode) (j : ℕ) :
    ⟪S.energy j, D.v i⟫ = √(σ (j+1)) * S.entry i j := by
  rw [S.factor, real_inner_comm, entry]

lemma row (i : Mode) : HasSum (fun j => S.entry i j ^ 2) 1 := by
  have hs := S.energy.hasSum_inner_mul_inner (D.dual i) (D.v i)
  rw [D.dual_inner, real_inner_self_eq_norm_sq,
    show ‖D.tr (D.v i)‖ = 1 from D.ortho.1 _, one_pow] at hs
  refine hs.congr_fun fun j => ?_
  rw [S.dual_entry, S.mode_entry]
  have he := (Real.sqrt_pos.mpr (S.pos j)).ne'
  field_simp

lemma moment (i : Mode) (j : ℕ) :
    σ (j+1) * ⟪S.energy j, D.err i⟫ ^ 2 = (σ (j+1) - freq i) ^ 2 * S.entry i j ^ 2 := by
  have he : √(σ (j+1)) * ⟪S.energy j, D.err i⟫ = (σ (j+1) - freq i) * S.entry i j := by
    rw [err, inner_sub_right, real_inner_smul_right, real_inner_comm (D.dual i) (S.energy j),
      S.dual_entry, S.mode_entry, mul_sub, ← mul_assoc, Real.mul_self_sqrt (S.pos j).le,
      mul_left_comm _ (freq i), mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (S.pos j)).ne', sub_mul]
  have ht := congrArg (fun x : ℝ => x ^ 2) he
  rw [mul_pow, mul_pow, Real.sq_sqrt (S.pos j).le] at ht
  exact ht

lemma parseval (x : H) : HasSum (fun j => ⟪S.energy j, x⟫ ^ 2) (‖x‖ ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using S.energy.hasSum_norm_inner_sq x

def tail (m : ℕ) (x : H) := ∑' j : ℕ, ⟪S.energy (j+m), x⟫ ^ 2

lemma tail_sum (m : ℕ) (x : H) :
    HasSum (fun j : ℕ => ⟪S.energy (j+m), x⟫ ^ 2) (S.tail m x) :=
  ((summable_nat_add_iff m).mpr (S.parseval x).summable).hasSum

lemma tail_eq (m : ℕ) (x : H) : S.tail m x = ‖x‖ ^ 2 - ∑ j ∈ range m, ⟪S.energy j, x⟫ ^ 2 :=
  eq_sub_of_add_eq' (((S.parseval x).summable.sum_add_tsum_nat_add m).trans (S.parseval x).tsum_eq)

lemma tail_nonneg (m : ℕ) (x : H) : 0 ≤ S.tail m x := tsum_nonneg fun _ => sq_nonneg _

lemma tail_le (m : ℕ) (x : H) : S.tail m x ≤ ‖x‖ ^ 2 := by
  rw [S.tail_eq]
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

lemma tail_tendsto (x : H) : Tendsto (fun m => S.tail m x) atTop (𝓝 0) := by
  simp_rw [S.tail_eq]
  have ht := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub (S.parseval x).tendsto_sum_nat
  rw [sub_self] at ht
  exact ht

/-- One summable energy estimate controls all the moving spectral windows. -/
lemma weighted_tails {w : Mode → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : Summable (fun i => w i * ‖D.err i‖ ^ 2)) :
    Tendsto (fun m => ∑' i, w i * S.tail m (D.err i)) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun m i => w i * S.tail m (D.err i)) (g := fun _ => 0) he
    (fun i => by simpa using (S.tail_tendsto (D.err i)).const_mul (w i))
    (Eventually.of_forall fun m i => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw i) (S.tail_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (S.tail_le _ _) (hw _))
  simpa only [tsum_zero, tsum_apply] using ht

end TraceSystem
end Steklov
