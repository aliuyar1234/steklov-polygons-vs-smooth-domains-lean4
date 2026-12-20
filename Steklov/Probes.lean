module

public import Steklov.Line
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One actual smooth mass-one profile, supported in `[1/4,3/4]`.
Using the signed dilation `n = ±N` handles both rays with the same estimates. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real MeasureTheory Set
open scoped ContDiff

def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def ρ : ℝ → ℝ := bump.normed volume

lemma smooth_ρ : ContDiff ℝ ∞ ρ := bump.contDiff_normed
lemma ρ_nonneg (x : ℝ) : 0 ≤ ρ x := bump.nonneg_normed x
lemma integral_ρ : ∫ x, ρ x = 1 := bump.integral_normed

lemma support_ρ : tsupport ρ ⊆ Ioo 0 1 := by
  rw [ρ, bump.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  change |x - 1 / 2| ≤ 1 / 4 at hx
  exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩

def probe (l : ℕ) (n a x : ℝ) :=
  let L := (l : ℝ) + 1
  L * ρ (L * n * x - L * a)

lemma smooth_probe (l : ℕ) (n a : ℝ) : ContDiff ℝ ∞ (probe l n a) :=
  contDiff_const.mul (smooth_ρ.comp (by fun_prop))

lemma probe_support {l : ℕ} {n a x : ℝ} (hx : x ∈ tsupport (probe l n a)) :
    a < n * x ∧ n * x < a + 1 := by
  let L := (l : ℝ) + 1
  have hL : 1 ≤ L := by dsimp [L]; simp
  have hn : 0 < L := by linarith
  have h : L * n * x - L * a ∈ tsupport ρ :=
    tsupport_comp_subset_preimage ρ (f := fun s => L * n * s - L * a) (by fun_prop)
      (tsupport_mul_subset_right (f := fun _ => L) hx)
  obtain ⟨h₁, h₂⟩ := support_ρ h
  constructor <;> apply lt_of_mul_lt_mul_left _ hn.le <;> linarith

private lemma squared_integral (g : ℝ → ℝ) (m u b : ℝ) :
    (∫ x, (m * g (u * x - b)) ^ 2) = m ^ 2 * |u|⁻¹ * ∫ x, g x ^ 2 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => g (x - b) ^ 2),
    integral_sub_right_eq_self (fun x => g x ^ 2), abs_inv, smul_eq_mul, mul_assoc]

private lemma probe_deriv (l : ℕ) (n a : ℝ) :
    deriv (probe l n a) = fun x =>
      let L := (l : ℝ) + 1
      (L ^ 2 * n) * deriv ρ (L * n * x - L * a) := by
  ext x
  let L := (l : ℝ) + 1
  have h : HasDerivAt (fun t => L * n * t - L * a) (L * n) x := by
    simpa using (((hasDerivAt_id' x).const_mul (L * n)).sub_const (L * a))
  have hd := (((smooth_ρ.differentiable (by simp)) _).hasDerivAt.comp x h).const_mul L
  exact hd.deriv.trans (by dsimp [L]; ring)

def bound (l : ℕ) : ℝ :=
  let L := (l : ℝ) + 1
  max ((2 * π)⁻¹ * L * ∫ x, ρ x ^ 2) ((2 * π)⁻¹ * L ^ 3 * ∫ x, deriv ρ x ^ 2)

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : Modes H B}

def Arcs.F (A : Arcs D) (l N : ℕ) (a : ℝ) := A.put (probe l N a)
def Arcs.G (A : Arcs D) (l N : ℕ) (b : ℝ) := A.put (probe l (-(N : ℝ)) b)

private lemma probes (A : Arcs D) (l : ℕ) {N : ℕ} {n a b c : ℝ} (hN : 0 < N)
    (hn : |n| = N) (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : a - n / N = b) (hc : a + n / N = c) :
    Translates A.toArclength (bound l) N (A.put (probe l n a))
      (A.put (probe l n b)) (A.put (probe l n c)) := by
  have hs : tsupport (probe l n a) ⊆ Ioo (-π) π := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := probe_support hx
    have h : |x| ≤ |n * x| := by
      rw [abs_mul, hn]
      exact le_mul_of_one_le_left (abs_nonneg x) (by exact_mod_cast hN)
    rw [abs_of_pos (ha.trans_lt h₁)] at h
    exact abs_lt.mp (by linarith [pi_gt_three] : |x| < π)
  have hpos : 0 < (N : ℝ) := by positivity
  let L := (l : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hm := A.translates (smooth_probe l n a) hs (N := N) (M := bound l)
  have h₀ : (2 * π)⁻¹ * (∫ x, probe l n a x ^ 2) ≤ bound l / N := by
    apply (le_div_iff₀ hpos).mpr
    apply le_max_of_le_left
    change (2 * π)⁻¹ * (∫ x, (L * ρ (L * n * x - L * a)) ^ 2) * N ≤ _
    rw [squared_integral, abs_mul, abs_of_pos hL, hn]
    change _ ≤ (2 * π)⁻¹ * L * ∫ x, ρ x ^ 2
    apply le_of_eq; field_simp
  have h₁ : (2 * π)⁻¹ * (∫ x, deriv (probe l n a) x ^ 2) ≤ bound l * N := by
    rw [probe_deriv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
    change (2 * π)⁻¹ * (∫ x, (L ^ 2 * n * deriv ρ (L * n * x - L * a)) ^ 2) ≤
      (2 * π)⁻¹ * L ^ 3 * (∫ x, deriv ρ x ^ 2) * N
    rw [squared_integral, abs_mul, abs_of_pos hL, mul_pow, ← sq_abs n, hn]
    apply le_of_eq; field_simp
  have ht := hm h₀ h₁
  have left : (fun x => probe l n a (x + (N : ℝ)⁻¹)) = probe l n b := by
    ext; rw [← hb]; unfold probe; ring_nf
  have right : (fun x => probe l n a (x + -(N : ℝ)⁻¹)) = probe l n c := by
    ext; rw [← hc]; unfold probe; ring_nf
  rwa [left, right] at ht

theorem Arcs.left (A : Arcs D) (l N : ℕ) (hN : 0 < N) :
    Translates A.toArclength (bound l) N (A.F l N 2) (A.F l N 1) (A.F l N 3) := by
  apply probes A l hN (abs_of_nonneg (Nat.cast_nonneg N)) (by norm_num) (by norm_num) <;>
    rw [div_self (by positivity : (N : ℝ) ≠ 0)] <;> norm_num

theorem Arcs.right (A : Arcs D) (l N : ℕ) (hN : 0 < N) :
    Translates A.toArclength (bound l) N (A.G l N 1) (A.G l N 2) (A.G l N 0) := by
  apply probes A l hN (abs_neg _ |>.trans (abs_of_nonneg (Nat.cast_nonneg N)))
    (by norm_num) (by norm_num) <;> rw [neg_div, div_self (by positivity : (N : ℝ) ≠ 0)] <;> norm_num

end Steklov
