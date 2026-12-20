module

public import Steklov.Angle
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! With fourth-order pairing, the ordinary product law is equivalent to the
relative zeta determinant identity. The construction in `Paired.toSmoothData`
derives that identity from the independently established ordinary product. -/

@[expose] public section

noncomputable section

namespace Steklov

open Metric Filter Finset Real
open scoped Topology

/-- The positive disk spectrum, indexed from zero: 1, 1, 2, 2, ... -/
def disk (j : ℕ) : ℝ := ↑(j / 2 : ℕ) + 1

def zetaGap (τ : ℕ → ℝ) (j : ℕ) (z : ℂ) :=
  Complex.exp (-z * log (disk j)) - Complex.exp (-z * log (τ (j + 1)))

def Paired (τ : ℕ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
  |τ (j + 1) - disk j| ≤ C / ((j : ℝ) + 1) ^ 4

/-- `Z` is disk zeta minus domain zeta, after removal of both zero modes. -/
structure SmoothData (τ : ℕ → ℝ) where
  pos : ∀ j, 0 < τ (j + 1)
  remainder : Paired τ
  Z : ℂ → ℂ
  analytic : DifferentiableOn ℂ Z (ball 0 2)
  series : ∀ z : ℂ, 1 < z.re → HasSum (fun j => zetaGap τ j z) (Z z)
  determinant : deriv Z 0 = 0

private lemma disk_ge (j : ℕ) : 1 ≤ disk j := by unfold disk; simp

private lemma disk_prod (n : ℕ) : ∏ j ∈ range (2 * n), disk j = (n.factorial : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.mul_succ, prod_range_succ, prod_range_succ, h, Nat.factorial_succ]
    simp only [disk, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_add_div (by decide : 0 < 2), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    norm_num
    ring

private lemma log_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : log x - log y ≤ |x - y| := by
  have h : 0 < x := by linarith
  have k : 0 < y := by linarith
  rw [← Real.log_div h.ne' k.ne']
  refine (log_le_sub_one_of_pos (div_pos h k)).trans ?_
  rw [← div_self k.ne', ← sub_div]
  exact (div_le_div_of_nonneg_right (le_abs_self _) k.le).trans (div_le_self (abs_nonneg _) hy)

variable {τ : ℕ → ℝ}

private lemma Paired.weighted (h : Paired τ) :
    Summable fun j => disk j ^ 2 * |τ (j + 1) - disk j| := by
  obtain ⟨C, hc, he⟩ := h
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left C) ?_
  filter_upwards [he] with j hj
  have hd : disk j ≤ (j : ℝ) + 1 := by
    unfold disk
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self j 2) 1
  have hd' := disk_ge j
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((j : ℝ) + 1) ^ 2 * (C / ((j : ℝ) + 1) ^ 4) := by gcongr
    _ = _ := by field_simp

private def majorant (τ : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  let r := R * |log (τ (j + 1)) - log (disk j)|
  disk j ^ 2 * (r * Real.exp r)

private lemma gap_region {R : ℝ} (j : ℕ) (z : ℂ) (hz : -z.re ≤ 2) (hr : ‖z‖ ≤ R) :
    ‖zetaGap τ j z‖ ≤ majorant τ R j := by
  let x : ℂ := -z * log (disk j)
  let y : ℂ := -z * ↑(log (τ (j + 1)) - log (disk j))
  have he : zetaGap τ j z = -Complex.exp x * (Complex.exp y - 1) := by
    rw [neg_mul, mul_sub, mul_one, ← Complex.exp_add]
    have h : x + y = -z * log (τ (j + 1)) := by dsimp [x, y]; push_cast; ring
    rw [h, neg_sub]; rfl
  have hu : ‖Complex.exp x‖ ≤ disk j ^ 2 := by
    simp only [Complex.norm_exp, x, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have h := mul_le_mul_of_nonneg_right hz (Real.log_nonneg (disk_ge j))
    apply (Real.exp_le_exp.mpr h).trans
    rw [two_mul, Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one (disk_ge j)), sq]
  have hv : ‖Complex.exp y - 1‖ ≤ ‖y‖ * Real.exp ‖y‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp y 1
  have hy : ‖y‖ ≤ R * |log (τ (j + 1)) - log (disk j)| := by
    dsimp [y]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  rw [he, norm_mul, norm_neg]
  refine (mul_le_mul hu hv (by positivity) (by positivity)).trans ?_
  dsimp [majorant]
  have : 0 ≤ R := (norm_nonneg _).trans hr
  gcongr

private lemma gap_bound (j : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) :
    ‖zetaGap τ j z‖ ≤ majorant τ 2 j := by
  rw [mem_ball, dist_zero_right] at hz
  exact gap_region _ _ ((neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans hz.le)) hz.le

private lemma majorant_sum (h : Paired τ) {R : ℝ} (hr : 0 ≤ R) : Summable (majorant τ R) := by
  refine Summable.of_norm_bounded_eventually_nat (h.weighted.mul_right (R * Real.exp R)) ?_
  filter_upwards [eventually_ge_atTop 2, h.weighted.tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one)] with j hj ht
  have hd : 2 ≤ disk j := by
    have h' : (1 : ℝ) ≤ ↑(j / 2 : ℕ) := by exact_mod_cast (show 1 ≤ j / 2 by omega)
    unfold disk; linarith
  have he : |τ (j + 1) - disk j| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (disk_ge j))).trans ht.le
  have hx : 1 ≤ τ (j + 1) := by linarith [(abs_le.mp he).1]
  have hl : |log (τ (j + 1)) - log (disk j)| ≤ |τ (j + 1) - disk j| := by
    rw [abs_sub_le_iff]
    exact ⟨log_le hx (disk_ge j), (log_le (disk_ge j) hx).trans_eq (abs_sub_comm _ _)⟩
  dsimp [majorant]
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ disk j ^ 2 * (R * |τ (j + 1) - disk j| * Real.exp R) := by
      gcongr
      exact mul_le_of_le_one_right hr (hl.trans he)
    _ = _ := by ring

def relativeZeta (τ : ℕ → ℝ) (z : ℂ) := ∑' j, zetaGap τ j z

lemma Paired.analytic (h : Paired τ) :
    DifferentiableOn ℂ (relativeZeta τ) (ball 0 2) := by
  exact Complex.differentiableOn_tsum_of_summable_norm (majorant_sum h (by norm_num : (0:ℝ) ≤ 2))
    (by intro j; unfold zetaGap; fun_prop) isOpen_ball gap_bound

private lemma Paired.derivative (h : Paired τ) :
    HasSum (fun j => ((log (τ (j + 1)) - log (disk j) : ℝ) : ℂ)) (deriv (relativeZeta τ) 0) := by
  have hf (j : ℕ) : DifferentiableOn ℂ (zetaGap τ j) (ball 0 2) := by
    unfold zetaGap; fun_prop
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  refine (Complex.hasSum_deriv_of_summable_norm (majorant_sum h (by norm_num : (0:ℝ) ≤ 2))
    hf isOpen_ball gap_bound h0).congr_fun fun j => ?_
  have hx (r : ℝ) := ((hasDerivAt_id (0 : ℂ)).neg.mul_const (r : ℂ)).cexp
  have hd := ((hx (log (disk j))).sub (hx (log (τ (j + 1))))).deriv
  symm
  refine hd.trans ?_
  simp
  ring

private lemma exp_partial (h : ∀ j, 0 < τ (j+1)) (n : ℕ) :
    Real.exp (∑ j ∈ range (2*n), (log (τ (j+1)) - log (disk j))) = ratio τ n := by
  simp only [Real.exp_sum, Real.exp_sub, Real.exp_log (h _),
    Real.exp_log (lt_of_lt_of_le zero_lt_one (disk_ge _)), prod_div_distrib, disk_prod, ratio]
  rw [Fin.prod_univ_eq_prod_range (fun i => τ (i+1))]

/-- The relative determinant at zero is one. This direction uses no assumed
analytic continuation and no zeta determinant for either individual domain. -/
theorem Paired.det_relative (h : Paired τ) (hp : ∀ j, 0 < τ (j+1))
    (hr : Tendsto (ratio τ) atTop (𝓝 1)) : deriv (relativeZeta τ) 0 = 0 := by
  let z := deriv (relativeZeta τ) 0
  have hs : HasSum (fun j => log (τ (j+1)) - log (disk j)) z.re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re h.derivative
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have he : Real.exp z.re = 1 := tendsto_nhds_unique
    ((hs.tendsto_sum_nat.comp ht).rexp.congr (exp_partial hp)) hr
  have hz : z.re = 0 := Real.exp_injective (he.trans Real.exp_zero.symm)
  rw [hz] at hs
  exact h.derivative.unique (by simpa only [Complex.ofReal_zero] using Complex.hasSum_ofReal.mpr hs)

@[no_expose] def Paired.toSmoothData (h : Paired τ) (hp : ∀ j, 0 < τ (j+1))
    (hr : Tendsto (ratio τ) atTop (𝓝 1)) : SmoothData τ where
  pos := hp
  remainder := h
  Z := relativeZeta τ
  analytic := h.analytic
  series z hz := ((majorant_sum h (norm_nonneg z)).of_norm_bounded
    (fun j => gap_region (τ := τ) j z (by linarith) le_rfl)).hasSum
  determinant := h.det_relative hp hr

theorem SmoothData.log_sum (h : SmoothData τ) :
    HasSum (fun j => log (τ (j + 1)) - log (disk j)) 0 := by
  have ha := h.remainder.analytic
  have hz : (3 / 2 : ℂ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball, dist_zero_right, norm_div]; norm_num
  have he := (ha.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (h.analytic.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz (by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds
        (show 1 < (3 / 2 : ℂ).re by norm_num))] with z h'
      exact (h.series z h').tsum_eq)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have hs := h.remainder.derivative
  have hed : relativeZeta τ =ᶠ[𝓝 (0 : ℂ)] h.Z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact he hw
  rw [hed.deriv_eq, h.determinant] at hs
  simpa only [Complex.ofReal_re, Complex.zero_re] using Complex.hasSum_re hs

theorem SmoothData.product_limit (h : SmoothData τ) : Tendsto (ratio τ) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have hs := (h.log_sum.tendsto_sum_nat.comp ht).rexp
  rw [Real.exp_zero] at hs
  exact hs.congr (exp_partial h.pos)

end Steklov
