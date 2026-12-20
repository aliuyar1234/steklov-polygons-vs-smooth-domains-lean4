module

public import Steklov.Band
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrals along the two straight sides. The rational function has its
only pole behind the bisector; the polygon itself lies to its right. -/

@[expose] public section

noncomputable section

namespace Steklov.Pole

open Filter Set Real MeasureTheory
open scoped Topology ComplexConjugate

def value (z : ℂ) := ((1+z)⁻¹)^3

abbrev period := Icc (-π) π

def ray (u : ℂ) (s : ℝ) := if 0 < s then u*s else conj u * ↑(-s)

/-- `γ` in coordinates centered at a corner, with its bisector pointing
to the right. `u` is the outgoing velocity, with argument `-α/2`. -/
structure Rays (γ : ℝ → ℂ) where
  continuous : Continuous γ
  u : ℂ
  right : 0 < u.re
  down : u.im < 0
  local_eq : γ =ᶠ[𝓝 0] ray u
  c : ℝ
  pos : 0 < c
  small : c ≤ 1
  lower : ∀ s ∈ period, c * |s| ≤ (γ s).re

def trig (i : Mode) (s : ℝ) := if i.1 = 0 then cos (freq i*s) else sin (freq i*s)

def coeff (γ : ℝ → ℂ) (n : ℕ) (i : Mode) :=
  (∫ s in period, (trig i s : ℂ) * value (n*γ s)) / ↑(√π)

private def weight (a : Fin 2) (y x : ℝ) := if a = 0 then cos (y*x) else x*sinc (y*x)

private def bound (c x : ℝ) := (c^3)⁻¹ * ((1+‖x‖)^2)⁻¹

private lemma integrable_bound (c : ℝ) : Integrable (bound c) := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(↑(2:ℕ):ℝ))) :=
    integrable_one_add_norm (by simp)
  have ht (x : ℝ) := rpow_neg (by positivity : 0 ≤ 1+‖x‖) (↑(2:ℕ))
  simp_rw [ht,rpow_natCast] at h
  exact h.const_mul _

private lemma bound_le {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (a : Fin 2) (y x : ℝ) (z : ℂ)
    (hz : c*|x| ≤ z.re) : ‖(↑(weight a y x):ℂ) * value z‖ ≤ bound c x := by
  have hl : c*(1+‖x‖) ≤ ‖1+z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re,norm_eq_abs]; linarith
  have hw : ‖(↑(weight a y x):ℂ)‖ ≤ 1+‖x‖ := by
    rw [Complex.norm_real,norm_eq_abs,weight,norm_eq_abs]
    split
    · exact (abs_cos_le_one _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [norm_mul,value,norm_pow,norm_inv]
  refine le_trans (b := (1+‖x‖)*(c*(1+‖x‖))⁻¹^3) ?_ ?_
  · gcongr
  · unfold bound; exact le_of_eq (by field_simp)

variable {γ : ℝ → ℂ} (r : Rays γ)

private def scaled (γ : ℝ → ℂ) (a : Fin 2) (n y x : ℝ) :=
  if x/n ∈ period then (weight a y x : ℂ) * value (↑n * γ (x/n)) else 0

private lemma scaled_limit (a : Fin 2) {N y : ℕ → ℝ} (hn : Tendsto N atTop atTop)
    (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun l => ∫ x, scaled γ a (N l) (y l) x) atTop
      (𝓝 (∫ x, (weight a 0 x : ℂ) * value (ray r.u x))) := by
  have hw (b : ℝ) : Continuous (weight a b) := by unfold weight; split <;> fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (bound r.c) ?_ ?_
    (integrable_bound r.c) ?_
  · refine Eventually.of_forall fun l => Measurable.aestronglyMeasurable ?_
    have h : Measurable fun x : ℝ => x/N l := by fun_prop
    refine Measurable.ite (h measurableSet_Icc) ?_ measurable_const
    have hg := r.continuous.measurable.comp h
    unfold value
    exact (Complex.measurable_ofReal.comp (hw _).measurable).mul
      ((measurable_const.add (measurable_const.mul hg)).inv.pow_const _)
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with l hl
    refine Eventually.of_forall fun x => ?_
    rw [scaled]
    split
    next hx =>
      apply bound_le r.pos r.small
      have h := mul_le_mul_of_nonneg_left (r.lower _ hx) hl.le
      rw [Complex.re_ofReal_mul,show r.c*|x| = N l * (r.c * |x/N l|) by
        rw [abs_div, abs_of_pos hl]; field_simp]
      exact h
    · rw [norm_zero]; unfold bound; have := r.pos; positivity
  · refine Eventually.of_forall fun x => ?_
    have h := hn.const_div_atTop x
    have hw' : Continuous fun y => weight a y x := by unfold weight; split <;> fun_prop
    refine (((Complex.continuous_ofReal.comp hw').continuousAt.tendsto.comp hy).mul_const
      (value (ray r.u x))).congr' ?_
    filter_upwards [h.eventually (Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos),
      h.eventually r.local_eq, hn.eventually (eventually_gt_atTop 0)] with l hl he hp
    have hv : (N l:ℂ) * γ (x/N l) = ray r.u x := by
      have : (N l:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [he,ray,div_pos_iff_of_pos_right hp]
      split <;> push_cast <;> field_simp
    rw [scaled, ite_eq_left (show x/N l ∈ period from hl),hv]; rfl

private lemma substitute (a : Fin 2) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (if a = 0 then (n:ℂ) else (n:ℂ)^2 / ((j:ℂ)+1)) * coeff γ n (a,j) =
      (∫ x, scaled γ a n (((j:ℝ)+1) / n) x) / ↑(√π) := by
  let k := (j:ℝ)+1
  let q : ℂ := if a = 0 then 1 else (n:ℂ) / ↑k
  let f := period.indicator fun s => (trig (a,j) s : ℂ) * value (n*γ s)
  have hk : 0 < k := by unfold k; positivity
  have hp : 0 < (n:ℝ) := by positivity
  have hs : scaled γ a n (k/n) = fun x => q * f (x/n) := by
    ext x : 1
    unfold scaled f
    by_cases h : x/n ∈ period
    · rw [ite_eq_left h,indicator_of_mem h,← mul_assoc]
      congr 1
      change (↑(if a = 0 then cos (k/n*x) else x*sinc (k/n*x)) : ℂ) =
        q * ↑(if a = 0 then cos (k*(x/n)) else sin (k*(x/n)))
      rw [show k*(x/n) = k/n*x by ring]
      unfold q; split
      · simp
      · by_cases hx : x = 0
        · simp [hx]
        · rw [sinc_of_ne_zero (mul_ne_zero (div_ne_zero hk.ne' hp.ne') hx)]
          have : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
          have : (x:ℂ) ≠ 0 := by exact_mod_cast hx
          rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div,
            Complex.ofReal_natCast]
          field_simp
    · rw [ite_eq_right h,indicator_of_notMem h,mul_zero]
  rw [hs,integral_const_mul,Measure.integral_comp_div,abs_of_pos hp,Complex.real_smul,
    Complex.ofReal_natCast,coeff,← integral_indicator measurableSet_Icc]
  change _ * ((∫ x, f x) / _) = q * _ / _
  unfold q k
  split <;> push_cast <;> ring

private lemma rays_integrable {u : ℂ} (hu : 0 < u.re) (a : Fin 2) :
    Integrable (fun x => (weight a 0 x : ℂ) * value (ray u x)) := by
  have hr : Measurable (ray u) := by
    unfold ray
    exact Measurable.ite (measurableSet_Ioi (a := (0:ℝ))) (by fun_prop) (by fun_prop)
  have hw : Continuous (weight a 0) := by unfold weight; split <;> fun_prop
  refine (integrable_bound (min u.re 1)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp hw.measurable).mul
      ((measurable_const.add hr).inv.pow_const 3)).aestronglyMeasurable
  · apply bound_le (lt_min hu zero_lt_one) (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right (min_le_left u.re 1) (abs_nonneg _)).trans_eq ?_
    rw [ray]; split
    next h => simp [abs_of_pos h]
    next h => simp [abs_of_nonpos (not_lt.mp h)]

private lemma primitive {u : ℂ} (hu : 0 < u.re) (a : Fin 2) :
    (∫ x in Ioi 0, (weight a 0 x : ℂ) * value (u*x)) =
      if a = 0 then u⁻¹/2 else u⁻¹^2/2 := by
  let g (x : ℝ) := (1+u*x)⁻¹
  let F (x : ℝ) := if a = 0 then -u⁻¹/2 * g x^2 else u⁻¹^2/2 * (g x^2-2*g x)
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  have hi : IntegrableOn (fun x => (weight a 0 x : ℂ) * value (u*x)) (Ioi 0) := by
    refine (rays_integrable hu a).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [ray, ite_eq_left (show 0 < x from hx)]
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt F ((weight a 0 x:ℂ)*value (u*x)) x := by
    intro x hx
    have hx' : 0 ≤ x := hx
    have hz : 1+u*x ≠ 0 := fun e => by
      have h := congrArg Complex.re e
      simp at h; nlinarith
    have hg : HasDerivAt g (-u/(1+u*x)^2) x := by
      simpa only [Complex.ofReal_one,mul_one] using!
        ((((hasDerivAt_id' x).ofReal_comp.const_mul u).const_add 1).inv hz)
    by_cases ha : a = 0
    · simp only [F,ha,ite_true,weight,zero_mul,cos_zero,Complex.ofReal_one,one_mul]
      convert (hg.pow 2).const_mul (-u⁻¹/2) using 1
      norm_num [value,g]; field_simp
    · simp only [F,ha,ite_false,weight,zero_mul,sinc_zero,mul_one]
      convert ((hg.pow 2).sub (hg.const_mul 2)).const_mul (u⁻¹^2/2) using 1
      norm_num [value,g]; field_simp; ring
  have ht : Tendsto g atTop (𝓝 0) := by
    apply tendsto_inv₀_cobounded.comp
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_atTop_mono (fun x => Complex.re_le_norm (1+u*x)) ?_
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add_atTop (tendsto_id.const_mul_atTop hu)
  have hF : Tendsto F atTop (𝓝 0) := by
    unfold F; split
    · simpa using (ht.pow 2).const_mul (-u⁻¹/2)
    · simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using
        ((ht.pow 2).sub (ht.const_mul 2)).const_mul (u⁻¹^2/2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hF]
  simp [F,g]; split <;> ring

private lemma integral_rays {u : ℂ} (hu : 0 < u.re) (a : Fin 2) :
    (∫ x, (weight a 0 x:ℂ) * value (ray u x)) =
      if a = 0 then ↑u⁻¹.re else Complex.I * ↑(u⁻¹^2).im := by
  have h := rays_integrable hu a
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) h, compl_Ioi]
  have hi := integral_comp_neg_Ioi 0 (fun x => (weight a 0 x:ℂ)*value (ray u x))
  rw [neg_zero] at hi
  rw [← hi]
  have hp : (∫ x in Ioi 0, (weight a 0 x:ℂ)*value (ray u x)) =
      ∫ x in Ioi 0, (weight a 0 x:ℂ)*value (u*x) := by
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [ray, ite_eq_left (show 0 < x from hx)]
  have hm : (∫ x in Ioi 0, (weight a 0 (-x):ℂ)*value (ray u (-x))) =
      (if a = 0 then (1:ℂ) else -1) * ∫ x in Ioi 0, (weight a 0 x:ℂ)*value (conj u*x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [ray, ite_eq_right (not_lt.mpr (neg_nonpos.mpr (show 0 < x from hx).le)), neg_neg]
    unfold weight; split <;> simp
  simp only [hp,hm,primitive hu,primitive (by simpa using hu : 0 < (conj u).re),← map_inv₀,← map_pow]
  split <;> apply Complex.ext <;> simp only [one_mul,neg_one_mul,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.conj_re,
    Complex.conj_im,Complex.I_mul_re,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

include r in
theorem limits (N j : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hk : Tendsto (fun l => ((j l:ℝ)+1)/N l) atTop (𝓝 0)) :
    Tendsto (fun l => (N l:ℂ) * coeff γ (N l) (0,j l)) atTop (𝓝 (↑r.u⁻¹.re/↑(√π))) ∧
    Tendsto (fun l => (N l:ℂ)^2/((j l:ℂ)+1) * coeff γ (N l) (1,j l)) atTop
      (𝓝 (Complex.I * ↑(r.u⁻¹^2).im / ↑(√π))) := by
  have both (a : Fin 2) := (scaled_limit r a (tendsto_natCast_atTop_atTop.comp hN) hk).div_const
    (↑(√π):ℂ)
  simp_rw [integral_rays r.right] at both
  constructor
  · refine (both 0).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with l hl
    exact (substitute 0 hl (j l)).symm
  · refine (both 1).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with l hl
    exact (substitute 1 hl (j l)).symm

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] {D : Modes H B} {σ : ℕ → ℝ}

include r in
theorem obstruction (S : TraceSystem D σ) (x : ℕ → H) {C : ℝ} (hx : ∀ n > 0, ‖x n‖ ≤ C)
    (hz : ∀ n i, D.z (x n) i = coeff γ n i) : ¬ Tendsto (ratio σ) atTop (𝓝 1) := by
  have hp : 0 < Complex.normSq r.u := Complex.normSq_pos.mpr fun e => by
    have h := r.right; simp [e] at h
  have hr : 0 < r.u⁻¹.re := by rw [Complex.inv_re]; exact div_pos r.right hp
  have hi : 0 < r.u⁻¹.im := by rw [Complex.inv_im]; exact div_pos (neg_pos.mpr r.down) hp
  have hq : 0 < (r.u⁻¹^2).im := by rw [sq,Complex.mul_im]; positivity
  have h : 0 < ((↑r.u⁻¹.re / ↑(√π)) * (Complex.I * ↑(r.u⁻¹^2).im / ↑(√π))).im := by
    rw [div_mul_div_comm,← Complex.ofReal_mul,Complex.div_im,Complex.ofReal_im,mul_zero,zero_div,
      Complex.im_ofReal_mul,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Complex.norm_real]
    rw [sub_zero,norm_of_nonneg (by positivity : 0 ≤ √π*√π)]
    positivity
  apply S.moment_obstruction x hx h
  simpa only [hz] using limits r

end Steklov.Pole
