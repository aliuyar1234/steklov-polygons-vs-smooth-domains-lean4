module

public import Steklov.Moments
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real orthogonality on the arclength interval and completeness via
Parseval on the additive circle. -/

@[expose] public section

noncomputable section

namespace Steklov.Pole

open Real Set MeasureTheory Filter

private lemma ordered : -π < π := neg_lt_self pi_pos

private lemma int_cos (m : ℤ) : (∫ x in period, cos (m*x)) = if m = 0 then 2*π else 0 := by
  by_cases hm : m = 0
  · simp [hm,period,volume_real_Icc,sub_neg_eq_add,← two_mul,max_eq_left (by positivity : 0 ≤ 2*π)]
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hd (x : ℝ) : HasDerivAt (fun t => sin (m*t)/m) (cos (m*x)) x := by
    simpa [h] using (((hasDerivAt_id' x).const_mul (m:ℝ)).sin.div_const m)
  have hc : Continuous (fun x : ℝ => cos (m*x)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ordered.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp [mul_neg,hm]

private lemma int_sin (m : ℤ) : (∫ x in period, sin (m*x)) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hd (x : ℝ) : HasDerivAt (fun t => -cos (m*t)/m) (sin (m*x)) x := by
    simpa [h] using (((hasDerivAt_id' x).const_mul (m:ℝ)).cos.neg.div_const m)
  have hc : Continuous (fun x : ℝ => sin (m*x)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ordered.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp [mul_neg]

private lemma cross (m n : ℤ) : (∫ x in period, sin (m*x)*cos (n*x)) = 0 := by
  have hi (k : ℤ) : IntegrableOn (fun x => sin (k*x)) period :=
    (show Continuous _ by fun_prop).integrableOn_Icc
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← integral_const_mul,mul_zero]
  have e := (integral_add (hi (m-n)) (hi (m+n)))
  rw [int_sin,int_sin,add_zero] at e
  simp only [Int.cast_sub,Int.cast_add,sub_mul,add_mul] at e
  simp only [← mul_assoc,two_mul_sin_mul_cos]
  exact e

theorem trig_product (i j : Mode) :
    (∫ s in period, trig i s * trig j s) = if i = j then π else 0 := by
  let m : ℤ := i.2+1
  let n : ℤ := j.2+1
  have hm : freq i = m := by simp [freq,m]
  have hn : freq j = n := by simp [freq,n]
  have hs : m+n ≠ 0 := by unfold m n; omega
  have hd : m-n = 0 ↔ i.2 = j.2 := by unfold m n; omega
  have hi (k : ℤ) : IntegrableOn (fun x => cos (k*x)) period :=
    (show Continuous _ by fun_prop).integrableOn_Icc
  simp only [trig, hm, hn, Prod.ext_iff]
  by_cases ha : i.1 = 0 <;> by_cases hb : j.1 = 0
  · have e := integral_add (hi (m-n)) (hi (m+n))
    rw [int_cos,int_cos,ite_eq_right hs,add_zero] at e
    simp only [hd,Int.cast_sub,Int.cast_add,sub_mul,add_mul,
      ← two_mul_cos_mul_cos,mul_assoc,integral_const_mul] at e
    simp only [ha,hb,ite_true,true_and]
    split <;> split at e <;> first | contradiction | linarith
  · simpa only [ha,hb,Ne.symm hb,ite_true,ite_false,false_and,mul_comm (sin _)] using cross n m
  · have h : i.1 ≠ j.1 := fun e => ha (e.trans hb)
    simpa only [ha,hb,h,ite_true,ite_false,false_and] using cross m n
  · have h : i.1 = j.1 := by omega
    have e := integral_sub (hi (m-n)) (hi (m+n))
    rw [int_cos,int_cos,ite_eq_right hs,sub_zero] at e
    simp only [hd,Int.cast_sub,Int.cast_add,sub_mul,add_mul,
      ← two_mul_sin_mul_sin,mul_assoc,integral_const_mul] at e
    simp only [hb,h,ite_false,true_and]
    split <;> split at e <;> first | contradiction | linarith

lemma trig_cont (i : Mode) : Continuous (trig i) := by unfold trig; split <;> fun_prop

theorem trig_complete {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict period))
    (hc : (∫ s in period, f s) = 0) (hz : ∀ i, (∫ s in period, trig i s * f s) = 0) :
    (∫ s in period, f s^2) = 0 := by
  have hv (n : ℤ) : (∫ s in period, cos (n*s)*f s) = 0 ∧
      (∫ s in period, sin (n*s)*f s) = 0 := by
    have h (j : ℕ) := And.intro (hz (0,j)) (hz (1,j))
    simp [trig,freq] at h
    rcases n with _|j
    · rename_i n
      cases n with
      | zero => simp [hc]
      | succ j => simpa using h j
    · rw [show ((Int.negSucc j):ℝ) = -((j:ℝ)+1) by norm_cast]
      simpa only [neg_mul, cos_neg, sin_neg, integral_neg, neg_eq_zero] using h j
  let F := fun x => (f x:ℂ)
  have hl : MemLp F 2 (volume.restrict period) :=
    hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (Complex.norm_real _).le)
  have he (n : ℤ) : AddCircle.fourierCoeffOn ordered F n = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le ordered.le,
      ← integral_Icc_eq_integral_Ioc]
    suffices (∫ s in period, AddCircle.fourier (-n) (s : AddCircle (π - -π)) • F s) = 0 by
      rw [this,smul_zero]
    have hi (g : ℝ → ℝ) (hg : Continuous g) :
        IntegrableOn (fun s => (↑(g s*f s):ℂ)) period := by
      have hg' : MemLp g 2 (volume.restrict period) :=
        (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
          (hg.norm.pow 2).integrableOn_Icc
      exact (hg'.integrable_mul hf).ofReal
    have heq (s : ℝ) : AddCircle.fourier (-n) (s : AddCircle (π - -π)) • F s =
        ↑(cos ((-n:ℤ)*s)*f s) + ↑(sin ((-n:ℤ)*s)*f s)*Complex.I := by
      rw [AddCircle.fourier_coe_apply,smul_eq_mul,sub_neg_eq_add,← two_mul]
      have h : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
      rw [show 2*(π:ℂ)*Complex.I*↑(-n)*s/↑(2*π:ℝ) = ↑(((-n:ℤ):ℝ)*s)*Complex.I by
        push_cast; field_simp, Complex.exp_mul_I]
      unfold F; push_cast; ring
    simp_rw [heq]
    rw [integral_add (hi _ (by fun_prop)) ((hi _ (by fun_prop)).mul_const _),integral_mul_const,
      integral_complex_ofReal,integral_complex_ofReal,(hv _).1,(hv _).2]
    simp
  have hs := (AddCircle.hasSum_sq_fourierCoeffOn ordered
    (hl.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))).tsum_eq
  simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0),tsum_zero, F, Complex.norm_real,
    Real.norm_eq_abs,sq_abs,intervalIntegral.integral_of_le ordered.le,smul_eq_mul] at hs
  rw [integral_Icc_eq_integral_Ioc]
  exact (mul_eq_zero.mp hs.symm).resolve_left (inv_ne_zero (sub_pos.mpr ordered).ne')

end Steklov.Pole
