module

public import Steklov.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pull back the two real trial functions with complex combination
`exp(iks) a(t) / √π` to arclength and inward distance coordinates. A single
Dirichlet comparison for arbitrary profiles suffices for both boundary classes. -/

@[expose] public section

noncomputable section

namespace Steklov.Collar

open MeasureTheory Real Set Filter

variable {H : Type*} [NormedAddCommGroup H] {v : Mode → H}

/-- Columns of the differential, in the order tangential, inward. -/
abbrev Frame := ℂ × ℂ

def jac (w : Frame) := w.1.re * w.2.im - w.1.im * w.2.re

def stretch (w : Frame) := w.1 + Complex.I * w.2

def density (w : Frame) (x y : ℝ) :=
  (x^2 * ‖w.2‖^2 + y^2 * ‖w.1‖^2) / jac w

lemma split_density (w : Frame) (hj : 0 < jac w) (x y : ℝ) :
    density w x y = 2*x*y + ‖(x : ℂ) * stretch w + ↑(y-x) * w.1‖^2 / jac w := by
  unfold density
  field_simp
  simp only [stretch, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, jac]
  ring

abbrev circle := Ioo (-π) π

lemma volume_circle : volume.real circle = 2*π := by
  rw [volume_real_Ioo, sub_neg_eq_add, ← two_mul, max_eq_left (by positivity)]

/-- Rayleigh competition with extensions supported in a collar of depth `h`.
The only inequality assumed here is minimality for the prescribed traces,
expressed in the coordinates of the collar. `b` is minus the normal derivative. -/
def Trial (v : Mode → H) (h : ℝ) (F : ℝ → ℝ → Frame) :=
  ∀ (j : ℕ) (a b : ℝ → ℝ), a 0 = 1 → a h = 0 → Continuous b →
  (∀ t, HasDerivAt a (-b t) t) →
  π * (‖v (0,j)‖^2 + ‖v (1,j)‖^2) ≤
    ∫ t in Ioo 0 h, ∫ s in circle, density (F s t) (((j : ℝ)+1)*a t) (b t)

def profile (h k t : ℝ) := exp (-(k*t)) * (1 - t^6/h^6)

def speed (h k t : ℝ) := k * profile h k t + exp (-(k*t)) * (6/h^6 * t^5)

lemma profile_deriv (h k t : ℝ) : HasDerivAt (profile h k) (-speed h k t) t := by
  have ht := (hasDerivAt_id' t).const_mul k
  have hp := (((hasDerivAt_id' t).pow 6).div_const (h^6)).const_sub 1
  convert ht.neg.exp.mul hp using 1
  · rfl
  unfold speed profile
  norm_num
  ring

private lemma base_integral {h : ℝ} (hh : 0 < h) (k : ℝ) :
    (∫ t in Ioo 0 h, 2*π * (2*(k*profile h k t)*speed h k t)) = 2*π*k := by
  have hd (t : ℝ) : HasDerivAt (fun x => -k * profile h k x ^ 2)
      (2*(k*profile h k t)*speed h k t) t := by
    convert ((profile_deriv h k t).pow 2).const_mul (-k) using 1
    norm_num; ring
  have hc : Continuous (fun t => 2*(k*profile h k t)*speed h k t) := by
    unfold speed profile; fun_prop
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp [profile, hh.ne']

def cost (w : Frame) (h k t : ℝ) :=
  ‖(↑(k * profile h k t) : ℂ) * stretch w +
    ↑(speed h k t - k * profile h k t) * w.1‖^2 / jac w

def scale (k t : ℝ) := k^2 * exp (-(2*k*t))

lemma cost_le {w : Frame} {h k t m M : ℝ} (hh : 0 < h) (hk : 1 ≤ k)
    (ht : t ∈ Ioo 0 h) (hm : 0 < m) (hj : m ≤ jac w) (hu : ‖w.1‖ ≤ M) :
    cost w h k t ≤ scale k t * (2/m * (‖stretch w‖^2 + (6/h^6*M)^2 * t^10)) := by
  have h₀ := ht.1
  have h₁ := ht.2
  have hM := (norm_nonneg _).trans hu
  have hk' : 0 < k := by linarith
  have hs : 0 ≤ 1 - t^6/h^6 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ h₀.le h₁.le _))
  have hp : 0 ≤ profile h k t := mul_nonneg (exp_pos _).le hs
  have hp' : profile h k t ≤ exp (-(k*t)) := mul_le_of_le_one_right (exp_pos _).le
    (sub_le_self _ (by positivity))
  let a := k * exp (-(k*t)) * ‖stretch w‖
  let b := k * exp (-(k*t)) * (6/h^6*M*t^5)
  have ha : ‖(↑(k * profile h k t) : ℂ) * stretch w‖ ≤ a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    unfold a; gcongr
  have hb : ‖(↑(speed h k t - k * profile h k t) : ℂ) * w.1‖ ≤ b := by
    rw [norm_mul, Complex.norm_real, speed, add_sub_cancel_left,
      Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (show 1 * exp (-(k*t)) * (6/h^6*M*t^5) ≤ b by unfold b; gcongr)
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  unfold cost
  refine (div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le_of_le ha hb) 2) hm hj).trans ?_
  have he : exp (-(2*k*t)) = exp (-(k*t)) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  rw [scale, he]
  refine (div_le_div_of_nonneg_right (show (a+b)^2 ≤ 2*(a^2+b^2) by nlinarith [sq_nonneg (a-b)])
    hm.le).trans_eq ?_
  unfold a b; ring

private lemma gamma {k : ℝ} (hk : 0 < k) (q : ℕ) :
    (∫ t in Ioi 0, scale k t * t^(q+1)) =
      ((q+1).factorial : ℝ) / 2^(q+2) / k^q := by
  have hg := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < (↑(q+1) : ℝ)+1)
    (show 0 < 2*k by positivity)
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right, ← Nat.cast_succ] at hg
  simp only [rpow_natCast] at hg
  simp only [scale, mul_assoc (k^2), mul_comm (exp _)]
  rw [integral_const_mul, hg, div_pow, mul_pow, show (q+1).succ = q+2 from rfl,
    pow_add k q 2, one_pow]
  field_simp

/-- An integrated distortion of order `t^(q+1)` gives order `k^(-q)` excess. -/
theorem pair {F : ℝ → ℝ → Frame} {h C : ℝ} {q : ℕ} (hh : 0 < h) (hc : 0 ≤ C)
    (trial : Trial v h F)
    (hj : ∀ t ∈ Ioo 0 h, ∀ s ∈ circle, 0 < jac (F s t))
    (hs : ∀ k, 1 ≤ k → ∀ t ∈ Ioo 0 h,
      (∫ s in circle, cost (F s t) h k t) ≤ C * (scale k t * t^(q+1))) : PairEstimate v q := by
  refine ⟨C * ((q+1).factorial / 2^(q+2)) / π, by positivity, fun j => ?_⟩
  let k := (j : ℝ)+1
  have hk : 1 ≤ k := by simp [k]
  have hk' : 0 < k := by linarith
  have htr := trial j (profile h k) (speed h k) (by simp [profile]) (by simp [profile, hh.ne'])
    (by unfold speed profile; fun_prop) (profile_deriv h k)
  let f := fun t => 2*π * (2*(k*profile h k t)*speed h k t)
  let g := fun t => scale k t * t^(q+1)
  have hf : IntegrableOn f (Ioo 0 h) := by
    have : Continuous f := by unfold f speed profile; fun_prop
    exact (this.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hg : IntegrableOn g (Ioi 0) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [gamma hk'] at hzero
    exact (ne_of_gt (by positivity)) hzero
  have hg' : IntegrableOn g (Ioo 0 h) := hg.mono_set Ioo_subset_Ioi_self
  apply le_of_mul_le_mul_left _ pi_pos
  refine htr.trans <| le_trans (b := ∫ t in Ioo 0 h, f t + C*g t) ?_ ?_
  · refine integral_mono_of_nonneg ?_ (hf.add (hg'.const_mul _)) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        setIntegral_nonneg measurableSet_Ioo fun s h => ?_
      exact div_nonneg (by positivity) (hj t ht s h).le
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      have hi := hs k hk t ht
      have he : (fun s => density (F s t) (k*profile h k t) (speed h k t)) =ᵐ[volume.restrict circle]
          fun s => 2*(k*profile h k t)*speed h k t + cost (F s t) h k t :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun s h => split_density _ (hj t ht s h) _ _
      change (∫ s in circle, density (F s t) (k*profile h k t) (speed h k t)) ≤ _
      rw [integral_congr_ae he]
      by_cases hcost : IntegrableOn (fun s => cost (F s t) h k t) circle
      · rw [integral_add (integrable_const _) hcost, setIntegral_const, volume_circle, smul_eq_mul]
        exact add_le_add le_rfl hi
      · have hn : ¬ IntegrableOn (fun s => 2*(k*profile h k t)*speed h k t +
            cost (F s t) h k t) circle := fun e => hcost ((integrable_add_iff_integrable_right
            (integrable_const (2*(k*profile h k t)*speed h k t))).mp e)
        rw [integral_undef hn]
        have hp : 0 ≤ profile h k t := mul_nonneg (exp_pos _).le (sub_nonneg.mpr
          ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ ht.1.le ht.2.le _)))
        have := ht.1
        unfold f speed g scale; positivity
  · rw [integral_add hf (hg'.const_mul _), integral_const_mul C]
    have hmono : (∫ t in Ioo 0 h, g t) ≤ ∫ t in Ioi 0, g t :=
      setIntegral_mono_set hg (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (by unfold scale; positivity) (pow_nonneg ht.le _))
        (Eventually.of_forall fun _ hx => hx.1)
    refine (add_le_add (base_integral hh k).le (mul_le_mul_of_nonneg_left hmono hc)).trans_eq ?_
    unfold g
    rw [gamma hk']
    dsimp only [k]; field_simp

end Steklov.Collar
