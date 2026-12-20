module

public import Steklov.Trials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite Fourier sums on the parameter strip. Orthogonality is used
before integration in depth. A bound for the two lifts at each individual
frequency would not by itself bound the energy of their superposition. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Tube

open MeasureTheory Real Set Collar Pole
open scoped RealInnerProductSpace

lemma rate_cont (i : Mode) : Continuous (rate i) := by unfold rate; split <;> fun_prop

lemma rate_product (i j : Mode) :
    (∫ s in period, rate i s * rate j s) = if i = j then π else 0 := by
  have he (k : Mode) (s) : rate k s =
      (if k.1 = 0 then (-1:ℝ) else 1) * trig (k.1.rev,k.2) s := by
    obtain ⟨r,n⟩ := k
    fin_cases r <;> simp [rate,trig,freq,Fin.rev]
  simp_rw [he,mul_mul_mul_comm (ite _ _ _) (trig _ _) (ite _ _ _),integral_const_mul,
    trig_product,Prod.mk.injEq,Fin.rev_inj,← Prod.ext_iff]
  by_cases h : i = j
  · subst j; simp; split <;> ring
  · simp [h]

lemma modes_sq (S : Finset Mode) (b : Mode → ℝ) (w : Mode → ℝ → ℝ)
    (hc : ∀ i, Continuous (w i))
    (ho : ∀ i j, (∫ s in period, w i s * w j s) = if i = j then π else 0) :
    (∫ s in circle, (∑ i ∈ S, b i * w i s)^2) = π * ∑ i ∈ S, (b i)^2 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc]
  let P (i j : Mode) (s : ℝ) := (b i * w i s) * (b j * w j s)
  have hi (i j) : IntegrableOn (P i j) period :=
    ((continuous_const.mul (hc i)).mul (continuous_const.mul (hc j))).integrableOn_Icc
  simp only [sq,Finset.sum_mul_sum]
  rw [integral_finsetSum S (f := fun i s => ∑ j ∈ S, P i j s)
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum S (f := P i) (fun j _ => hi i j)]
  simp only [P,mul_mul_mul_comm (b i) (w i _) (b _),integral_const_mul,ho]
  rw [Finset.sum_eq_single_of_mem i hi' (fun j _ hj => by simp [Ne.symm hj]),ite_eq_left rfl,mul_comm]

def radial (h k t : ℝ) := (k * profile h k t)^2 + (speed h k t)^2

lemma radial_cont (h k : ℝ) : Continuous (radial h k) := by
  unfold radial speed profile; fun_prop

lemma radial_bound {h k : ℝ} (hh : 0 < h) (hk : 1 ≤ k) :
    (∫ t in Ioo 0 h, radial h k t) ≤ (1 + (1+6/h)^2) * k := by
  have hk' : 0 < k := by linarith
  have hc : Continuous (scale k) := by unfold scale; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x => -(k/2) * exp (-(2*k*x))) (scale k t) t := by
    convert (((hasDerivAt_id' t).const_mul (2*k)).neg.exp.const_mul (-(k/2))) using 1
    simp only [scale,Pi.neg_apply]; ring
  have he : (∫ t in Ioo 0 h, scale k t) ≤ k := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    simp only [mul_zero,neg_zero,exp_zero,mul_one]
    nlinarith [exp_pos (-(2*k*h))]
  refine le_trans (b := ∫ t in Ioo 0 h, (1 + (1+6/h)^2) * scale k t) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      ((hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    have ht' := ht.1
    have hp : 0 ≤ profile h k t := mul_nonneg (exp_pos _).le (sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ ht.1.le ht.2.le _)))
    have ha : k * profile h k t ≤ k * exp (-(k*t)) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (by positivity))) hk'.le
    have hb : speed h k t ≤ k * exp (-(k*t)) * (1+6/h) := by
      unfold speed
      rw [mul_add _ 1,mul_one]
      apply add_le_add ha
      calc
        _ ≤ k * exp (-(k*t)) * (6/h^6 * h^5) := by
          gcongr
          · exact le_mul_of_one_le_left (exp_pos _).le hk
          · exact ht.2.le
        _ = _ := by field_simp
    have hn : 0 ≤ speed h k t := by unfold speed; positivity
    have he' : exp (-(2*k*t)) = exp (-(k*t)) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
    refine (add_le_add (pow_le_pow_left₀ (by positivity) ha 2)
      (pow_le_pow_left₀ hn hb 2)).trans_eq ?_
    dsimp only [scale]; rw [he']; ring
  · rw [integral_const_mul]; gcongr

lemma strip_bound (S : Finset Mode) (b : Mode → ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t in Ioo 0 h, ∑ i ∈ S, (b i)^2 * radial h (freq i) t) ≤
      (1 + (1+6/h)^2) * ∑ i ∈ S, freq i * (b i)^2 := by
  have hi (i) : IntegrableOn (fun t => (b i)^2 * radial h (freq i) t) (Ioo 0 h) :=
    ((radial_cont _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (radial_bound hh (show 1 ≤ freq i by simp [freq]))
    (sq_nonneg _)).trans_eq (by ring)

end Steklov.Plane.Tube
