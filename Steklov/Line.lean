module

public import Steklov.Fourier
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Comparison of the coefficients of a periodized test function with integrals
on the line. We estimate only positive frequencies, dropping the others in Parseval. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real MeasureTheory Set
open scoped ContDiff

def lineCoeff (f : ℝ → ℝ) (j : ℕ) : ℂ :=
  ((2 * π)⁻¹ : ℝ) • ∫ x : ℝ, Complex.exp (-↑(↑(j + 1) * x) * Complex.I) * f x

variable {f : ℝ → ℝ}

private lemma shifted (f : ℝ → ℝ) (j : ℕ) (d : ℝ) :
    lineCoeff (fun s => f (s + d)) j =
      Complex.exp (↑(↑(j + 1) * d) * Complex.I) * lineCoeff f j := by
  rw [lineCoeff, lineCoeff, mul_smul_comm, ← integral_const_mul]
  congr 1
  refine (integral_sub_right_eq_self (μ := volume) _ d).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [sub_add_cancel, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma half_period : -π < π := neg_lt_self pi_pos

private lemma line_eq (hs : tsupport f ⊆ Ioo (-π) π) (j : ℕ) :
    lineCoeff f j = AddCircle.fourierCoeffOn half_period (fun x => (f x : ℂ)) (↑(j + 1)) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_neg_eq_add, ← two_mul,
    intervalIntegral.integral_of_le half_period.le, one_div]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold lineCoeff
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    congr 2
    field_simp
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hx (Ioo_subset_Ioc_self (hs h)))]

private lemma positive_freq (hf : Continuous f) (hs : tsupport f ⊆ Ioo (-π) π) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖lineCoeff f j‖ ^ 2 ≤ (2 * π)⁻¹ * ∫ x, f x ^ 2 := by
  have h : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans Ioo_subset_Icc_self)
  have hl : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc (-π) π)) :=
    (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
      (h.comp_left (show ((0 : ℝ) : ℂ) = 0 by simp))
  have ht := AddCircle.hasSum_sq_fourierCoeffOn half_period hl
  let k : ℕ → ℤ := fun j => ↑(j + 1)
  have hi : Function.Injective k := by intro a b h; dsimp [k] at h; omega
  have hp := (ht.summable.sum_le_tsum ((Finset.range n).image k) (fun _ _ => sq_nonneg _)).trans_eq
    ht.tsum_eq
  rw [Finset.sum_image hi.injOn, sub_neg_eq_add, ← two_mul, smul_eq_mul,
    intervalIntegral.integral_of_le half_period.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    at hp
  · simpa only [k, line_eq hs, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hp
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (f := f) (fun h' => hx (Ioo_subset_Ioc_self (hs h')))]

private lemma line_deriv (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo (-π) π) (j : ℕ) :
    ‖lineCoeff (deriv f) j‖ = ↑(j + 1) * ‖lineCoeff f j‖ := by
  have hd : ∀ x ∈ uIcc (-π) π, HasDerivAt (fun y => (f y : ℂ)) (↑(deriv f x)) x :=
    fun x _ => ((hf.differentiable (by simp)) x).hasDerivAt.ofReal_comp
  have hz := AddCircle.fourierCoeffOn_of_hasDerivAt half_period (f' := fun x => (↑(deriv f x) : ℂ))
    (show (↑(j + 1) : ℤ) ≠ 0 by omega) hd
    ((Complex.continuous_ofReal.comp (hf.continuous_deriv (by simp))).intervalIntegrable _ _)
  have hp : f π = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl π) (hs h).2
  have hm : f (-π) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl _) (hs h).1
  rw [hp, hm, sub_self, mul_zero, zero_sub, ← line_eq hs,
    ← line_eq (tsupport_deriv_subset.trans hs)] at hz
  have he : (↑(j + 1) : ℂ) * Complex.I * lineCoeff f j = lineCoeff (deriv f) j := by
    rw [hz]
    have hn : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    push_cast
    field_simp
    ring
  rw [← he, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : Modes H B}

/-- On compact smooth functions `put` takes the class of the periodization
modulo constants. Its coefficients are the integrals over the entire line. -/
structure Arcs (D : Modes H B) extends Arclength D where
  put : (ℝ → ℝ) → H
  coeff_put : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ j, D.coeff j (put f) = lineCoeff f j

theorem Arcs.translates (a : Arcs D) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo (-π) π)
    {M : ℝ} {N : ℕ}
    (h₀ : (2 * π)⁻¹ * (∫ x, f x ^ 2) ≤ M / N)
    (h₁ : (2 * π)⁻¹ * (∫ x, deriv f x ^ 2) ≤ M * N) :
    Translates a.toArclength M N (a.put f) (a.put fun x => f (x + (N : ℝ)⁻¹))
      (a.put fun x => f (x + -(N : ℝ)⁻¹)) := by
  have h : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans Ioo_subset_Icc_self)
  have hphase (d : ℝ) (j : ℕ) : D.coeff j (a.put fun x => f (x + d)) =
      Complex.exp (↑(↑(j + 1) * d) * Complex.I) * D.coeff j (a.put f) := by
    rw [a.coeff_put (fun x => f (x + d)) (hf.comp (contDiff_id.add contDiff_const))
      (h.comp_homeomorph (Homeomorph.addRight d)), a.coeff_put f hf h]
    exact shifted f j d
  constructor
  · intro n
    simp_rw [a.coeff_put f hf h]
    exact (positive_freq hf.continuous hs n).trans h₀
  · intro n
    have ht := (positive_freq (hf.continuous_deriv (by simp))
      (tsupport_deriv_subset.trans hs) n).trans h₁
    simpa only [a.coeff_put f hf h, line_deriv hf hs, mul_pow] using ht
  · intro j; simpa only [div_eq_mul_inv] using hphase (N : ℝ)⁻¹ j
  · intro j; simpa only [div_eq_mul_inv, mul_neg, Complex.ofReal_neg] using hphase (-(N : ℝ)⁻¹) j

end Steklov
