module

public import Steklov.Length
public import Steklov.Lipschitz
public import Steklov.Reduction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring

/-! Geometric input in a strip, before choosing any test functions. The
coordinate `r` is clamped at the two ends of the strip. `e` is a Lipschitz
extension of the inverse angular coordinate, valued in the complex plane so
that there is no jump at the cut. Seams in the interior can be discarded. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Set Filter Real Collar Pole
open scoped Topology ENNReal NNReal

variable {Ω : Set ℂ} {h : ℝ} {F : ℝ → ℝ → Frame} {l : Loop Ω}

theorem Loop.area_zero (a : Loop Ω) : volume (frontier Ω) = 0 := by
  let E := Complex.measurableEquivRealProd
  have hl := Complex.equivRealProdCLM.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le
    zero_le_one (a.γ '' period)
  have hf : μH[1] (E '' (frontier Ω)) ≠ ∞ := by
    have he : μH[1] (a.γ '' period) ≠ ∞ := by
      rw [a.image,← Measure.restrict_apply_univ]; exact a.finite.measure_univ_lt_top.ne
    rw [← a.image]
    exact (hl.trans_lt (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr he))).ne
  have hz := (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1:ℝ) < 2)
    (E '' frontier Ω)).resolve_right hf
  rw [hausdorffMeasure_prod_real,← Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    E.measurableEmbedding,E.injective.preimage_image] at hz
  exact hz

abbrev box (h : ℝ) : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (circle ×ˢ Ioo 0 h)

structure Tube (l : Loop Ω) (h : ℝ) (F : ℝ → ℝ → Frame) where
  pos : 0 < h
  φ : ℂ → ℂ
  K : ℝ≥0
  lip : LipschitzWith K φ
  smooth_base : ∀ᵐ s ∂volume.restrict circle, ContDiffAt ℝ 1 φ ⟨s,0⟩
  base : ∀ s ∈ period, φ ⟨s,0⟩ = l.γ s
  r : ℂ → ℝ
  e : ℂ → ℂ
  radius : LipschitzWith K r
  phase : LipschitzWith K e
  bound : ∀ z, ‖e z‖ ≤ K
  depth : ∀ z, r z ∈ Icc 0 h
  inside : ∀ z, z ∈ Ω ↔ 0 < r z
  address : ∀ s ∈ period, ∀ t ∈ Icc 0 h,
    r (φ ⟨s,t⟩) = t ∧ e (φ ⟨s,t⟩) = Complex.exp (s * Complex.I)
  good : Set ℂ
  regular : IsOpen good
  strip : good ⊆ box h
  full : good =ᵐ[volume] box h
  cover : ∀ᵐ z ∂area Ω, z ∈ φ '' good ∨ r =ᶠ[𝓝 z] fun _ => h
  inj : InjOn φ good
  inverse : ∀ z ∈ good, DifferentiableAt ℝ r (φ z) ∧ DifferentiableAt ℝ e (φ z)
  diff : ∀ z ∈ good, DifferentiableAt ℝ φ z
  first : ∀ z ∈ good, fderiv ℝ φ z 1 = (l.d^2) • (F z.re z.im).1
  second : ∀ z ∈ good, fderiv ℝ φ z Complex.I = (l.d^2) • (F z.re z.im).2
  orientation : ∀ z ∈ good, 0 < jac (F z.re z.im)

namespace Tube

variable (c : Tube l h F)

lemma coords {z} (hz : z ∈ c.good) : z.re ∈ circle ∧ z.im ∈ Ioo 0 h := c.strip hz

lemma at_point {z} (hz : z ∈ c.good) : c.r (c.φ z) = z.im ∧
    c.e (c.φ z) = Complex.exp (z.re * Complex.I) :=
  c.address _ (Ioo_subset_Icc_self (c.coords hz).1) _ (Ioo_subset_Icc_self (c.coords hz).2)

lemma lands : c.φ '' c.good ⊆ Ω := by
  rintro _ ⟨z,hz,rfl⟩
  rw [c.inside,(c.at_point hz).1]
  exact (c.coords hz).2.1

lemma det {z} (hz : z ∈ c.good) : |(fderiv ℝ c.φ z).det| = l.d^4 * jac (F z.re z.im) := by
  have he : (fderiv ℝ c.φ z).det = l.d^4 * jac (F z.re z.im) := by
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,
      Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.coe_coe]
    simp [c.first z hz,c.second z hz,jac,-Complex.ofReal_pow]; ring
  rw [he,abs_of_nonneg (mul_nonneg (by positivity) (c.orientation z hz).le)]

private lemma fubini (G : ℝ → ℝ → ℝ) (hi : IntegrableOn (fun z : ℂ => G z.re z.im) (box h)) :
    (∫ z in box h, G z.re z.im) = ∫ t in Ioo 0 h, ∫ s in circle, G s t := by
  let E := Complex.measurableEquivRealProd
  let g : ℝ × ℝ → ℝ := fun p => G p.1 p.2
  have he := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb E.measurableEmbedding
    (circle ×ˢ Ioo 0 h)
  have hg := (he.integrable_comp_emb (g := g) E.measurableEmbedding).mp hi
  refine (he.integral_comp' g).trans ?_
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hg ⊢
  exact integral_prod_symm _ hg

/-- The physical scale is in both columns of the Jacobian. The excluded
seams have measure zero in both the parameter strip and the physical plane. -/
theorem change (ho : IsOpen Ω) {f : ℂ → ℝ} (hi : IntegrableOn f Ω)
    (hz : ∀ z, (c.r =ᶠ[𝓝 z] fun _ => h) → f z = 0)
    (G : ℝ → ℝ → ℝ) (he : ∀ z ∈ c.good, l.d^4 * jac (F z.re z.im) * f (c.φ z) = G z.re z.im) :
    (∫ z in Ω, f z) = ∫ t in Ioo 0 h, ∫ s in circle, G s t := by
  have hd (z) (h : z ∈ c.good) := (c.diff z h).hasFDerivAt.hasFDerivWithinAt (s := c.good)
  have hm := c.regular.measurableSet
  have hc : ∀ᵐ z ∂volume, z ∈ Ω \ c.φ '' c.good → f z = 0 := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp c.cover] with z h₁
    exact fun h₂ => hz _ ((h₁ h₂.1).resolve_left h₂.2)
  have ha : (fun z => |(fderiv ℝ c.φ z).det| • f (c.φ z)) =ᵐ[volume.restrict c.good]
      fun z => G z.re z.im := ae_restrict_of_forall_mem hm fun z h => by
    dsimp only; rw [c.det h,smul_eq_mul,he _ h]
  have hg := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd c.inj f).mp
    (hi.mono_set c.lands)
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ho.measurableSet.nullMeasurableSet c.lands hc,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hd c.inj,
    integral_congr_ae ha,setIntegral_congr_set c.full]
  exact fubini G ((hg.congr_fun_ae ha).congr_set_ae c.full.symm)

end Tube
end Steklov.Plane
