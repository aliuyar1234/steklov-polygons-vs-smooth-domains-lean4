module

public import Steklov.Harmonic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The pointwise Laplace equation inside the domain gives exactly the
compact-test equation on the gradient graph. No smoothness at vertices. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology Laplacian

variable {Ω : Set ℂ} {u : H1 Ω} {f ψ : ℂ → ℝ}

private lemma parts (hf : ∀ z ∈ Ω, ContDiffAt ℝ 1 f z) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) (v : ℂ) :
    IntegrableOn (fun z => fderiv ℝ ψ z v * f z) Ω ∧
    IntegrableOn (fun z => ψ z * fderiv ℝ f z v) Ω ∧
    (∫ z in Ω, ψ z * fderiv ℝ f z v) = -∫ z in Ω, fderiv ℝ ψ z v * f z := by
  have h₁ : ContinuousOn f (tsupport ψ) := fun z hz => (hf z (hs hz)).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun z => fderiv ℝ f z v) (tsupport ψ) := fun z hz =>
    (((hf z (hs hz)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hi : Integrable fun z => fderiv ℝ ψ z v * f z := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
      (ContinuousOn.integrableOn_compact hc
        (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul h₁))
    exact fun z h => by_contra fun hz => h (by simp [fderiv_of_notMem_tsupport ℝ hz])
  have hj : Integrable fun z => ψ z * fderiv ℝ f z v :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left ψ _).trans (subset_tsupport ψ))).mp
        (ContinuousOn.integrableOn_compact hc (hψ.continuous.continuousOn.mul h₂))
  have hk : Integrable fun z => ψ z * f z :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left ψ _).trans (subset_tsupport ψ))).mp
        (ContinuousOn.integrableOn_compact hc (hψ.continuous.continuousOn.mul h₁))
  refine ⟨hi.integrableOn,hj.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (mt (@hs z) hz),zero_apply,zero_mul])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hk
    (fun z _ => hψ.differentiable (by simp) z) (fun z hz => (hf z (hs hz)).differentiableAt one_ne_zero)

/-- The second component of the Sobolev graph agrees a.e. with the gradient
of any interior C¹ representative of its first component. -/
theorem HasWeakGradient.classical (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasWeakGradient u.val.1 u.val.2) (he : ⇑u.val.1 =ᵐ[area Ω] f)
    (hf : ∀ z ∈ Ω, ContDiffAt ℝ 1 f z) : ⇑u.val.2 =ᵐ[area Ω] gradient f := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ha (v : ℂ) : ∀ᵐ z ∂area Ω, ⟪v,u.val.2 z⟫ - fderiv ℝ f z v = 0 := by
    have h₁ : IntegrableOn (fun z => ⟪v,u.val.2 z⟫) Ω :=
      ((Lp.memLp u.val.2).const_inner v).integrable (by norm_num)
    have h₂ : ContinuousOn (fun z => fderiv ℝ f z v) Ω := fun z hz =>
      (((hf z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
    refine (ae_restrict_iff' ho.measurableSet).mpr
      (ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (h₁.locallyIntegrableOn.sub (h₂.locallyIntegrableOn ho.measurableSet)) ?_)
    intro ψ hψ hc hs
    obtain ⟨hi,hj,hp⟩ := parts hf hψ hc hs v
    have hm := memLp_compact hb.isCompact_closure hψ.continuous.continuousOn
      (μ := area Ω) (ae_restrict_of_forall_mem ho.measurableSet fun _ hz => subset_closure hz)
    have hk : IntegrableOn (fun z => ψ z * ⟪v,u.val.2 z⟫) Ω :=
      hm.integrable_mul ((Lp.memLp u.val.2).const_inner v)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),zero_smul])]
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub hk hj,hp,sub_neg_eq_add,add_comm,← integral_add hi hk]
    exact (integral_congr_ae (he.mono fun _ h => by rw [h])).trans (hg ψ hψ hc hs v)
  filter_upwards [ha 1,ha Complex.I] with z hr hi
  simp only [← inner_gradient_left,Complex.inner] at hr hi
  simp [sub_eq_zero] at hr hi
  exact Complex.ext hr hi

def ClassicallyHarmonic (u : H1 Ω) := ∃ f : ℂ → ℝ, ⇑u.val.1 =ᵐ[area Ω] f ∧
  ∀ z ∈ Ω, ContDiffAt ℝ 2 f z ∧ Δ f z = 0

theorem WeaklyHarmonic.iff_classical (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasWeakGradient u.val.1 u.val.2) : WeaklyHarmonic u ↔ ClassicallyHarmonic u := by
  constructor
  · intro h
    obtain ⟨f,he,hf⟩ := h.representative ho hb hg
    exact ⟨f,he,fun z hz => ⟨(hf z hz).1,(hf z hz).2.self_of_nhds⟩⟩
  rintro ⟨f,he,hf⟩ ψ hψ hc hs
  have hx := HasWeakGradient.classical ho hb hg he fun z hz => (hf z hz).1.of_le (by norm_num)
  let d (v z : ℂ) := fderiv ℝ f z v
  have hd (v : ℂ) (z) (hz : z ∈ Ω) : ContDiffAt ℝ 1 (d v) z :=
    ((hf z hz).1.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  obtain ⟨ha,hb,hr⟩ := parts (hd 1) hψ hc hs 1
  obtain ⟨hc,hd,hi⟩ := parts (hd Complex.I) hψ hc hs Complex.I
  have hz : (∫ z in Ω, ψ z * fderiv ℝ (d 1) z 1) +
      (∫ z in Ω, ψ z * fderiv ℝ (d Complex.I) z Complex.I) = 0 := by
    rw [← integral_add hb hd]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hd := ((hf z hz).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hr := (hf z hz).2
    simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hr
    simp only [d,fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,comp_zero,
      zero_add,flip_apply,← mul_add,hr,mul_zero]
  rw [hr,hi,← neg_add,neg_eq_zero,← integral_add ha hc] at hz
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [hx] with z hz
  simp only [hz,d,← inner_gradient_left,Complex.inner]
  simp [mul_comm]

variable {T : H1 Ω →L[ℝ] Half Ω} {b : Half Ω}

theorem Polygon.dirichlet_classical {q} (p : Polygon q Ω) (hq : 3 ≤ q) (ht : IsHalfTrace T) :
    Dirichlet T b u ↔ T u = b ∧ ClassicallyHarmonic u := by
  rw [p.dirichlet_iff hq ht, WeaklyHarmonic.iff_classical p.domain.1 p.domain.2
    ((p.mem_H1_iff hq).mp u.property)]

theorem Smooth.dirichlet_classical (p : Smooth Ω) (ht : IsHalfTrace T) :
    Dirichlet T b u ↔ T u = b ∧ ClassicallyHarmonic u := by
  rw [p.dirichlet_iff ht, WeaklyHarmonic.iff_classical p.1 p.2.1 (p.mem_H1_iff.mp u.property)]

end Steklov.Plane
