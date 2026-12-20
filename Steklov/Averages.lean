module

public import Steklov.Plane
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Linarith

/-! Smooth a zero extension on the plane, translate by a vector tending
to zero and restrict back to the domain. The translation and the radius
can go to zero at unrelated rates. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Mollify

open MeasureTheory Set Filter ContinuousLinearMap Real
open scoped RealInnerProductSpace Convolution Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pointwise (φ : ContDiffBump (0 : ℂ)) {g : ℂ → E}
    (hi : Integrable g) (hs : Integrable fun z => ‖g z‖^2) (x : ℂ) :
    ‖(φ.normed volume ⋆[lsmul ℝ ℝ] g) x‖^2 ≤
      (φ.normed volume ⋆[lsmul ℝ ℝ] fun z => ‖g z‖^2) x := by
  let f := φ.normed volume
  let u (z) := f z • g (x-z)
  let v (z) := f z * ‖g (x-z)‖^2
  let m := ‖∫ z, u z‖
  have hu : Integrable u := φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed hi.locallyIntegrable x
  have hv : Integrable v := φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed hs.locallyIntegrable x
  have ht : Integrable f := φ.integrable_normed
  have he : (∫ z, f z) = 1 := φ.integral_normed
  have h (z) : 2*m*‖u z‖ ≤ f z*m^2 + v z := by
    have hn : 0 ≤ f z := φ.nonneg_normed z
    simp only [u,v,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    nlinarith only [mul_nonneg hn (sq_nonneg (m-‖g (x-z)‖))]
  have hh := integral_mono (hu.norm.const_mul (2*m)) ((ht.mul_const (m^2)).add hv) h
  simp only [Pi.add_apply,integral_const_mul,integral_add (ht.mul_const (m^2)) hv,
    integral_mul_const,he] at hh
  change m^2 ≤ ∫ z, v z
  have hm : m ≤ ∫ z, ‖u z‖ := norm_integral_le_integral_norm u
  nlinarith only [hh, mul_le_mul_of_nonneg_left hm (show 0 ≤ m from norm_nonneg _)]

private lemma contract (φ : ContDiffBump (0 : ℂ)) {g : ℂ → E} (hi : Integrable g)
    (hg : MemLp g 2) : ∃ z : Lp E 2 (volume : Measure ℂ),
    ⇑z =ᵐ[volume] φ.normed volume ⋆[lsmul ℝ ℝ] g ∧ ‖z‖^2 ≤ ‖hg.toLp g‖^2 := by
  let F := φ.normed volume ⋆[lsmul ℝ ℝ] g
  let H := φ.normed volume ⋆[lsmul ℝ ℝ] fun z => ‖g z‖^2
  have hs := hg.norm.integrable_sq
  have hh : Integrable H := φ.integrable_normed.integrable_convolution _ hs
  have hf : Integrable F := φ.integrable_normed.integrable_convolution _ hi
  have hm : MemLp F 2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (hh.mono' (hf.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pointwise φ hi hs z))
  have hn (f : ℂ → E) (h : MemLp f 2) : ‖h.toLp f‖^2 = ∫ z, ‖f z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (h.coeFn_toLp.mono fun _ he => by simp only [real_inner_self_eq_norm_sq,he])
  refine ⟨_,hm.coeFn_toLp,?_⟩
  rw [hn,hn]
  refine (integral_mono hm.norm.integrable_sq hh (pointwise φ hi hs)).trans_eq ?_
  rw [integral_convolution _ φ.integrable_normed hs,φ.integral_normed,lsmul_apply,one_smul]

omit [InnerProductSpace ℝ E] in
private lemma fatou (x : ℕ → Lp E 2 (volume : Measure ℂ)) (y : Lp E 2 (volume : Measure ℂ))
    {r : ℝ} (hx : ∀ n, ‖x n‖^2 ≤ r)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => x n z) atTop (𝓝 (y z))) : ‖y‖^2 ≤ r := by
  have hu : eLpNorm (y : ℂ → E) 2 volume ≤ ENNReal.ofReal (√r) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (f := fun n => ⇑(x n)) (Eventually.of_forall fun n => ?_)
      (fun n => (Lp.memLp _).aestronglyMeasurable) (Lp.memLp y).aestronglyMeasurable ht
    have h := ENNReal.ofReal_le_ofReal (le_sqrt_of_sq_le (hx n))
    rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (x n)).eLpNorm_ne_top] at h
  rw [Lp.norm_def,← Real.le_sqrt (by positivity) ((sq_nonneg _).trans (hx 0))]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hu

private lemma strong (x : ℕ → Lp E 2 (volume : Measure ℂ)) (y : Lp E 2 (volume : Measure ℂ))
    (hx : ∀ n, ‖x n‖^2 ≤ ‖y‖^2)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => x n z) atTop (𝓝 (y z))) : Tendsto x atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn
  obtain ⟨s,hs,h⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  have hb (n) : ‖x (s n) + y‖^2 ≤ 4*‖y‖^2-ε^2 := by
    have he := not_lt.mp (h n)
    rw [dist_eq_norm] at he
    have he' := pow_le_pow_left₀ hε.le he 2
    rw [norm_sub_sq_real] at he'
    rw [norm_add_sq_real]; linarith [hx (s n)]
  have hl : ∀ᵐ z ∂volume, Tendsto (fun n => (x (s n)+y) z) atTop (𝓝 ((y+y) z)) := by
    filter_upwards [ht,Lp.coeFn_add y y,ae_all_iff.mpr fun n => Lp.coeFn_add (x (s n)) y]
      with z h₁ h₂ h₃
    simp only [h₂,h₃,Pi.add_apply]
    exact (h₁.comp hs).add tendsto_const_nhds
  have ha := fatou _ _ hb hl
  rw [norm_add_sq_real,real_inner_self_eq_norm_sq] at ha
  linarith [sq_pos_of_pos hε]

theorem shifted [CompleteSpace E] {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : ℂ → E}
    (hf : MemLp f 2 (area Ω)) {φ : ℕ → ContDiffBump (0 : ℂ)}
    (ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (hl : ∀ n, (φ n).rOut ≤ 2*(φ n).rIn)
    {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 0)) :
    ∃ x : ℕ → Lp E 2 (area Ω), (∀ n, ⇑(x n) =ᵐ[area Ω] fun z =>
      ((φ n).normed volume ⋆[lsmul ℝ ℝ] Ω.indicator f) (z+d n)) ∧
      Tendsto x atTop (𝓝 (hf.toLp f)) := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let g := Ω.indicator f
  have hi : Integrable g := IntegrableOn.integrable_indicator
    (hf.integrable (by norm_num)) ho.measurableSet
  have hg : MemLp g 2 := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hf
  choose z he hn using fun n => contract (φ n) hi hg
  have hv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht
    (Eventually.of_forall hl) hi.locallyIntegrable
  have hu : Tendsto z atTop (𝓝 (hg.toLp g)) := by
    refine strong _ _ hn ?_
    filter_upwards [hv,hg.coeFn_toLp,ae_all_iff.mpr he] with w hw hh hz
    simpa only [hh,hz] using hw
  let p (u : ℂ) : C(ℂ,ℂ) := ⟨fun w => w+u,by fun_prop⟩
  have hp : Continuous p := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun z : ℂ × ℂ => z.2 + z.1 by fun_prop)
  have hm (u : ℂ) : MeasurePreserving (p u) volume volume := measurePreserving_add_right _ u
  have hs := hu.compMeasurePreservingLp ((hp.tendsto _).comp hd) (fun n => hm (d n))
    (hm 0) (by simp)
  have hμ : area Ω ≤ (1:ℝ≥0∞) • volume := by rw [one_smul]; exact Measure.restrict_le_self
  let r : Lp E 2 (volume : Measure ℂ) →L[ℝ] Lp E 2 (area Ω) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  have hr (u) (v : Lp E 2 (volume : Measure ℂ)) (b : ℂ → E) (hv : ⇑v =ᵐ[volume] b) :
      ⇑(r (Lp.compMeasurePreserving _ (hm u) v)) =ᵐ[area Ω] fun w => b (w+u) :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ _).trans
      (ae_restrict_of_ae ((Lp.coeFn_compMeasurePreserving v (hm u)).trans
        ((hm u).quasiMeasurePreserving.ae_eq_comp hv)))
  refine ⟨_,fun n => hr (d n) (z n) _ (he n),?_⟩
  have heq : r (Lp.compMeasurePreserving _ (hm 0) (hg.toLp g)) = hf.toLp f := by
    refine Lp.ext ((hr _ _ _ hg.coeFn_toLp).trans (EventuallyEq.trans ?_ hf.coeFn_toLp.symm))
    exact ae_restrict_of_forall_mem ho.measurableSet fun w hw => by simp [g,hw]
  rw [← heq]
  exact (r.continuous.tendsto _).comp hs

end Steklov.Plane.Mollify
