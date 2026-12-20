module

public import Steklov.Closed
import Steklov.Averages
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximation on the entire plane, after extension by zero. A field orthogonal
to all gradients has a rotation with curl zero even across the boundary. We need
no regularity theorem for weakly harmonic functions. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Set Filter ContinuousLinearMap Real
open scoped RealInnerProductSpace ContDiff Convolution Topology ENNReal

variable {Ω : Set ℂ}

lemma smooth_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure (edge Ω)]
    {f : ℂ → ℝ} (h : ContDiff ℝ ∞ f) : ∃ x : Field Ω, ∃ b : Data Ω,
    (x,b) ∈ pairs Ω ∧ (x : ℂ → ℂ) =ᵐ[area Ω] gradient f ∧ (b : ℂ → ℝ) =ᵐ[edge Ω] f := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : Continuous (gradient f) := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    (h.continuous_fderiv (by simp))
  have h₁ := memLp_compact hb.isCompact_closure hc.continuousOn
    (μ := area Ω) (ae_restrict_of_forall_mem ho.measurableSet fun _ hz => subset_closure hz)
  have h₂ := memLp_compact hb.isCompact_closure h.continuous.continuousOn
    (μ := edge Ω) (ae_restrict_of_forall_mem isClosed_frontier.measurableSet
      fun _ hz => frontier_subset_closure hz)
  exact ⟨_,_,in_pairs ⟨f,fun _ _ => h.contDiffAt,h₁.coeFn_toLp,h₂.coeFn_toLp⟩,
    h₁.coeFn_toLp,h₂.coeFn_toLp⟩

namespace Mollify

private abbrev L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ

private lemma potential {F : ℂ → ℂ} (h : ContDiff ℝ ∞ F)
    (hs : ∀ a u v, ⟪v,fderiv ℝ F a u⟫ = ⟪u,fderiv ℝ F a v⟫) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ gradient f = F := by
  let D : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := innerSL ℝ
  have hh : ContDiff ℝ ∞ (D ∘ F) := D.contDiff.comp h
  have hd (a) : DifferentiableAt ℝ F a := h.differentiable (by simp) a
  obtain ⟨f,hf⟩ := (convex_univ : Convex ℝ (univ : Set ℂ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hh.differentiable (by simp)).differentiableOn (fun a _ u v => by
      rw [(D.hasFDerivAt.comp a (hd a).hasFDerivAt).fderiv]
      change ⟪fderiv ℝ F a u,v⟫ = ⟪fderiv ℝ F a v,u⟫
      rw [real_inner_comm, hs, real_inner_comm])
  have he : fderiv ℝ f = D ∘ F := funext fun a => (hf a (mem_univ _)).fderiv
  refine ⟨f,contDiff_infty_iff_fderiv.mpr ⟨fun a => (hf a (mem_univ _)).differentiableAt,he ▸ hh⟩,?_⟩
  exact funext fun a => HasGradientAt.gradient (hf a (mem_univ _))

private lemma curl (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure (edge Ω)]
    {y : Field Ω} (hy : y ∈ (grads Ω)ᗮ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℂ) :
    (∫ z in Ω, ⟪gradient f (a-z),y z⟫) = 0 := by
  have hc : ContDiff ℝ ∞ (fun z => -f (a-z)) := by fun_prop
  obtain ⟨x,b,hx,he,_⟩ := smooth_pair ho hb hc
  have hz := ((grads Ω).mem_orthogonal _).mp hy x ⟨(x,b),hx,rfl⟩
  rw [L2.inner_def] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [he] with z hz
  have hh : gradient (fun w => -f (a-w)) z = gradient f (a-z) := by
    have hd := (hf.differentiable (by simp) (a-z)).hasGradientAt.hasFDerivAt
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hd.comp z ((hasFDerivAt_id z).const_sub a)).neg.congr_fderiv ?_
    ext; simp
  rw [hz,hh]

private lemma symmetric (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure (edge Ω)]
    {y : Field Ω} (hy : y ∈ (grads Ω)ᗮ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hg : Integrable (Ω.indicator ⇑(turn Ω y))) (a u v : ℂ) :
    let F := f ⋆[L] Ω.indicator ⇑(turn Ω y)
    ⟪v,fderiv ℝ F a u⟫ = ⟪u,fderiv ℝ F a v⟫ := by
  let g := Ω.indicator ⇑(turn Ω y)
  let V z := (L.precompL ℂ) (fderiv ℝ f (a-z)) (g z)
  have hi : Integrable V := ((hc.fderiv ℝ).convolutionExists_left _
    (hf.continuous_fderiv (by simp)) hg.locallyIntegrable a).integrable_swap
  have hv (s : ℂ) : Integrable fun z => V z s := (apply ℝ ℂ s).integrable_comp hi
  have he (r s : ℂ) : Integrable fun z => ⟪r,V z s⟫ := Integrable.const_inner _ (hv s)
  have hd := hc.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hg.locallyIntegrable a
  dsimp only
  rw [hd.fderiv,convolution_eq_swap,integral_apply hi,integral_apply hi,
    ← integral_inner (hv u),← integral_inner (hv v),← sub_eq_zero,
    ← integral_sub (he v u) (he u v)]
  have h := congrArg ((v.re*u.im-u.re*v.im)*·) (curl ho hb hy hf a)
  rw [mul_zero,← integral_indicator ho.measurableSet,← integral_const_mul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  refine (ae_restrict_iff' ho.measurableSet |>.mp (Lp.coeFn_smul (-Complex.I) y)).mono fun z hz => ?_
  by_cases h : z ∈ Ω
  · have hgy : g z = -Complex.I * y z := by rw [show g z = turn Ω y z from indicator_of_mem h _]; exact hz h
    change ⟪v,V z u⟫ - ⟪u,V z v⟫ = _
    simp only [V,hgy,precompL_apply,lsmul_apply,real_inner_smul_right,indicator_of_mem h,
      ← inner_gradient_left,Complex.inner]
    simp; ring
  · simp [V,g,h]

/-- Every mollification of the rotated annihilator has a global potential.
Only the gradients need to converge. -/
theorem rotated_limit (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure (edge Ω)]
    {y : Field Ω} (hy : y ∈ (grads Ω)ᗮ) : turn Ω y ∈ (grads Ω).topologicalClosure := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let x := turn Ω y
  let g := Ω.indicator (x : ℂ → ℂ)
  have hi : Integrable g := IntegrableOn.integrable_indicator
    ((Lp.memLp x).integrable (by norm_num)) ho.measurableSet
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨1/(n+1:ℝ)/2,1/(n+1:ℝ),by positivity,half_lt_self (by positivity)⟩
  let F n := (φ n).normed volume ⋆[L] g
  obtain ⟨z,hz,ht⟩ := shifted ho hb (Lp.memLp x) (φ := φ) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ => by dsimp [φ]; linarith) (d := fun _ => 0) tendsto_const_nhds
  rw [Lp.toLp_coeFn] at ht
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hc : ContDiff ℝ ∞ (F n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    L (φ n).contDiff_normed hi.locallyIntegrable
  obtain ⟨f,hf,he⟩ := potential hc (symmetric ho hb hy (φ n).contDiff_normed
    (φ n).hasCompactSupport_normed hi)
  obtain ⟨w,b,hw,hg,_⟩ := smooth_pair ho hb hf
  have he' : (z n : ℂ → ℂ) =ᵐ[area Ω] F n := by simpa only [add_zero] using hz n
  exact ⟨(w,b),hw,Lp.ext (hg.trans (he ▸ he'.symm))⟩

end Mollify

/-- For the single boundary circle, the Stokes tests kill every nonconstant
Fourier coordinate of a potential for a rotated annihilator. -/
theorem Dial.exactness (a : Dial Ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {q : ℕ} (hs : Stokes Ω) (he : PairEstimate a.v q) : Exact Ω := by
  let : IsFiniteMeasure (edge Ω) := a.finite
  refine a.exact_of_zero hs he fun y hy => ?_
  have h := Mollify.rotated_limit ho hb hy
  obtain ⟨⟨x,b⟩,hx,hr⟩ := (a.closed hs he).closure_subset h
  change x = turn Ω y at hr
  subst x
  obtain ⟨c,hc,_⟩ := a.G.center hx
  have hz (i : Mode) : ⟪a.basis i,c⟫ = 0 := by
    obtain ⟨z,hz,hf⟩ := a.flux (i.1.rev,i.2)
    have ht := hf _ hc
    have hu := ((grads Ω).mem_orthogonal _).mp hy z ⟨(z,_),hz,rfl⟩
    simp only [(turn Ω).inner_map_map,real_inner_smul_left,hu,mul_zero,real_inner_smul_right,
      show a.G.d = a.d from rfl,inv_mul_cancel_left₀ a.pos.ne'] at ht
    rw [a.basis_eq]
    change ⟪a.axis i,(c : Data Ω)⟫ = _
    obtain ⟨j,k⟩ := i
    fin_cases j <;> simpa [velocity,Fin.rev,inner_neg_left] using ht.symm
  have h0 : c = 0 := by
    have heq := a.basis.hasSum_norm_inner_sq c
    simp only [hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at heq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (heq.unique hasSum_zero))
  simpa [h0] using! hc

end Steklov.Plane
