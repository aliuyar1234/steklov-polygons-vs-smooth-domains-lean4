module

public import Steklov.Sobolev
public import Steklov.Shifts
public import Steklov.Averages
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-! The area completion is exactly the graph of the distributional
gradient. The approximation near a vertex uses a translation before
restricting a convolution to the domain. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Set Filter ContinuousLinearMap Pole
open scoped RealInnerProductSpace ContDiff Convolution Topology ENNReal

variable {Ω : Set ℂ} {u : Bulk Ω} {x y : Field Ω}

/-- For `S = Ω` these are the interior tests. For `S = univ` they say that
the two zero extensions are a function and its gradient on the plane. -/
def GradientTests (S : Set ℂ) (u : Bulk Ω) (x : Field Ω) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S → ∀ v : ℂ,
    (∫ z in Ω, fderiv ℝ ψ z v * u z + ψ z * ⟪v,x z⟫) = 0

def HasWeakGradient (u : Bulk Ω) (x : Field Ω) := GradientTests Ω u x

theorem HasWeakGradient.unique (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hx : HasWeakGradient u x) (hy : HasWeakGradient u y) : x = y := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h (v : ℂ) : ∀ᵐ z ∂area Ω, ⟪v,x z⟫ - ⟪v,y z⟫ = 0 := by
    let g z := ⟪v,x z⟫ - ⟪v,y z⟫
    have hg : Integrable g (area Ω) := ((Lp.memLp x).const_inner v |>.sub
      ((Lp.memLp y).const_inner v)).integrable (by norm_num)
    refine (ae_restrict_mem (μ := volume) ho.measurableSet).mp
      (ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.integrableOn.locallyIntegrableOn ?_)
    intro ψ hψ hc hs
    have ha : ∀ᵐ z ∂area Ω, z ∈ closure Ω := ae_restrict_of_forall_mem ho.measurableSet
      fun _ hz => subset_closure hz
    have h₁ := memLp_compact hb.isCompact_closure hψ.continuous.continuousOn ha
    have h₂ := memLp_compact hb.isCompact_closure (f := fun z => fderiv ℝ ψ z v)
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn ha
    have hi (w : Field Ω) : Integrable (fun z => fderiv ℝ ψ z v * u z + ψ z * ⟪v,w z⟫)
        (volume.restrict Ω) := (h₂.integrable_mul (Lp.memLp u)).add
          (h₁.integrable_mul ((Lp.memLp w).const_inner v))
    have he := congrArg₂ (· - ·) (hx ψ hψ hc hs v) (hy ψ hψ hc hs v)
    rw [sub_zero,← integral_sub (hi x) (hi y)] at he
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans he
    dsimp only [g,smul_eq_mul]; ring
  apply Lp.ext
  filter_upwards [h 1,h Complex.I] with z hr hi
  simp [Complex.inner,sub_eq_zero] at hr hi
  exact Complex.ext hr hi

variable {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Collar.Frame}

theorem Tube.integration_by_parts (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h₀ : H1Bounds Ω) {T : H1 Ω →L[ℝ] Data Ω} (ht : IsTrace T) (p : H1 Ω)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : ℂ) :
    (∫ z in Ω, fderiv ℝ ψ z v * p.val.1 z + ψ z * ⟪v,p.val.2 z⟫) =
    ∫ s in period, ⟪Complex.I*v,deriv l.γ s⟫ * ψ (l.γ s) * T p (l.γ s) := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ha : ∀ᵐ z ∂area Ω, z ∈ closure Ω := ae_restrict_of_forall_mem ho.measurableSet
    fun _ hz => subset_closure hz
  have h₁ := memLp_compact hb.isCompact_closure (f := fun z => fderiv ℝ ψ z v)
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn ha
  have h₂ := memLp_compact hb.isCompact_closure (f := fun z => ψ z • v)
    (hψ.continuous.smul continuous_const).continuousOn ha
  let L := (innerSL ℝ (h₁.toLp _)).coprod (innerSL ℝ (h₂.toLp _))
  have he (z : Bulk Ω × Field Ω) : L z = ∫ w in Ω,
      fderiv ℝ ψ w v * z.1 w + ψ w * ⟪v,z.2 w⟫ := by
    rw [show L z = ⟪h₁.toLp _,z.1⟫ + ⟪h₂.toLp _,z.2⟫ from rfl,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [h₁.coeFn_toLp,h₂.coeFn_toLp] with w hu hx
    rw [hu,hx,real_inner_smul_left,Real.inner_apply]
  let a (s) := ⟪Complex.I*v,deriv l.γ s⟫ * ψ (l.γ s)
  have hc : Continuous (fun z : ℂ => ⟪Complex.I*v,z⟫) := continuous_const.inner continuous_id
  have hm : Measurable a := (hc.measurable.comp (measurable_deriv _)).mul
    (hψ.continuous.measurable.comp l.lip.continuous.measurable)
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hi : MemLp a 2 (volume.restrict period) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (‖Complex.I*v‖*l.d^2*M) ?_
    filter_upwards [l.speed,ae_restrict_mem measurableSet_Icc] with s hh hs
    unfold a; rw [norm_mul]
    exact mul_le_mul ((norm_inner_le_norm _ _).trans_eq (by rw [hh.2]))
      (hM _ (frontier_subset_closure (l.on_edge hs))) (norm_nonneg _) (by positivity)
  obtain ⟨b,hb'⟩ := l.lift hm hi
  have he' (z : H1 Ω) : (l.d^2)⁻¹ * ⟪b,T z⟫ = ∫ s in period, a s * T z (l.γ s) := by
    rw [l.integral,inv_mul_cancel_left₀ (pow_ne_zero _ l.pos.ne')]
    exact integral_congr_ae (hb'.mono fun _ h => by simp only [h])
  rw [← he p.val,← he' p]
  obtain ⟨z,hl,hz⟩ := h₀.approximation p
  have hr : Continuous (fun p => (l.d^2)⁻¹ * ⟪b,T p⟫) := by fun_prop
  refine tendsto_nhds_unique ((((L.continuous.comp continuous_subtypeVal).tendsto p).comp hl).congr
    fun n => ?_) ((hr.tendsto p).comp hl)
  obtain ⟨f,hf,hu,hx⟩ := hz n
  have hg (w) (hw : w ∈ closure Ω) : ContDiffAt ℝ 1 (fun z => ψ z * f z) w :=
    (hψ.contDiffAt.mul (hf w hw)).of_le (by simp)
  change L (z n).val = (l.d^2)⁻¹ * ⟪b,T (z n)⟫
  rw [he,he']
  refine Eq.trans (integral_congr_ae ?_) ((c.gauss ho hb hg v).trans ?_)
  · filter_upwards [ha,hu,hx] with w hw hu hx
    rw [hu,hx,real_inner_comm,inner_gradient_left,fderiv_fun_mul
      (hψ.differentiable (by simp) _) ((hf w hw).differentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]; ring
  · exact integral_congr_ae ((l.pull (P := fun w => T (z n) w = f w) (ht f hf _ hu hx)).mono
      fun _ h => by simp only [a,h,mul_assoc])

lemma Tube.weak (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h₀ : H1Bounds Ω) (hz : (u,x) ∈ H1 Ω) : HasWeakGradient u x := by
  obtain ⟨T,ht,_⟩ := h₀.trace
  intro ψ hψ _ hs v
  refine (c.integration_by_parts ho hb h₀ ht ⟨_,hz⟩ hψ v).trans
    (setIntegral_eq_zero_of_forall_eq_zero fun s hs' => ?_)
  have he := l.on_edge hs'
  rw [ho.frontier_eq] at he
  simp [image_eq_zero_of_notMem_tsupport (mt (@hs _) he.2)]

namespace Localize

variable {S V : Set ℂ}

private abbrev field (u : Bulk Ω) (x : Field Ω) (φ : ℂ → ℝ) (z : ℂ) :=
  φ z • x z + u z • gradient φ z

private abbrev prod : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ

private lemma commute (ho : IsOpen Ω) (h : GradientTests S u x) {φ : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ φ) (hu : Integrable (Ω.indicator (φ * ⇑u)))
    (hx : Integrable (Ω.indicator (field u x φ))) {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z d : ℂ)
    (hs : ∀ y ∈ tsupport φ, z+d-y ∈ tsupport g → y ∈ S) :
    gradient (fun w => (g ⋆[prod] Ω.indicator (φ * ⇑u)) (w+d)) z =
      (g ⋆[lsmul ℝ ℝ] Ω.indicator (field u x φ)) (z+d) := by
  let a := z+d
  let b y := g (a-y)
  have hb : HasCompactSupport b := hc.comp_homeomorph (Homeomorph.subLeft a)
  have h₁ : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have h₂ : tsupport (b * φ) ⊆ S := by
    intro y hy
    have ht : a-y ∈ tsupport g := tsupport_comp_subset_preimage g
      (f := fun w => a-w) (by fun_prop) (tsupport_mul_subset_left (f := b) (g := φ) hy)
    exact hs y (tsupport_mul_subset_right (f := b) (g := φ) hy) ht
  let V y := prod.precompL ℂ (fderiv ℝ g (a-y)) (Ω.indicator (φ * ⇑u) y)
  have hi : Integrable V := ((hc.fderiv ℝ).convolutionExists_left _
    (hg.continuous_fderiv (by simp)) hu.locallyIntegrable a).integrable_swap
  have hj : Integrable fun y => g (a-y) • Ω.indicator (field u x φ) y :=
    (hc.convolutionExists_left (lsmul ℝ ℝ) hg.continuous hx.locallyIntegrable a).integrable_swap
  have hd := (hc.hasFDerivAt_convolution_left prod (hg.of_le (by simp)) hu.locallyIntegrable a).comp
    z ((hasFDerivAt_id z).add_const d)
  apply ext_inner_left ℝ
  intro v
  change ⟪v,gradient ((g ⋆[prod] Ω.indicator (φ * ⇑u)) ∘ fun w => _root_.id w + d) z⟫ =
    ⟪v,(g ⋆[lsmul ℝ ℝ] Ω.indicator (field u x φ)) a⟫
  rw [real_inner_comm,inner_gradient_left,hd.fderiv,comp_apply,convolution_eq_swap,
    integral_apply hi,convolution_eq_swap]
  simp only [id_apply,lsmul_apply,← integral_inner hj]
  have h₃ : Integrable fun y => ⟪v,g (a-y) • Ω.indicator (field u x φ) y⟫ := hj.const_inner v
  have h₄ : Integrable fun y => V y v := (apply ℝ ℝ v).integrable_comp hi
  rw [eq_comm,← sub_eq_zero,← integral_sub h₃ h₄]
  have he := h (b * φ) (h₁.mul hf) hb.mul_right h₂ v
  rw [← integral_indicator ho.measurableSet] at he
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans he
  by_cases hy : y ∈ Ω
  · have hd' : fderiv ℝ b y = _ := ((hg.differentiable (by simp) (a-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub a)).fderiv
    simp only [indicator_of_mem hy,V,field,real_inner_smul_right,inner_add_right,
      fderiv_mul (h₁.differentiable (by simp) y) (hf.differentiable (by simp) y),
      hd',inner_gradient_right,starRingEnd_apply,star_trivial,add_apply,smul_apply,
      precompL_apply,lsmul_apply,comp_apply,neg_apply,id_apply,map_neg,smul_eq_mul,Pi.mul_apply]
    dsimp only [b,a]; ring
  · simp [V,hy]

lemma gradient_convolution (ho : IsOpen Ω) (h : HasWeakGradient u x)
    (hu : Integrable (Ω.indicator ⇑u)) (hx : Integrable (Ω.indicator ⇑x))
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {z : ℂ}
    (hs : ∀ y, z-y ∈ tsupport g → y ∈ Ω) :
    gradient (g ⋆[lsmul ℝ ℝ] Ω.indicator ⇑u) z = (g ⋆[lsmul ℝ ℝ] Ω.indicator ⇑x) z := by
  have hf : field u x 1 = x := by
    funext w; simp [field,show gradient (1 : ℂ → ℝ) = 0 from gradient_const' 1]
  simpa only [hf,one_mul,add_zero] using commute ho h (φ := 1) contDiff_const
    (by rwa [one_mul]) (by rwa [hf]) hg hc z 0 (fun y _ hy => hs y (by simpa using hy))

def supported (Ω V : Set ℂ) := (Submodule.span ℝ
  {p : Bulk Ω × Field Ω | ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ V ∧
    ⇑p.1 =ᵐ[area Ω] f ∧ ⇑p.2 =ᵐ[area Ω] gradient f}).topologicalClosure

private def Admissible (V : Set ℂ) (u : Bulk Ω) (x : Field Ω) (φ : ℂ → ℝ) : Prop :=
  ∃ z ∈ supported Ω V, ⇑z.1 =ᵐ[area Ω] φ * ⇑u ∧ ⇑z.2 =ᵐ[area Ω] field u x φ

private lemma bounded {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : ℂ → E} (hf : Continuous f) :
    MemLp f ∞ (area Ω) := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem ho.measurableSet fun z hz => hC z (subset_closure hz))

open scoped Pointwise in
private lemma support (hb : Bornology.IsBounded Ω) (φ : ℂ → ℝ) (d : ℂ) (η : ContDiffBump (0:ℂ))
    (hs : ∀ y ∈ closure Ω ∩ tsupport φ, ∀ z, ‖z+d-y‖ ≤ η.rOut → z ∈ V) :
    tsupport (fun z => (η.normed volume ⋆[prod] Ω.indicator (φ * ⇑u)) (z+d)) ⊆ V := by
  let f := η.normed volume ⋆[prod] Ω.indicator (φ * ⇑u)
  have he : Function.support (Ω.indicator (φ * ⇑u)) ⊆ closure Ω ∩ tsupport φ := by
    intro y hy
    have hm := support_indicator_subset hy
    rw [Function.mem_support,indicator_of_mem hm] at hy
    exact ⟨subset_closure hm,subset_closure (Function.support_mul_subset_left φ ⇑u hy)⟩
  have ht : tsupport f ⊆ (closure Ω ∩ tsupport φ) + tsupport (η.normed volume) :=
    closure_minimal ((support_convolution_subset_swap prod).trans (add_subset_add he subset_closure))
      (((hb.isCompact_closure.inter_right (isClosed_tsupport φ)).add
        η.hasCompactSupport_normed.isCompact).isClosed)
  intro z hz
  obtain ⟨y,hy,w,hw,he⟩ := ht (tsupport_comp_subset_preimage f (f := fun z => z+d)
    (by fun_prop) hz)
  rw [η.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hw
  change y+w = z+d at he
  exact hs _ hy z (by rw [← he,add_sub_cancel_left]; exact hw)

private lemma approximate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : GradientTests S u x) {φ : ℂ → ℝ} (hf : ContDiff ℝ ∞ φ)
    {d : ℕ → ℂ} {η : ℕ → ContDiffBump (0:ℂ)} (hd : Tendsto d atTop (𝓝 0))
    (hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0)) (hl : ∀ n, (η n).rOut ≤ 2*(η n).rIn)
    (hs : ∀ n z, z ∈ Ω → ∀ y ∈ tsupport φ, ‖z+d n-y‖ ≤ (η n).rOut → y ∈ S)
    (hv : ∀ n y, y ∈ closure Ω ∩ tsupport φ → ∀ z, ‖z+d n-y‖ ≤ (η n).rOut → z ∈ V) :
    Admissible V u x φ := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hg : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
    (hf.continuous_fderiv (by simp))
  have hφ := bounded ho hb hf.continuous
  have hu : MemLp (φ * ⇑u) 2 (area Ω) := hφ.smul (Lp.memLp u)
  have hx : MemLp (field u x φ) 2 (area Ω) := (hφ.smul (Lp.memLp x)).add
    ((Lp.memLp u).smul (bounded ho hb hg))
  have hi : Integrable (Ω.indicator (φ * ⇑u)) := IntegrableOn.integrable_indicator
    (hu.integrable (by norm_num)) ho.measurableSet
  have hj : Integrable (Ω.indicator (field u x φ)) := IntegrableOn.integrable_indicator
    (hx.integrable (by norm_num)) ho.measurableSet
  obtain ⟨p,hp,hp'⟩ := Mollify.shifted ho hb hu hη hl hd
  obtain ⟨q,hq,hq'⟩ := Mollify.shifted ho hb hx hη hl hd
  refine ⟨_,(Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hp'.prodMk_nhds hq')
    (Eventually.of_forall fun n => ?_),hu.coeFn_toLp,hx.coeFn_toLp⟩
  let f := (η n).normed volume ⋆[prod] Ω.indicator (φ * ⇑u)
  have hc : ContDiff ℝ ∞ f := (η n).hasCompactSupport_normed.contDiff_convolution_left prod
    (η n).contDiff_normed hi.locallyIntegrable
  have ht : ContDiff ℝ ∞ (fun z => f (z+d n)) := hc.comp (contDiff_id.add contDiff_const)
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨_,ht,support hb φ (d n) (η n) (hv n),hp n,(hq n).trans ?_⟩)
  refine ae_restrict_of_forall_mem ho.measurableSet fun z hz => Eq.symm
    (commute ho h hf hi hj (η n).contDiff_normed (η n).hasCompactSupport_normed z (d n) ?_)
  simpa only [(η n).tsupport_normed_eq, Metric.mem_closedBall,dist_zero_right] using hs n z hz

private lemma combine {φ ψ : ℂ → ℝ} (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ)
    (hφ : Admissible V u x φ) (hψ : Admissible V u x ψ) : Admissible V u x (φ+ψ) := by
  obtain ⟨p,hp,h₁,h₂⟩ := hφ
  obtain ⟨q,hq,h₃,h₄⟩ := hψ
  refine ⟨p+q,(supported Ω V).add_mem hp hq,?_,?_⟩
  · rw [add_mul]; exact (Lp.coeFn_add _ _).trans (h₁.add h₃)
  refine (Lp.coeFn_add _ _).trans ((h₂.add h₄).trans (Eventually.of_forall fun z => ?_))
  have he : gradient (φ+ψ) z = gradient φ z + gradient ψ z := by
    rw [gradient,gradient,gradient,fderiv_add (hf.differentiable (by simp) z)
      (hg.differentiable (by simp) z),map_add]
  simp only [Pi.add_apply,field,he,smul_add,add_smul]
  abel

private def Covered (V : Set ℂ) (u : Bulk Ω) (x : Field Ω) (S : Set ℂ) : Prop :=
  ∃ b : ℂ → ℝ, ContDiff ℝ ∞ b ∧ (∀ z ∈ S, b =ᶠ[𝓝 z] 1) ∧
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → Admissible V u x (b * ψ)

private lemma cover (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hi : ∀ z ∈ frontier Ω, Inward Ω z)
    (ha : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → Room Ω (tsupport φ) → Admissible V u x φ) :
    Covered V u x (closure Ω) := by
  refine hb.isCompact_closure.induction_on (p := Covered V u x) ?_ ?_ ?_ ?_
  · refine ⟨0,contDiff_const,by simp,fun ψ _ => ?_⟩
    rw [zero_mul]
    have he : field u x 0 = 0 := funext fun z => by
      simp [field,show gradient (0 : ℂ → ℝ) = 0 from gradient_const' 0]
    rw [Admissible,he,zero_mul]
    exact ⟨0,(supported Ω V).zero_mem,Lp.coeFn_zero _ _ _,Lp.coeFn_zero _ _ _⟩
  · rintro s t hs ⟨b,hb,he,hf⟩
    exact ⟨b,hb,fun z hz => he _ (hs hz),hf⟩
  · rintro s t ⟨b,hb,he,hf⟩ ⟨c,hc,hd,hg⟩
    have h₁ : ContDiff ℝ ∞ (1-b) := contDiff_const.sub hb
    refine ⟨b+c*(1-b),hb.add (hc.mul h₁),?_,fun ψ hψ => ?_⟩
    · rintro z (hz|hz)
      · filter_upwards [he z hz] with w hw
        simp [hw]
      · filter_upwards [hd z hz] with w hw
        simp [hw]
    · rw [add_mul,mul_assoc]
      exact combine (hb.mul hψ) (hc.mul (h₁.mul hψ)) (hf ψ hψ) (hg _ (h₁.mul hψ))
  · intro z hz
    have hw : Inward Ω z := by
      by_cases h : z ∈ Ω
      · refine ⟨0,?_⟩
        filter_upwards [(continuous_snd.tendsto ((0:ℝ),z)).eventually (ho.mem_nhds h)]
          with w hw _ _
        exact hw
      exact hi z (ho.frontier_eq.symm ▸ (show z ∈ closure Ω \ Ω from ⟨hz,h⟩))
    obtain ⟨b,d,η,hd,hη,hl,hs⟩ := hw.bump ho hb
    refine ⟨Metric.ball z b.rIn,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ b.rIn_pos),
      b,b.contDiff,fun _ hz => b.eventuallyEq_one_of_mem_ball hz,fun ψ hψ => ?_⟩
    refine ha _ (b.contDiff.mul hψ) ⟨d,η,hd,hη,hl,?_⟩
    have hm : tsupport (⇑b * ψ) ⊆ tsupport b := tsupport_mul_subset_left (f := ⇑b) (g := ψ)
    exact fun n w hw y hy => hs n w hw y (hy.imp (fun h => hm h) (fun h => hm h))

private lemma local_to_global (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hi : ∀ z ∈ frontier Ω, Inward Ω z)
    (h : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → Room Ω (tsupport φ) → Admissible V u x φ) :
    (u,x) ∈ supported Ω V := by
  obtain ⟨b,_,he,hb⟩ := cover ho hb hi h
  have ha := hb 1 contDiff_const
  rw [mul_one] at ha
  obtain ⟨p,hp,hu,hx⟩ := ha
  have ha : ∀ᵐ z ∂area Ω, z ∈ closure Ω := ae_restrict_of_forall_mem ho.measurableSet
    fun _ hz => subset_closure hz
  suffices p = (u,x) by rwa [← this]
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [hu,ha] with z hz hz'
    simp [hz,(he z hz').eq_of_nhds]
  · filter_upwards [hx,ha] with z hz hz'
    simp [hz,field,(he z hz').eq_of_nhds,(he z hz').gradient_eq,
      show gradient (1 : ℂ → ℝ) = 0 from gradient_const' 1]

private lemma dense (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hi : ∀ z ∈ frontier Ω, Inward Ω z) (h : HasWeakGradient u x) : (u,x) ∈ H1 Ω := by
  have he : supported Ω univ ≤ H1 Ω := by
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro p ⟨f,hf,_,hu,hx⟩
    exact ⟨f,fun _ _ => hf.contDiffAt,hu,hx⟩
  refine he (local_to_global ho hb hi ?_)
  rintro φ hf ⟨d,η,hd,hη,hl,hs⟩
  exact approximate ho hb h hf hd hη hl (fun n z hz y hy => hs n z (subset_closure hz) y (.inl hy))
    (fun _ _ _ _ _ => mem_univ _)

theorem compact (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hi : ∀ z ∈ frontier Ω, Inward Ω z) (h : GradientTests univ u x) :
    (u,x) ∈ supported Ω Ω := by
  refine local_to_global ho hb hi ?_
  rintro φ hf ⟨d,η,hd,hη,hl,hs⟩
  refine approximate ho hb h hf (d := fun n => -d n) (by simpa using hd.neg) hη hl
    (fun _ _ _ _ _ _ => mem_univ _) (fun n y hy z hz => hs n y hy.1 z (.inr hy.2) ?_)
  rw [show y+d n-z = -(z+ -d n-y) by abel,norm_neg]; exact hz

end Localize

/-- A trace-zero function lies in the H¹ closure of smooth functions
compactly supported in the domain. Translation now moves the support
inward rather than moving the test function inward. -/
theorem Tube.zero_trace (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hi : ∀ z ∈ frontier Ω, Inward Ω z) (h₀ : H1Bounds Ω)
    {T : H1 Ω →L[ℝ] Data Ω} (ht : IsTrace T) (p : H1 Ω) (hp : T p = 0) :
    p.val ∈ Localize.supported Ω Ω := by
  apply Localize.compact ho hb hi
  intro ψ hψ _ _ v
  rw [c.integration_by_parts ho hb h₀ ht p hψ v,hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [l.pull (P := fun z => (0 : Data Ω) z = 0) (Lp.coeFn_zero _ _ _)] with s hs
  rw [hs,mul_zero,Pi.zero_apply]

theorem Polygon.mem_H1_iff {q} (p : Polygon q Ω) (hq : 3 ≤ q) :
    (u,x) ∈ H1 Ω ↔ HasWeakGradient u x := by
  obtain ⟨_,_,_,_,_,_,_,⟨c⟩⟩ := polygon_charts _ hq Ω p
  exact ⟨c.weak p.domain.1 p.domain.2 (p.h1_bounds hq),
    Localize.dense p.domain.1 p.domain.2 (fun _ => p.inward)⟩

theorem Smooth.mem_H1_iff (p : Smooth Ω) : (u,x) ∈ H1 Ω ↔ HasWeakGradient u x := by
  obtain ⟨_,_,_,_,_,he⟩ := smooth_charts Ω p
  obtain ⟨_,⟨c⟩⟩ := he.exists
  exact ⟨c.weak p.1 p.2.1 p.h1_bounds,Localize.dense p.1 p.2.1 (fun _ => p.inward)⟩

end Steklov.Plane
