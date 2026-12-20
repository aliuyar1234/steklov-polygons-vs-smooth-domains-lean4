module

public import Steklov.Neumann
import Mathlib.Tactic.Ring

/-! Check the sign and the interpretation of the weak exterior derivative.
For *every* harmonic lift, the mean outward flux on interior curves converges
against every H¹ test to the functional constructed by Green's identity. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Filter ContinuousLinearMap Collar
open scoped RealInnerProductSpace Topology ContDiff Laplacian

variable {Ω : Set ℂ} {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Frame}
  {T : H1 Ω →L[ℝ] Half Ω} {H : Half Ω →L[ℝ] H1 Ω} {D : Half Ω →L[ℝ] MinusHalf Ω}
  {ε : ℝ}

private lemma Tube.cut_test (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hε : 0 < ε) {ψ : ℂ → ℝ} (hψ : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ ψ z) :
    ∃ y : Field Ω, (y,0) ∈ pairs Ω ∧ ⇑y =ᵐ[area Ω] gradient (c.cut ε * ψ) := by
  let : IsFiniteMeasure (edge Ω) := l.finite
  obtain ⟨_,hf⟩ := lip_closure hb (fun z hz => (hψ z hz).of_le (by simp))
  have hc : LipschitzWith c.K (c.cut ε) := c.radius.min_const _
  have hp := hc.lipschitzOnWith.prodMk hf
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  obtain ⟨_,hm⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hb.isCompact_closure.image_of_continuousOn hp.continuousOn) hm.locallyLipschitz.locallyLipschitzOn
  obtain ⟨g,hg,he⟩ := (hm.comp hp (mapsTo_image _ _)).extend_real
  change EqOn (c.cut ε * ψ) g (closure Ω) at he
  obtain ⟨y,b,hy,hx,hb⟩ := lip_pair ho hb hg
  have hz : b = 0 := by
    refine Lp.ext (hb.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
    refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun z hz => ?_
    rw [ho.frontier_eq] at hz
    rw [← he hz.1,Pi.mul_apply,c.cut_out hε hz.2,zero_mul,Pi.zero_apply]
  refine ⟨y,hz ▸ hy,hx.trans ?_⟩
  refine ae_restrict_of_forall_mem ho.measurableSet fun z hz => ?_
  exact EventuallyEq.gradient_eq ((ho.eventually_mem hz).mono fun _ hw => (he (subset_closure hw)).symm)

private lemma RealizesDtN.zero (r : RealizesDtN T H D) (b : H1Bounds Ω) (f : Half Ω)
    {y : Field Ω} (hy : (y,0) ∈ pairs Ω) : ⟪(H f).val.2,y⟫ = 0 := by
  obtain ⟨S,_,hu,E,hE⟩ := b.identify
  obtain ⟨v,hv⟩ := E.surjective ⟨_,hy⟩
  have he : (v.val.2,S v) = (y,0) := (hE v).symm.trans (congrArg Subtype.val hv)
  rw [← hu _ r.trace] at he
  rw [← (Prod.mk.inj he).1]
  exact (r.dirichlet f).2 v (Half.injective ((Prod.mk.inj he).2.trans (map_zero _).symm))

private lemma Tube.cut_identity (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (b : H1Bounds Ω) (r : RealizesDtN T H D) {f : Half Ω} {X : ℂ → ℂ}
    (hx : ⇑(H f).val.2 =ᵐ[area Ω] X) (hε : ε ∈ Ioo 0 h) (v : H1 Ω) {w : ℂ → ℝ}
    (hw : ⇑v.val.1 =ᵐ[area Ω] w) :
    (∫ z in Ω, ⟪(H f).val.2 z,v.val.2 z⟫ * c.cut ε z) =
      ∫ t in Ioo 0 ε, ∫ s in circle, c.flux w (X (c.φ ⟨s,t⟩)) s t := by
  have hc : LipschitzWith c.K (c.cut ε) := c.radius.min_const _
  have hm := (Lp.memLp (H f).val.2).ae_eq hx
  have ha : MemLp (fun z => fderiv ℝ (c.cut ε) z (-X z)) 2 (area Ω) := by
    simp only [← inner_gradient_left]
    refine hm.of_le_mul (c := c.K) ((measurable_gradient _).aestronglyMeasurable.inner
      hm.aestronglyMeasurable.neg) (.of_forall fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (by rw [norm_neg]; gcongr; exact norm_gradient hc z)
  have hd : MemLp (fun z => c.cut ε z • X z) 2 (area Ω) := by
    refine hm.of_le_mul (c := ε) (hc.continuous.aestronglyMeasurable.smul hm.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ c.cut ε z from le_min (c.depth z).1 hε.1.le)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  let L := (innerSL ℝ (hd.toLp _)).comp (snd ℝ (Bulk Ω) (Field Ω)) -
    (innerSL ℝ (ha.toLp _)).comp (fst ℝ (Bulk Ω) (Field Ω))
  have he (p : Bulk Ω × Field Ω) : L p =
      (∫ z in Ω, ⟪(H f).val.2 z,p.2 z⟫ * c.cut ε z) -
      ∫ z in Ω, fderiv ℝ (c.cut ε) z (-X z) * p.1 z := by
    change ⟪hd.toLp _,p.2⟫ - ⟪ha.toLp _,p.1⟫ = _
    rw [L2.inner_def,L2.inner_def]
    exact congrArg₂ (· - ·) (integral_congr_ae (by
      filter_upwards [hx,hd.coeFn_toLp] with z hz he
      rw [he,real_inner_smul_left,hz,mul_comm]))
      (integral_congr_ae (ha.coeFn_toLp.mono fun _ h => by simp only [h,Real.inner_apply]))
  have hz : H1 Ω ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro p ⟨ψ,hψ,hv,hg⟩
    obtain ⟨y,hy,he⟩ := c.cut_test ho hb hε.1 hψ
    have h0 := r.zero b f hy
    change ⟪hd.toLp _,p.2⟫ - ⟪ha.toLp _,p.1⟫ = 0
    rw [L2.inner_def] at h0
    rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [hd.coeFn_toLp,ha.coeFn_toLp,hx,he,hv,hg,ae_restrict_mem ho.measurableSet,
      ae_restrict_of_ae (hc.ae_differentiableAt (μ := volume))] with z hd ha hx he hv hg hz hcz
    rw [hd,ha,he,hx,hv,hg,real_inner_smul_left,Real.inner_apply,inner_gradient_right,
      inner_gradient_right,fderiv_mul hcz ((hψ _ (subset_closure hz)).differentiableAt (by simp))]
    simp only [starRingEnd_apply,star_trivial,map_neg,add_apply,smul_apply,smul_eq_mul]; ring
  have hv : L v.val = 0 := hz v.property
  rw [he,sub_eq_zero] at hv
  refine hv.trans ((integral_congr_ae ?_).trans (c.layer ho hε X
    (ha.integrable_mul ((Lp.memLp v.val.1).ae_eq hw))))
  exact hw.mono fun _ h => by simp only [h]

/-- Parameter derivative rotated clockwise = exterior unit normal times
arclength density. The depth average avoids taking a trace of an L² gradient
at a prescribed level. All interior representatives of the test give the
same limit, and that limit depends only on its boundary trace. -/
def NormalLimit (c : Tube l h F) (T : H1 Ω →L[ℝ] Half Ω) (a : ℂ → ℝ) (g : MinusHalf Ω) :=
  ∀ (v : H1 Ω) (w : ℂ → ℝ), ⇑v.val.1 =ᵐ[area Ω] w →
    Tendsto (fun ε => (∫ t in Ioo 0 ε, ∫ s in circle,
      fderiv ℝ a (c.φ ⟨s,t⟩) (-Complex.I * fderiv ℝ c.φ ⟨s,t⟩ 1) * w (c.φ ⟨s,t⟩)) / ε)
      (𝓝[>] 0) (𝓝 (g (T v)))

theorem RealizesDtN.normal_limit (r : RealizesDtN T H D) (c : Tube l h F) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (b : H1Bounds Ω) (f : Half Ω) {a : ℂ → ℝ}
    (he : ⇑(H f).val.1 =ᵐ[area Ω] a) (ha : ∀ z ∈ Ω, ContDiffAt ℝ 2 a z ∧ Δ a z = 0) :
    NormalLimit c T a (D f) := by
  have hx := HasWeakGradient.classical ho hb (c.weak ho hb b (H f).property) he
    fun z hz => (ha z hz).1.of_le (by norm_num)
  intro v w hw
  rw [r.green,L2.inner_def]
  refine (c.inside_limit ho (L2.integrable_inner (𝕜 := ℝ) (H f).val.2 v.val.2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT c.pos] with ε hε
  rw [c.cut_identity ho hb b r hx hε v hw]
  have hi (x y : ℂ) : ⟪Complex.I*x,y⟫ = ⟪x,-Complex.I*y⟫ := by simp [Complex.inner]; ring
  simp only [Tube.flux,hi,inner_gradient_left]

/-- An alternative specification using only interior classical derivatives
and boundary limits. No Green identity or uniqueness is assumed here. -/
def IsFluxDtN (D : Half Ω →L[ℝ] MinusHalf Ω) :=
  ∃ (l : Loop Ω) (h : ℝ) (F : ℝ → ℝ → Frame) (c : Tube l h F) (T : H1 Ω →L[ℝ] Half Ω),
    IsHalfTrace T ∧ ∀ f, ∃ u : H1 Ω, T u = f ∧ ∃ a : ℂ → ℝ, ⇑u.val.1 =ᵐ[area Ω] a ∧
      (∀ z ∈ Ω, ContDiffAt ℝ 2 a z ∧ Δ a z = 0) ∧ NormalLimit c T a (D f)

private lemma Tube.dtn_iff_flux (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (b : H1Bounds Ω) (hd : ∃! A : Half Ω →L[ℝ] MinusHalf Ω, IsDtN A) :
    IsDtN D ↔ IsFluxDtN D := by
  constructor
  · rintro ⟨T,H,r⟩
    refine ⟨l,h,F,c,T,r.trace,fun f => ?_⟩
    obtain ⟨a,he,ha⟩ := ((r.lift f _).mp rfl).2
    exact ⟨H f,r.restrict f,a,he,ha,r.normal_limit c ho hb b f he ha⟩
  rintro ⟨_,_,_,c',T,ht,hf⟩
  obtain ⟨A,⟨S,H,r⟩,_⟩ := hd
  have ht' := IsHalfTrace.unique b r.trace ht
  subst T
  have hA : D = A := by
    refine ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => ?_
    obtain ⟨u,hu,a,he,ha,hl⟩ := hf f
    have hu' := (r.lift f u).mpr ⟨hu,a,he,ha⟩
    subst u
    have hl' := r.normal_limit c' ho hb b f he ha
    have heq := tendsto_nhds_unique (hl (H g) _ EventuallyEq.rfl) (hl' _ _ EventuallyEq.rfl)
    rwa [r.restrict] at heq
  exact hA.symm ▸ (show IsDtN A from ⟨S,H,r⟩)

theorem Polygon.dtn_iff_flux {q} (p : Polygon q Ω) (hq : 3 ≤ q) : IsDtN D ↔ IsFluxDtN D := by
  obtain ⟨_,_,_,_,_,_,_,⟨c⟩⟩ := polygon_charts q hq Ω p
  exact c.dtn_iff_flux p.domain.1 p.domain.2 (p.h1_bounds hq) (p.dtn hq)

theorem Smooth.dtn_iff_flux (s : Smooth Ω) : IsDtN D ↔ IsFluxDtN D := by
  obtain ⟨_,_,_,_,_,he⟩ := smooth_charts Ω s
  obtain ⟨_,⟨c⟩⟩ := he.exists
  exact c.dtn_iff_flux s.1 s.2.1 s.h1_bounds s.dtn

end Steklov.Plane
