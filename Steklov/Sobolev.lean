module

public import Steklov.Norms
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

/-! The H¹ completion uses only area integrals. Its trace is the continuous
extension of boundary restriction. Projections of the same smooth triples
identify the two completions, including the gradient coordinate. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Filter Set Module
open scoped ContDiff RealInnerProductSpace NNReal Topology

abbrev Bulk (Ω : Set ℂ) := Lp ℝ 2 (area Ω)

def functions (Ω : Set ℂ) : Set (Bulk Ω × Field Ω) :=
  {z | ∃ f : ℂ → ℝ, (∀ w ∈ closure Ω, ContDiffAt ℝ ∞ f w) ∧
    (z.1 : ℂ → ℝ) =ᵐ[area Ω] f ∧ (z.2 : ℂ → ℂ) =ᵐ[area Ω] gradient f}

def H1 (Ω : Set ℂ) := (Submodule.span ℝ (functions Ω)).topologicalClosure

variable {Ω : Set ℂ}

def IsTrace (T : H1 Ω →L[ℝ] Data Ω) : Prop :=
  ∀ (f : ℂ → ℝ), (∀ w ∈ closure Ω, ContDiffAt ℝ ∞ f w) → ∀ z : H1 Ω,
    (z.val.1 : ℂ → ℝ) =ᵐ[area Ω] f → (z.val.2 : ℂ → ℂ) =ᵐ[area Ω] gradient f →
    (T z : ℂ → ℝ) =ᵐ[edge Ω] f

def H1weak (T : H1 Ω →L[ℝ] Data Ω) (t : ℝ) : Submodule ℝ (H1 Ω) where
  carrier := {u | ∀ v : H1 Ω, ⟪u.val.2,v.val.2⟫ = t * ⟪T u,T v⟫}
  zero_mem' _ := by simp
  add_mem' hx hy v := by
    simp only [Submodule.coe_add,Prod.snd_add,inner_add_left,hx v,hy v,map_add,mul_add]
  smul_mem' r _ hx v := by
    simp only [Submodule.coe_smul_of_tower,Prod.smul_snd,real_inner_smul_left,hx v,map_smul,
      mul_left_comm r t]

private abbrev Triple (Ω : Set ℂ) := Bulk Ω × Field Ω × Data Ω

private lemma in_closure (Ω : Set ℂ) : ∀ᵐ w ∂area Ω, w ∈ closure Ω :=
  ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)

private def triples (Ω : Set ℂ) : Submodule ℝ (Triple Ω) where
  carrier := {z | ∃ f : ℂ → ℝ, (∀ w ∈ closure Ω, ContDiffAt ℝ ∞ f w) ∧
    (z.1 : ℂ → ℝ) =ᵐ[area Ω] f ∧ (z.2.1 : ℂ → ℂ) =ᵐ[area Ω] gradient f ∧
    (z.2.2 : ℂ → ℝ) =ᵐ[edge Ω] f}
  zero_mem' := ⟨Function.const _ (0:ℝ),fun _ _ => contDiffAt_const,Lp.coeFn_zero _ _ _,
    by rw [gradient_const']; exact Lp.coeFn_zero _ _ _,Lp.coeFn_zero _ _ _⟩
  add_mem' {z y} hz hy := by
    obtain ⟨f,hf,hu,hx,hb⟩ := hz
    obtain ⟨g,hg,hv,hw,hc⟩ := hy
    refine ⟨f+g,fun w h => (hf w h).add (hg w h),
      (Lp.coeFn_add _ _).trans (hu.add hv),?_,(Lp.coeFn_add _ _).trans (hb.add hc)⟩
    refine (Lp.coeFn_add z.2.1 y.2.1).trans ((hx.add hw).trans ?_)
    filter_upwards [in_closure Ω] with w h
    rw [Pi.add_apply,gradient,gradient,gradient,fderiv_add ((hf w h).differentiableAt (by simp))
      ((hg w h).differentiableAt (by simp)),map_add]
  smul_mem' r z hz := by
    obtain ⟨f,hf,hu,hx,hb⟩ := hz
    refine ⟨r • f,fun w h => (hf w h).const_smul r,?_,?_,?_⟩
    · exact (Lp.coeFn_smul r z.1).trans (hu.fun_comp (r • ·))
    · refine (Lp.coeFn_smul r z.2.1).trans ?_
      filter_upwards [in_closure Ω,hx] with w h he
      rw [Pi.smul_apply,he,gradient,gradient,fderiv_const_smul
        ((hf w h).differentiableAt (by simp)),map_smul]
    · exact (Lp.coeFn_smul r z.2.2).trans (hb.fun_comp (r • ·))

private lemma project {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (S : Submodule ℝ E) (p : E →L[ℝ] G) (D : Submodule ℝ G) (he : S.map p.toLinearMap = D)
    (K : ℝ≥0) (hb : ∀ z ∈ S, ‖z‖ ≤ K * ‖p z‖) :
    ∃ e : S.topologicalClosure ≃L[ℝ] D.topologicalClosure, ∀ z, (e z : G) = p z := by
  let f := p.comp S.topologicalClosure.subtypeL
  have h : AntilipschitzWith K f := by
    have hc : IsClosed {z : E | ‖z‖ ≤ K * ‖p z‖} := isClosed_le (by fun_prop) (by fun_prop)
    exact f.antilipschitz_of_bound fun z => closure_minimal (fun _ hz => hb _ hz) hc z.property
  let : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  have hr := h.isClosed_range f.uniformContinuous
  have hh : D.topologicalClosure = f.range := by
    rw [← he]
    apply le_antisymm
    · refine closure_minimal ?_ hr
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨⟨z,Submodule.le_topologicalClosure S hz⟩,rfl⟩
    · rintro _ ⟨z,rfl⟩
      exact S.topologicalClosure_map p ⟨z,z.property,rfl⟩
  rw [hh]
  exact ⟨f.equivRange h.injective hr,fun _ => rfl⟩

private lemma H1Bounds.coordinates (h : H1Bounds Ω) :
    (∃ A : (triples Ω).topologicalClosure ≃L[ℝ] H1 Ω,
      ∀ z, (A z).val = (z.val.1,z.val.2.1)) ∧
    (∃ B : (triples Ω).topologicalClosure ≃L[ℝ] pairs Ω, ∀ z, (B z).val = z.val.2) := by
  obtain ⟨C,hc,h⟩ := h
  let q := ContinuousLinearMap.snd ℝ (Bulk Ω) (Field Ω × Data Ω)
  let p := (ContinuousLinearMap.fst ℝ (Bulk Ω) (Field Ω × Data Ω)).prod
    ((ContinuousLinearMap.fst ℝ (Field Ω) (Data Ω)).comp q)
  have hp : (triples Ω).map p.toLinearMap = Submodule.span ℝ (functions Ω) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨z,⟨f,hf,hu,hx,_⟩,rfl⟩
      exact Submodule.subset_span ⟨f,hf,hu,hx⟩
    · rintro ⟨u,x⟩ ⟨f,hf,hu,hx⟩
      obtain ⟨_,_,b,_,_,hb,_⟩ := h f hf
      exact ⟨(u,x,b),⟨f,hf,hu,hx,hb⟩,rfl⟩
  have hq : (triples Ω).map q.toLinearMap = Submodule.span ℝ (tests Ω) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨z,⟨f,hf,_,hx,hb⟩,rfl⟩
      exact Submodule.subset_span ⟨f,hf,hx,hb⟩
    · rintro ⟨x,b⟩ ⟨f,hf,hx,hb⟩
      obtain ⟨u,_,_,hu,_⟩ := h f hf
      exact ⟨(u,x,b),⟨f,hf,hu,hx,hb⟩,rfl⟩
  let K : ℝ≥0 := ⟨max 1 (2*C),le_trans zero_le_one (le_max_left _ _)⟩
  have bound (u x b : ℝ) (hx : 0 ≤ x) (hb : b ≤ C*(x+u)) :
      max u (max x b) ≤ K * max u x := by
    have hx' := le_max_right u x
    have hu' := le_max_left u x
    have hn := hx.trans hx'
    have ht : max u x ≤ K * max u x := le_mul_of_one_le_left hn (le_max_left _ _)
    refine max_le (hu'.trans ht) (max_le (hx'.trans ht) (hb.trans ?_))
    calc
      _ ≤ C * (2 * max u x) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = 2*C * max u x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  have both (z : Triple Ω) (hz : z ∈ triples Ω) : ‖z‖ ≤ K * ‖p z‖ ∧ ‖z‖ ≤ K * ‖q z‖ := by
    obtain ⟨f,hf,hu,hx,hb⟩ := hz
    obtain ⟨u,x,b,hu',hx',hb',h₁,h₂⟩ := h f hf
    have he : z = (u,x,b) := Prod.ext (Lp.ext (hu.trans hu'.symm))
      (Prod.ext (Lp.ext (hx.trans hx'.symm)) (Lp.ext (hb.trans hb'.symm)))
    rw [he]
    change max ‖u‖ (max ‖x‖ ‖b‖) ≤ K * max ‖u‖ ‖x‖ ∧
      max ‖u‖ (max ‖x‖ ‖b‖) ≤ K * max ‖x‖ ‖b‖
    refine ⟨bound _ _ _ (norm_nonneg _) h₂,?_⟩
    simpa only [max_assoc,max_comm,max_left_comm] using bound _ _ _ (norm_nonneg _) h₁
  exact ⟨project _ p _ hp K (fun z hz => (both z hz).1),
    project _ q _ hq K (fun z hz => (both z hz).2)⟩

lemma H1Bounds.approximation (h : H1Bounds Ω) (u : H1 Ω) :
    ∃ v : ℕ → H1 Ω, Tendsto v atTop (𝓝 u) ∧ ∀ n, (v n).val ∈ functions Ω := by
  obtain ⟨⟨A,ha⟩,_⟩ := h.coordinates
  obtain ⟨w,rfl⟩ := A.surjective u
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp w.property
  let z (n) : (triples Ω).topologicalClosure := ⟨v n,Submodule.le_topologicalClosure _ (hv n)⟩
  have hl' : Tendsto z atTop (𝓝 w) := tendsto_subtype_rng.mpr hl
  refine ⟨A ∘ z,(A.continuous.tendsto w).comp hl',fun n => ?_⟩
  obtain ⟨f,hf,hu,hx,_⟩ := hv n
  rw [Function.comp_apply,ha]
  exact ⟨f,hf,hu,hx⟩

private lemma match_spaces (E : H1 Ω ≃L[ℝ] pairs Ω) (T : H1 Ω →L[ℝ] Data Ω)
    (he : ∀ u, (E u).val = (u.val.2,T u)) (t : ℝ) :
    Nonempty (H1weak T t ≃ₗ[ℝ] eigenspace Ω t) := by
  let L := (pairs Ω).subtype.comp E.toLinearEquiv.toLinearMap
  have hi : Function.Injective L := fun _ _ h => E.injective (Subtype.ext h)
  have hm : (H1weak T t).map L = eigenspace Ω t := by
    apply le_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      refine ⟨(E u).property,fun y hy => ?_⟩
      obtain ⟨v,hv⟩ := E.surjective ⟨y,hy⟩
      have h : (v.val.2,T v) = y := (he v).symm.trans (congrArg Subtype.val hv)
      rw [← h,show L u = _ from he u]
      exact hu v
    · intro z hz
      obtain ⟨u,hu⟩ := E.surjective ⟨z,hz.1⟩
      refine ⟨u,fun v => ?_,congrArg Subtype.val hu⟩
      have h := hz.2 _ (E v).property
      rw [← (show (E u).val = z from congrArg Subtype.val hu),he,he] at h
      exact h
  exact ⟨(Submodule.equivMapOfInjective L hi _).trans (LinearEquiv.ofEq _ _ hm)⟩

/-- The map sending a function to its gradient and trace is an isomorphism
onto the pair completion, also for functions with nonzero mean. -/
theorem H1Bounds.identify (h : H1Bounds Ω) : ∃ T : H1 Ω →L[ℝ] Data Ω, IsTrace T ∧
    (∀ S, IsTrace S → S = T) ∧ ∃ E : H1 Ω ≃L[ℝ] pairs Ω, ∀ u, (E u).val = (u.val.2,T u) := by
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := h.coordinates
  let E := A.symm.trans B
  let T := (ContinuousLinearMap.snd ℝ (Field Ω) (Data Ω)).comp
    ((pairs Ω).subtypeL.comp E.toContinuousLinearMap)
  have he (w) : (E (A w)).val = w.val.2 := by
    change (B (A.symm (A w))).val = _
    rw [A.symm_apply_apply,hb]
  have hg (u) : (E u).val = (u.val.2,T u) := by
    refine Prod.ext ?_ rfl
    obtain ⟨w,rfl⟩ := A.surjective u
    rw [he,ha]
  have ht : IsTrace T := by
    intro f hf u hu hx
    obtain ⟨_,_,h'⟩ := h
    obtain ⟨_,_,b,_,_,hz,_⟩ := h' f hf
    let w : (triples Ω).topologicalClosure := ⟨(u.val.1,u.val.2,b),
      Submodule.le_topologicalClosure _ ⟨f,hf,hu,hx,hz⟩⟩
    have hw : A w = u := Subtype.ext (ha w)
    change ((E u).val.2 : ℂ → ℝ) =ᵐ[edge Ω] f
    rw [← hw,he]
    exact hz
  refine ⟨T,ht,?_,E,hg⟩
  intro S hs
  ext u : 1
  obtain ⟨v,hl,hv⟩ := h.approximation u
  refine tendsto_nhds_unique (((S.continuous.tendsto _).comp hl).congr fun n => ?_)
    ((T.continuous.tendsto _).comp hl)
  obtain ⟨f,hf,hu,hx⟩ := hv n
  exact Lp.ext ((hs f hf _ hu hx).trans (ht f hf _ hu hx).symm)

/-- Trace on the area completion is unique. The all-tests eigenspaces are
linearly equivalent for every parameter, with no scaling of that parameter. -/
theorem H1Bounds.trace (h : H1Bounds Ω) : ∃ T : H1 Ω →L[ℝ] Data Ω, IsTrace T ∧
    (∀ S, IsTrace S → S = T) ∧ ∀ t, Nonempty (H1weak T t ≃ₗ[ℝ] eigenspace Ω t) := by
  obtain ⟨T,ht,hu,E,he⟩ := h.identify
  exact ⟨T,ht,hu,match_spaces E T he⟩

end Steklov.Plane
