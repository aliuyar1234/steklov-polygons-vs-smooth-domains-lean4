module

public import Steklov.Distribution
public import Steklov.TraceRange
import Mathlib.Analysis.Normed.Operator.Banach

/-! The continuous trace with values in W^{1/2,2} and the harmonic right
inverse. Both act on the full spaces, without quotienting by constants. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff

variable {Ω : Set ℂ} {T : H1 Ω →L[ℝ] Half Ω} {u v : H1 Ω} {f : Half Ω}

instance : CompleteSpace (H1 Ω) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def IsHalfTrace (T : H1 Ω →L[ℝ] Half Ω) : Prop := IsTrace ((Half.value Ω).comp T)

theorem IsHalfTrace.unique (h : H1Bounds Ω) (hT : IsHalfTrace T)
    {S : H1 Ω →L[ℝ] Half Ω} (hS : IsHalfTrace S) : S = T := by
  obtain ⟨_,_,hu,_⟩ := h.identify
  have he := (hu _ hS).trans (hu _ hT).symm
  exact ContinuousLinearMap.ext fun u => Half.injective (DFunLike.congr_fun he u)

theorem H1Bounds.half_trace (h : H1Bounds Ω) (hr : TraceRange Ω) :
    ∃! T : H1 Ω →L[ℝ] Half Ω, IsHalfTrace T := by
  obtain ⟨S,hs,_,E,he⟩ := h.identify
  have hv (u) : ∃ f, Half.value Ω f = S u := (hr _).mp
    ⟨u.val.2,by rw [← he]; exact (E u).property⟩
  choose g hg using hv
  let L : H1 Ω →ₗ[ℝ] Half Ω :=
    { toFun := g
      map_add' := fun x y => Half.injective (by rw [map_add,hg,hg,hg,map_add])
      map_smul' := fun r x => Half.injective (by rw [map_smul,hg,hg,map_smul]; rfl) }
  have hc : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun v x y hv hy => Half.injective ?_
    change Half.value Ω y = Half.value Ω (g x)
    rw [hg]
    exact tendsto_nhds_unique ((((Half.value Ω).continuous.tendsto y).comp hy).congr
      (fun n => hg (v n))) ((S.continuous.tendsto x).comp hv)
  let T : H1 Ω →L[ℝ] Half Ω := ⟨L,hc⟩
  have ht : IsHalfTrace T := by
    rw [IsHalfTrace,show (Half.value Ω).comp T = S from ContinuousLinearMap.ext hg]
    exact hs
  exact ⟨T,ht,fun _ => IsHalfTrace.unique h ht⟩

private lemma coordinates (h : H1Bounds Ω) (ht : IsHalfTrace T) :
    ∃ E : H1 Ω ≃L[ℝ] pairs Ω, ∀ u, (E u).val = (u.val.2,Half.value Ω (T u)) := by
  obtain ⟨S,_,hs,E,he⟩ := h.identify
  rw [← hs _ ht] at he
  exact ⟨E,he⟩

/-- Variational Dirichlet problem with given trace and all zero-trace tests. -/
def Dirichlet (T : H1 Ω →L[ℝ] Half Ω) (f : Half Ω) (u : H1 Ω) : Prop :=
  T u = f ∧ ∀ v : H1 Ω, T v = 0 → ⟪u.val.2,v.val.2⟫ = 0

theorem Dirichlet.unique (h : H1Bounds Ω) (ht : IsHalfTrace T)
    (hu : Dirichlet T f u) (hv : Dirichlet T f v) : u = v := by
  have hz : T (u-v) = 0 := by rw [map_sub,hu.1,hv.1,sub_self]
  have he : ⟪u.val.2-v.val.2,u.val.2-v.val.2⟫ = 0 := by
    rw [inner_sub_left]; exact sub_eq_zero.mpr ((hu.2 _ hz).trans (hv.2 _ hz).symm)
  obtain ⟨E,hE⟩ := coordinates h ht
  apply E.injective
  exact Subtype.ext (by rw [hE,hE,hu.1,hv.1,sub_eq_zero.mp (inner_self_eq_zero.mp he)])

private lemma solve (h : H1Bounds Ω) (hr : TraceRange Ω) (ht : IsHalfTrace T) (f : Half Ω) :
    ∃ u, Dirichlet T f u := by
  obtain ⟨E,hE⟩ := coordinates h ht
  obtain ⟨x,hx⟩ := (hr _).mpr ⟨f,rfl⟩
  let G := graph Ω (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨y,hy,_⟩ := G.minimize hx
  obtain ⟨u,hu⟩ := E.surjective ⟨_,hy⟩
  have he : (u.val.2,Half.value Ω (T u)) = ((y : Field Ω),Half.value Ω f) :=
    (hE u).symm.trans (congrArg Subtype.val hu)
  obtain ⟨hey,hef⟩ := Prod.mk.inj he
  refine ⟨u,Half.injective hef,fun v hv => ?_⟩
  rw [hey]
  have hm := (E v).property
  rw [hE,hv,map_zero] at hm
  exact (G.Z.mem_orthogonal' _).mp y.property.2 _ hm

theorem IsHalfTrace.extension (h : H1Bounds Ω) (hr : TraceRange Ω) (ht : IsHalfTrace T) :
    ∃! H : Half Ω →L[ℝ] H1 Ω, ∀ f, Dirichlet T f (H f) := by
  choose g hg using solve h hr ht
  let H : Half Ω →ₗ[ℝ] H1 Ω :=
    { toFun := g
      map_add' := by
        intro f j
        exact Dirichlet.unique h ht (hg _) ⟨by rw [map_add,(hg f).1,(hg j).1],
          fun v hv => by simp only [Submodule.coe_add,Prod.snd_add,inner_add_left,
            (hg f).2 v hv,(hg j).2 v hv,add_zero]⟩
      map_smul' := by
        intro r f
        exact Dirichlet.unique h ht (hg _) ⟨by rw [map_smul,(hg f).1]; rfl,
          fun v hv => by simp only [Submodule.coe_smul_of_tower,Prod.smul_snd,
            real_inner_smul_left,(hg f).2 v hv,mul_zero]⟩ }
  have hc : Continuous H := by
    refine H.continuous_of_seq_closed_graph fun a f u ha hu =>
      Dirichlet.unique h ht ⟨?_,fun v hv => ?_⟩ (hg f)
    · exact tendsto_nhds_unique (((T.continuous.tendsto u).comp hu).congr
        (fun n => (hg (a n)).1)) ha
    · have hh : Continuous (fun w : H1 Ω => ⟪w.val.2,v.val.2⟫) :=
        continuous_subtypeVal.snd.inner continuous_const
      exact tendsto_nhds_unique (((hh.tendsto u).comp hu).congr
        (fun n => (hg (a n)).2 _ hv)) tendsto_const_nhds
  exact ⟨⟨H,hc⟩,hg,fun _ he => ContinuousLinearMap.ext fun f => Dirichlet.unique h ht (he f) (hg f)⟩

/-- The distributional Laplace equation, using arbitrary interior tests. -/
def WeaklyHarmonic (u : H1 Ω) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ z in Ω, ⟪u.val.2 z,gradient ψ z⟫) = 0

theorem Dirichlet.harmonic (h : H1Bounds Ω) (ho : IsOpen Ω) (ht : IsHalfTrace T)
    (hu : Dirichlet T f u) : WeaklyHarmonic u := by
  intro ψ hψ _ hs
  obtain ⟨_,_,h⟩ := h
  obtain ⟨v,x,_,hv,hx,_⟩ := h ψ (fun _ _ => hψ.contDiffAt)
  let w : H1 Ω := ⟨(v,x),Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨ψ,fun _ _ => hψ.contDiffAt,hv,hx⟩)⟩
  have hz : T w = 0 := by
    apply Half.injective; rw [map_zero]
    refine Lp.ext ((ht ψ (fun _ _ => hψ.contDiffAt) w hv hx).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun z h => ?_
    rw [ho.frontier_eq] at h
    exact image_eq_zero_of_notMem_tsupport (mt (@hs _) h.2)
  have he : ⟪u.val.2,x⟫ = 0 := hu.2 w hz
  rw [L2.inner_def] at he
  exact (integral_congr_ae (hx.mono fun _ h => by rw [h])).symm.trans he

private lemma Tube.dirichlet_iff {l : Loop Ω} {r : ℝ} {F : ℝ → ℝ → Collar.Frame}
    (c : Tube l r F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hi : ∀ z ∈ frontier Ω, Inward Ω z) (h : H1Bounds Ω) (ht : IsHalfTrace T) :
    Dirichlet T f u ↔ T u = f ∧ WeaklyHarmonic u := by
  refine ⟨fun hu => ⟨hu.1, Dirichlet.harmonic h ho ht hu⟩, fun ⟨he,hu⟩ => ⟨he,?_⟩⟩
  let L := (innerSL ℝ u.val.2).comp (ContinuousLinearMap.snd ℝ (Bulk Ω) (Field Ω))
  have hz : Localize.supported Ω Ω ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro p ⟨ψ,hψ,hs,_,hx⟩
    have hc : HasCompactSupport ψ := hb.isCompact_closure.of_isClosed_subset
      (isClosed_tsupport ψ) (hs.trans subset_closure)
    change ⟪u.val.2,p.2⟫ = 0
    rw [L2.inner_def]
    exact (integral_congr_ae (hx.mono fun _ h => by rw [h])).trans (hu ψ hψ hc hs)
  intro v hv
  exact hz (c.zero_trace ho hb hi h ht v (by rw [ContinuousLinearMap.comp_apply,hv,map_zero]))

/-- In particular, even imposing the Laplace equation only against compact
interior tests determines the H¹ extension uniquely. -/
theorem Polygon.dirichlet_iff {q} (p : Polygon q Ω) (hq : 3 ≤ q) (ht : IsHalfTrace T) :
    Dirichlet T f u ↔ T u = f ∧ WeaklyHarmonic u := by
  obtain ⟨_,_,_,_,_,_,_,⟨c⟩⟩ := polygon_charts q hq Ω p
  exact c.dirichlet_iff p.domain.1 p.domain.2 (fun _ => p.inward) (p.h1_bounds hq) ht

theorem Smooth.dirichlet_iff (p : Smooth Ω) (ht : IsHalfTrace T) :
    Dirichlet T f u ↔ T u = f ∧ WeaklyHarmonic u := by
  obtain ⟨_,_,_,_,_,he⟩ := smooth_charts Ω p
  obtain ⟨_,⟨c⟩⟩ := he.exists
  exact c.dirichlet_iff p.1 p.2.1 (fun _ => p.inward) p.h1_bounds ht

end Steklov.Plane
