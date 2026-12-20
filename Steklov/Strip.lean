module

public import Steklov.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformize local inverse charts, including the cut at ±π. The
inverse phase, unlike the parameter, can be Lipschitz across the cut. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Real Collar Pole
open scoped Topology NNReal

def slab (h : ℝ) : Set ℂ := {z | z.re ∈ period ∧ z.im ∈ Icc 0 h}

def baseLine := Complex.ofReal '' period

theorem compact_base : IsCompact baseLine := isCompact_Icc.image Complex.continuous_ofReal

theorem compact_slab (h : ℝ) : IsCompact (slab h) := by
  let E := Complex.equivRealProdCLM.symm
  have he : slab h = E '' (period ×ˢ Icc 0 h) := by
    ext z
    exact ⟨fun hz => ⟨(z.re,z.im),hz,rfl⟩,by rintro ⟨⟨s,t⟩,hs,rfl⟩; exact hs⟩
  rw [he]; exact (isCompact_Icc.prod isCompact_Icc).image E.continuous

theorem thin_slab {P : ℂ → Prop} (hp : ∀ s ∈ period, ∀ᶠ z in 𝓝 (s:ℂ), P z) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ slab h, P z := by
  let E := Complex.equivRealProdCLM.symm
  have h : period ×ˢ ({0} : Set ℝ) ⊆ interior {z | P (E z)} := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    change t = 0 at ht; subst t
    exact mem_interior_iff_mem_nhds.mpr ((E.continuous.tendsto (s,0)).eventually (hp s hs))
  obtain ⟨u,v,_,hv,hu,hv',huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior h
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds (hv' (mem_singleton _)))
  filter_upwards [Ioo_mem_nhdsGT hab.2] with h hh
  intro z hz
  have he := interior_subset (huv (show (z.re,z.im) ∈ u ×ˢ v from
    ⟨hu hz.1,hb ⟨hab.1.trans_le hz.2.1,hz.2.2.trans_lt hh.2⟩⟩))
  exact he

lemma uniform_bound {X : Type*} [TopologicalSpace X] {S : Set X} (hc : IsCompact S)
    {P : ℝ≥0 → X → Prop} (hm : ∀ {a b}, a ≤ b → ∀ x, P a x → P b x)
    (hp : ∀ x ∈ S, ∃ a, ∀ᶠ y in 𝓝 x, P a y) : ∃ a, ∀ᶠ y in 𝓝ˢ S, P a y := by
  refine hc.induction_on (p := fun s => ∃ a, ∀ᶠ y in 𝓝ˢ s, P a y)
    ⟨0,by simp⟩ (fun _ _ h ⟨a,ha⟩ => ⟨a,ha.filter_mono (nhdsSet_mono h)⟩) ?_ ?_
  · rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rw [nhdsSet_union,eventually_sup]
    exact ⟨ha.mono (hm (le_max_left _ _)),hb.mono (hm (le_max_right _ _))⟩
  · intro x hx
    obtain ⟨a,ha⟩ := hp x hx
    exact ⟨{y | ∀ᶠ z in 𝓝 y, P a z},mem_nhdsWithin_of_mem_nhds ha.eventually_nhds,
      a,mem_nhdsSet_iff_forall.mpr (fun _ h => h)⟩

def LipAt {X : Type*} [PseudoMetricSpace X] {Y : Type*} [PseudoMetricSpace Y] (f : X → Y) (x : X) :=
  ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s

lemma LipAt.cont {X : Type*} [PseudoMetricSpace X] {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {x : X} (hf : LipAt f x) : ContinuousAt f x := by
  obtain ⟨_,_,hs,h⟩ := hf
  exact (h.continuousOn _ (mem_of_mem_nhds hs)).continuousAt hs

lemma LipAt.comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : Y → Z} {x : X} (hg : LipAt g (f x)) (hf : LipAt f x) : LipAt (g ∘ f) x := by
  have hc := hf.cont
  obtain ⟨_,s,hs,h⟩ := hf
  obtain ⟨_,t,ht,k⟩ := hg
  exact ⟨_,s ∩ f ⁻¹' t,inter_mem hs (hc ht),k.comp (h.mono inter_subset_left) (fun _ h => h.2)⟩

theorem lip_near {φ : ℂ → ℂ} (hp : ∀ s ∈ period, LipAt φ s) :
    ∃ (ψ : ℂ → ℂ) (K : ℝ≥0), LipschitzWith K ψ ∧ ∀ s ∈ period, ψ =ᶠ[𝓝 (s:ℂ)] φ := by
  have ht : {z | LipAt φ z} ∈ 𝓝ˢ baseLine := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨K,V,hv,h⟩ := hp _ hs
    exact mem_of_superset (eventually_eventually_nhds.mpr hv) fun _ hw => ⟨K,V,hw,h⟩
  obtain ⟨A,⟨ha,hc⟩,hh⟩ := compact_base.nhdsSet_basis_isCompact.mem_iff.mp ht
  have hl : LocallyLipschitzOn A φ := by
    intro z hz
    obtain ⟨K,V,hv,h⟩ := (show LipAt φ z from hh hz)
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hv,h⟩
  obtain ⟨_,h⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨ψ,hψ,he⟩ := h.extend_finite_dimension
  refine ⟨ψ,_,hψ,fun s hs => ?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.mp ha _ (mem_image_of_mem _ hs)] with z hz
  exact (he hz).symm

def tag (z : ℂ) : ℂ × ℝ := (Complex.exp (z.re * Complex.I),z.im)

lemma tag_diff : ContDiff ℝ 1 tag := by
  exact ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul
    contDiff_const).cexp.prodMk Complex.imCLM.contDiff

lemma tag_period : Function.Periodic tag ((2*π:ℝ):ℂ) := by
  intro z
  simp [tag,Complex.exp_add,add_mul,Complex.exp_two_pi_mul_I]

lemma tag_inj {z w : ℂ} (hz : z.re ∈ circle) (hw : w.re ∈ circle) (he : tag z = tag w) : z = w := by
  have he' : Complex.exp ((z.re:ℂ) * Complex.I) = Complex.exp ((w.re:ℂ) * Complex.I) := congrArg Prod.fst he
  have hr := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hz.1) (by simpa using hz.2.le)
    (by simpa using hw.1) (by simpa using hw.2.le) he'
  exact Complex.ext (by simpa using congrArg Complex.im hr) (congrArg Prod.snd he)

/-- One-sided inverse near a single boundary point. The first coordinate
of `η` is a real variable on an unwrapped interval. -/
structure Sheet (Ω : Set ℂ) (φ : ℂ → ℂ) (s : ℝ) where
  η : ℂ → ℂ
  lip : LipAt φ s
  back : LipAt η (φ s)
  left : ∀ᶠ z in 𝓝 (s:ℂ), 0 ≤ z.im → η (φ z) = z ∧ (0 < z.im → φ z ∈ Ω)
  right : ∀ᶠ w in 𝓝 (φ s), w ∈ Ω → φ (η w) = w ∧ 0 < (η w).im

structure Sheets {Ω : Set ℂ} (l : Loop Ω) (φ : ℂ → ℂ) : Prop where
  base : ∀ s ∈ period, φ s = l.γ s
  periodic : Function.Periodic φ ((2*π:ℝ):ℂ)
  chart : ∀ s ∈ period, Nonempty (Sheet Ω φ s)
  smooth : ∀ᵐ (s : ℝ) ∂volume.restrict circle, ContDiffAt ℝ 1 φ s

end Steklov.Plane
