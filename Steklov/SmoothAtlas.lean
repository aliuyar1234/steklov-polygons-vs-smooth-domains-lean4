module

public import Steklov.LocalLength
import Mathlib.Tactic.Ring

/-! A smooth arclength germ is unique: its transition derivative has
absolute value one, and the same inward side rules out minus one. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {Ω : Set ℂ} {x : ℂ} {f g : Walk}

def SmoothPoint (Ω : Set ℂ) (f : Walk) (s : ℝ) :=
  ContDiffAt ℝ ∞ f s ∧ f s ∈ frontier Ω ∧ ‖deriv f s‖ = 1 ∧ LeftHand Ω (f s) (deriv f s)

def SmoothArc (Ω : Set ℂ) (f : Walk) := ∀ᶠ s in 𝓝 0, SmoothPoint Ω f s

lemma SmoothPoint.translate {s t : ℝ} (h : SmoothPoint Ω f (t+s)) : SmoothPoint Ω (slide f s) t := by
  have hd := (((h.1.differentiableAt (by simp)).hasDerivAt).comp_add_const t s).deriv
  change deriv (slide f s) t = _ at hd
  refine ⟨h.1.comp t (contDiffAt_id.add contDiffAt_const),h.2.1,?_⟩
  rw [hd]; exact h.2.2

lemma of_smooth_arcs (h : ∀ s, SmoothArc Ω (slide f s)) (s) : SmoothPoint Ω f s := by
  have he : SmoothPoint Ω (slide f s) (s+(-s)) := by
    rw [add_neg_cancel]; exact (h s).self_of_nhds
  simpa using he.translate

lemma Level.agree (b : Level Ω x) (hb : ∀ᶠ s in 𝓝 0, ‖deriv b.p s‖ = 1)
    (h : SmoothArc Ω f) (he : f 0 = x) : f =ᶠ[𝓝 0] b.p := by
  let k := b.u ∘ f
  have hf : Tendsto f (𝓝 0) (𝓝 x) := by simpa only [ContinuousAt,he] using h.self_of_nhds.1.continuousAt
  have hu : Tendsto b.u (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt,b.origin] using b.smooth.self_of_nhds.continuousAt
  have ht := hu.comp hf
  have hk : f =ᶠ[𝓝 0] b.p ∘ k :=
    (h.and (hf.eventually b.match_edge)).mono fun _ h => (h.2 h.1.2.1).symm
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt k 1 t := by
    filter_upwards [h,hf.eventually b.smooth,ht.eventually b.normal,ht.eventually hb,
      hk.eventuallyEq_nhds] with t hh h₁ h₂ h₃ heq
    have hc : HasDerivAt k (deriv k t) t := ((h₁.comp t hh.1).differentiableAt (by simp)).hasDerivAt
    have hp : HasDerivAt b.p (deriv b.p (k t)) (k t) := (h₂.1.differentiableAt (by simp)).hasDerivAt
    have ha := ((hp.scomp _ hc).congr_of_eventuallyEq heq).deriv
    have hn := hh.2.2.1
    rw [ha,norm_smul,Real.norm_eq_abs,h₃,mul_one] at hn
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with h|h
    · rwa [h] at hc
    · have hh' := hh.2.2.2
      rw [heq.eq_of_nhds,ha,h,neg_one_smul] at hh'
      exact (h₂.2.2.1.opposite h₂.2.1 hh').elim
  obtain ⟨u,v,h₀,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
  have ht' (t) (hu : t ∈ Ioo u v) : HasDerivAt k 1 t := hh hu
  have hi : EqOn k id (Ioo u v) := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun _ ht => (ht' _ ht).differentiableAt.differentiableWithinAt) differentiableOn_id
    (fun _ ht => (ht' _ ht).deriv.trans (hasDerivAt_id _).deriv.symm) h₀ (by simp [k,he,b.origin])
  filter_upwards [hk,isOpen_Ioo.mem_nhds h₀] with t h h'
  exact h.trans (congrArg b.p (hi h'))

theorem Smooth.atlas (a : Smooth Ω) : Atlas (frontier Ω) (SmoothArc Ω) := by
  refine ⟨a.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,
    fun h => h.self_of_nhds.2.1,fun h => h.self_of_nhds.1.continuousAt,?_,?_,?_⟩
  · intro f g hf he
    filter_upwards [hf,he.eventuallyEq_nhds] with s hs he
    refine ⟨hs.1.congr_of_eventuallyEq he,?_⟩
    rw [he.eq_of_nhds,he.deriv_eq]; exact hs.2
  · intro f g hf hg he
    obtain ⟨b,hb⟩ := (a.level hf.self_of_nhds.2.1).some.unit
    exact (b.agree hb hf rfl).trans (b.agree hb hg he.symm).symm
  · intro x hx
    obtain ⟨b,hb⟩ := (a.level hx).some.unit
    have ha : SmoothArc Ω b.p := (b.normal.and hb).mono fun _ h =>
      ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.1⟩
    refine ⟨b.p,b.base,?_,?_,?_⟩
    · filter_upwards [ha.eventually_nhds] with s hs
      have ht : Tendsto (fun t => t+s) (𝓝 0) (𝓝 s) := by
        simpa using (show Continuous (fun t => t+s) by fun_prop).tendsto 0
      exact (ht.eventually hs).mono fun _ h => h.translate
    · filter_upwards [b.normal] with t ht
      exact fun he => ht.2.2.2.symm.trans ((congrArg b.u he).trans b.origin)
    · intro J hJ
      have hu : Tendsto b.u (𝓝 x) (𝓝 0) := by
        simpa only [ContinuousAt,b.origin] using b.smooth.self_of_nhds.continuousAt
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [hu hJ,b.match_edge] with y hy h using fun he => ⟨_,hy,h he⟩

lemma Tour.oval (l : Tour Ω (SmoothArc Ω)) : ∃ a : Loop Ω, Oval a := by
  have h (s : ℝ) : ContDiffAt ℝ ∞ l.γ s ∧ ‖deriv l.γ s‖ = l.d^2 ∧
      LeftHand Ω (l.γ s) (deriv l.γ s) := by
    obtain ⟨f,hf,he⟩ := l.arcs s
    let g (t : ℝ) := l.d^2 * (t-s)
    have h₀ : g s = 0 := by simp [g]
    have hγ : l.γ = f ∘ g := funext fun t => by simpa [g] using he (t-s)
    have ht : SmoothPoint Ω f (g s) := h₀.symm ▸ hf.self_of_nhds
    have hg : HasDerivAt g (l.d^2) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const s).const_mul (l.d^2)
    have hp := pow_pos l.pos 2
    rw [hγ,(((ht.1.differentiableAt (by simp)).hasDerivAt).scomp s hg).deriv,
      norm_smul,Real.norm_of_nonneg hp.le,ht.2.2.1,mul_one]
    exact ⟨ht.1.comp _ (by unfold g; fun_prop),rfl,ht.2.2.2.smul hp⟩
  have hd : ContDiff ℝ ∞ l.γ := contDiff_iff_contDiffAt.mpr fun _ => (h _).1
  have ha (s) := (hd.differentiable (by simp) s).hasDerivAt
  exact ⟨l.loop (fun s => ⟨_,(ha s).hasDerivWithinAt,(h s).2.1⟩)
    (.of_forall fun s => ⟨ha s,(h s).2.1⟩),hd,l.periodic,fun s => (h s).2.1,fun s => (h s).2.2⟩

end Steklov.Plane
