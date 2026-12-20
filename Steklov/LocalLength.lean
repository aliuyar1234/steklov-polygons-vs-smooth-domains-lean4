module

public import Steklov.Level
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Arclength and its local inverse. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory
open scoped Topology ContDiff

lemma smooth_integral {v : ℝ → ℝ} (h : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ v s) :
    ∃ S : ℝ → ℝ, S 0 = 0 ∧ ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ S s ∧ HasDerivAt S (v s) s := by
  let S (t) := ∫ s in (0:ℝ)..t, v s
  obtain ⟨a,b,h₀,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hc : ContDiffOn ℝ ∞ v (Ioo a b) := fun _ ht =>
    (show ContDiffAt ℝ ∞ v _ from hs ht).contDiffWithinAt
  have hd (t) (ht : t ∈ Ioo a b) : HasDerivAt S (v t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.continuousOn.mono (ordConnected_Ioo.uIcc_subset h₀ ht)).intervalIntegrable
      (hc.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hS : ContDiffOn ℝ ∞ S (Ioo a b) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨fun t ht =>
      (hd t ht).differentiableAt.differentiableWithinAt,hc.congr fun t ht => (hd t ht).deriv⟩
  refine ⟨S,by simp [S],?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht
  exact ⟨hS.contDiffAt (isOpen_Ioo.mem_nhds ht),hd t ht⟩

variable {Ω : Set ℂ} {x : ℂ}

lemma Level.unit (a : Level Ω x) : ∃ b : Level Ω x, ∀ᶠ s in 𝓝 0, ‖deriv b.p s‖ = 1 := by
  let v (s : ℝ) := ‖deriv a.p s‖
  have hv : ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ v s ∧ 0 < v s := by
    filter_upwards [a.normal] with s hs
    have hn : deriv a.p s ≠ 0 := by
      obtain ⟨_,_,h,_⟩ := hs.2.2.1
      intro he; simp [he] at h
    exact ⟨(smooth_velocity hs.1).norm ℝ hn,norm_pos_iff.mpr hn⟩
  obtain ⟨S,h₀,hS⟩ := smooth_integral (hv.mono fun _ h => h.1)
  have hi := hS.self_of_nhds.2.hasFDerivAt_equiv hv.self_of_nhds.2.ne'
  obtain ⟨r,hr,hl,hr',hc⟩ := smooth_inverse (hS.mono fun _ h => h.1) ⟨_,hi.fderiv.symm⟩
  rw [h₀] at hr hr' hc
  have ht : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,hr] using hc.self_of_nhds.continuousAt
  have hu : Tendsto a.u (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt,a.origin] using a.smooth.self_of_nhds.continuousAt
  have ha : ∀ᶠ t in 𝓝 0, deriv (a.p ∘ r) t = deriv r t • deriv a.p (r t) ∧
      0 < deriv r t ∧ v (r t) * deriv r t = 1 := by
    filter_upwards [hc,ht.eventually a.normal,ht.eventually hS,ht.eventually hv,
      hr'.eventually_nhds] with t he hp h hh hk
    have hd := (he.differentiableAt (by simp)).hasDerivAt
    have heq := (h.2.comp t hd).unique ((hasDerivAt_id' t).congr_of_eventuallyEq hk)
    exact ⟨(((hp.1.differentiableAt (by simp)).hasDerivAt).scomp t hd).deriv,
      pos_of_mul_pos_right (heq.symm ▸ one_pos) hh.2.le,heq⟩
  refine ⟨⟨a.p ∘ r,S ∘ a.u,by simp [hr,a.base],by simp [a.origin,h₀],?_,?_,?_⟩,?_⟩
  · filter_upwards [a.smooth,hu.eventually hS] with y hy hy' using hy'.1.comp _ hy
  · filter_upwards [ha,hc,ht.eventually a.normal,hr'] with t ht hc hp hk
    refine ⟨hp.1.comp _ hc,hp.2.1,?_,?_⟩
    · rw [ht.1]; exact hp.2.2.1.smul ht.2.1
    · simp only [Function.comp_apply,hp.2.2.2,hk]
  · filter_upwards [a.match_edge,hu.eventually hl] with y hy hy'
    intro h; simp only [Function.comp_apply,hy',hy h]
  · filter_upwards [ha] with t ht
    rw [ht.1,norm_smul,Real.norm_of_nonneg ht.2.1.le,mul_comm]
    exact ht.2.2

end Steklov.Plane
