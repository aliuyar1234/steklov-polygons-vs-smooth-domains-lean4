module

public import Steklov.PolygonAtlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polygonal loops in the same clock as the spectral argument. A compactness
argument gives the global lower bound needed for the rational test functions. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Pole Complex MeasureTheory
open scoped Topology Real ComplexConjugate

variable {Ω : Set ℂ} {q : ℕ} {l : Loop Ω}

structure Corners (l : Loop Ω) where
  c : ∀ s, Fan Ω (l.γ s)
  germ : ∀ s, ∀ᶠ t in 𝓝 s, (c s).b * (l.γ t-l.γ s) = (l.d^2) • (c s).line (t-s)
  periodic : Function.Periodic l.γ (2*π)
  V : Finset ℝ
  flat : ∀ s ∈ period, s ∉ V → (c s).r = 0
  sharp : 0 < (c 0).r

private lemma Tour.germ (a : Tour Ω (PolygonArc Ω)) (p : Polygon q Ω) (s) :
    ∃ c : Fan Ω (a.γ s), ∀ᶠ t in 𝓝 s, c.b * (a.γ t-a.γ s) = (a.d^2) • c.line (t-s) := by
  obtain ⟨f,⟨u,v,hu,hv,h⟩,he⟩ := a.arcs s
  have hz : a.γ s = f 0 := by simpa using he 0
  rw [hz]
  obtain ⟨c,h₁,h₂⟩ := hu.fan hv p
  have ht : Tendsto (fun t => a.d^2*(t-s)) (𝓝 s) (𝓝 0) := by
    simpa using (show Continuous (fun t => a.d^2*(t-s)) by fun_prop).tendsto s
  refine ⟨c,?_⟩
  filter_upwards [ht.eventually h] with t h'
  rw [show a.γ t = f (a.d^2*(t-s)) by simpa using he (t-s),h',elbow_line h₁ h₂]
  apply Complex.ext <;> simp only [Bend.line,smul_re,smul_im,smul_eq_mul,abs_mul,
    abs_of_nonneg (sq_nonneg a.d)] <;> ring

private lemma straight_motion {f : Walk} {s d : ℝ} (c : Fan Ω (f s))
    (he : ∀ᶠ t in 𝓝 s, c.b * (f t-f s) = (d^2) • c.line (t-s)) :
    ∃ v, ‖v‖ = d^2 ∧ HasDerivWithinAt f v (Ici s) s ∧ (c.r = 0 → HasDerivAt f v s) := by
  let v := (d^2) • c.lower / c.b
  have hn : ‖v‖ = d^2 := by simp [v,c.unit,c.norm]
  have h : ∀ᶠ t in 𝓝 s, (s ≤ t ∨ c.r = 0) → f t = f s + (t-s) • v := by
    filter_upwards [he] with t ht
    intro h
    have hl : c.line (t-s) = (t-s) • c.lower := by
      rcases h with h|h
      · exact c.on_right (sub_nonneg.mpr h)
      · apply Complex.ext <;> simp [Bend.line,Bend.lower,h,mul_comm]
    apply (sub_left_inj (a := f s)).mp
    apply mul_left_cancel₀ (unit_ne c.norm)
    rw [ht,hl,add_sub_cancel_left,mul_smul_comm,show c.b*v = _ from
      mul_div_cancel₀ _ (unit_ne c.norm),smul_comm]
  have hder : HasDerivAt (fun t => f s + (t-s) • v) v s := by
    simpa only [one_smul] using (((hasDerivAt_id' s).sub_const s).smul_const v).const_add (f s)
  exact ⟨v,hn,hder.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (eventually_nhdsWithin_iff.mpr (h.mono fun _ hh hs => hh (.inl hs))) (self_mem_Ici),
    fun hr => hder.congr_of_eventuallyEq (h.mono fun _ hh => hh (.inr hr))⟩

theorem Polygon.corners (p : Polygon q Ω) (hq : 3 ≤ q) : ∃ l : Loop Ω, Nonempty (Corners l) := by
  obtain ⟨a,ha⟩ := p.tour hq
  choose c he using a.germ p
  have h (s) := straight_motion (c s) (he s)
  choose v hv hd hs using h
  obtain ⟨S,_,_,hS,_⟩ := p.hull
  have hf : (Ico (-π) π ∩ a.γ ⁻¹' (S:Set ℂ)).Finite := S.finite_toSet.of_injOn (f := a.γ)
    (fun _ h => h.2) (a.simple.mono inter_subset_left)
  let V := (hf.insert π).toFinset
  have hflat (s) (hp : s ∈ period) (hn : s ∉ V) : (c s).r = 0 := by
    refine le_antisymm (not_lt.mp fun hr => hn ?_) (c s).hr
    unfold V; rw [Set.Finite.mem_toFinset]
    have hh := (c s).sharp.mp hr
    rw [hS] at hh
    exact hp.2.eq_or_lt.imp_right fun h => ⟨⟨hp.1,h⟩,hh⟩
  have h₁ (s) := (show ∃ u, HasDerivWithinAt a.γ u (Ici s) s ∧ ‖u‖ = a.d^2 from ⟨_,hd s,hv s⟩)
  have h₂ : ∀ᵐ s ∂volume.restrict period,
      HasDerivAt a.γ (deriv a.γ s) s ∧ ‖deriv a.γ s‖ = a.d^2 := by
    have hn : ∀ᵐ s ∂volume.restrict period, s ∉ V := ae_iff.mpr (by
      simpa using V.finite_toSet.measure_zero (volume.restrict period))
    filter_upwards [hn,ae_restrict_mem measurableSet_Icc] with s hn hp
    have he := hs s (hflat s hp hn)
    rw [he.deriv]; exact ⟨he,hv s⟩
  exact ⟨a.loop h₁ h₂,⟨c,he,a.periodic,V,hflat,(c 0).sharp.mpr ha⟩⟩

theorem Corners.wedge (a : Corners l) : Nonempty (Wedge Ω l.γ) := by
  let c := a.c 0
  let f (s) := c.b*(l.γ s-l.γ 0)
  have hc : Continuous f := continuous_const.mul (l.lip.continuous.sub continuous_const)
  have hd := pow_pos l.pos 2
  have hr : 0 < c.r := a.sharp
  have he : ∀ᶠ s in 𝓝 0, f s = (l.d^2) • c.line s := by simpa [f,c] using a.germ 0
  have hb : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s ∈ period, ε * |s| ≤ (f s).re := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    by_cases hz : s = 0
    · subst s
      filter_upwards [(continuous_snd.tendsto ((0:ℝ),(0:ℝ))).eventually he,
        (continuous_fst.tendsto ((0:ℝ),(0:ℝ))).eventually (gt_mem_nhds (mul_pos hd hr))] with z hz hp
      rw [hz,smul_re,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hp.le (abs_nonneg z.2)).trans_eq (mul_assoc _ _ _)
    have hn : l.γ s ≠ l.γ 0 := by
      intro ht
      have h₀ : (0:ℝ) ∈ Ico (-π) π := ⟨(neg_neg_of_pos Real.pi_pos).le,Real.pi_pos⟩
      rcases hs.2.eq_or_lt with rfl|hh
      · exact (neg_neg_of_pos Real.pi_pos).ne (l.simple ⟨le_rfl,neg_lt_self Real.pi_pos⟩ h₀
          (l.ends.trans ht))
      · exact hz (l.simple ⟨hs.1,hh⟩ h₀ ht)
    have hpos : 0 < (f s).re := lt_of_not_ge fun h => hn (sub_eq_zero.mp
      ((mul_eq_zero.mp (c.tip hr (c.support _ (frontier_subset_closure (l.on_edge hs))) h)).resolve_left
        (unit_ne c.norm)))
    have h₁ : Continuous (fun z : ℝ × ℝ => z.1 * |z.2|) := by fun_prop
    have h₂ := continuous_re.comp (hc.comp (continuous_snd (X := ℝ)))
    exact ((h₁.continuousAt (x := (0,s))).eventually_lt h₂.continuousAt
      (show (0:ℝ)*|s| < (f s).re by simpa using hpos)).mono fun _ h => h.le
  obtain ⟨ε,⟨hε,h₁⟩,h₂⟩ := (((hb.and (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨⟨c.b,l.γ 0,c.norm,fun z hz => c.axis (c.support z hz),hc,(l.d^2) • c.lower,
    ?_,?_,?_,ε,h₂,h₁.le,hε⟩⟩
  · rw [smul_re]; exact mul_pos hd hr
  · rw [smul_im]; exact mul_neg_of_pos_of_neg hd (neg_neg_of_pos c.hm)
  filter_upwards [he] with t ht
  change f t = _
  rw [ht,ray]
  split_ifs with h
  · rw [c.on_right h.le,real_smul,real_smul,real_smul]; ring
  · have hh : conj c.lower = c.upper := by apply Complex.ext <;> simp [Bend.upper,Bend.lower]
    rw [c.on_left (le_of_not_gt h),real_smul,real_smul,real_smul,map_mul,conj_ofReal,hh]; ring

end Steklov.Plane
