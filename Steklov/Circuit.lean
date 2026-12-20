module

public import Steklov.Walking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! First return and normalization. A recurrent point of the walk lies
in the middle of an open arc. Two sufficiently late visits traverse its
center, so there is an exact positive return, not just recurrence. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Metric Real Pole MeasureTheory
open scoped Topology

variable {B : Set ℂ} {P : Walk → Prop} {f g : Walk}

namespace Atlas

variable (a : Atlas B P) (hf : ∀ s, P (slide f s))

include a hf

lemma shift_eq (hg : ∀ s, P (slide g s)) {s t} (he : f s = g t) (u : ℝ) : f (u+s) = g (u+t) :=
  a.match_on (f := slide f s) (g := slide g t) isOpen_univ isPreconnected_univ
    (fun _ _ => by rw [slide_slide]; apply hf) (fun _ _ => by rw [slide_slide]; apply hg)
    (mem_univ 0) (by simpa [slide] using he) (mem_univ u)

lemma open_arc (U : Set ℝ) (hU : U ∈ 𝓝 (0:ℝ)) : f '' U ∈ 𝓝[B] (f 0) := by
  obtain ⟨g,he,hg,_,hc⟩ := a.charts _ (a.lands (hf 0))
  have h := a.unique (by simpa using hg.self_of_nhds : P g) (by simpa using hf 0 : P f) he
  refine mem_of_superset (hc _ (inter_mem hU h)) ?_
  rintro _ ⟨s,hs,rfl⟩; exact ⟨s,hs.1,hs.2.symm⟩

lemma onto (hc : IsPreconnected B) : range f = B := by
  let U (V : Set ℂ) := {x | V ∈ 𝓝[B] x}
  have hu (V) : IsOpen (U V) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [(eventually_nhdsWithin_iff.mp (show ∀ᶠ y in 𝓝[B] x, y ∈ V from hx)).eventually_nhds]
      with y hy using eventually_nhdsWithin_iff.mpr hy
  have hi : range f ⊆ U (range f) := by
    rintro _ ⟨s,rfl⟩
    have h := a.open_arc (f := slide f s) (fun t => by rw [slide_slide]; apply hf) univ univ_mem
    rw [show slide f s 0 = f s by simp [slide]] at h
    exact mem_of_superset h (by rintro _ ⟨t,_,rfl⟩; exact ⟨t+s,rfl⟩)
  have he {x} (hx : x ∈ B) (h : x ∉ range f) : x ∈ U (range f)ᶜ := by
    obtain ⟨g,hg,hg'⟩ := a.follow hx
    have ha := a.open_arc hg' univ univ_mem
    rw [hg] at ha
    refine mem_of_superset ha ?_
    rintro _ ⟨t,_,rfl⟩ ⟨s,hs⟩
    exact h ⟨-t+s,by simpa [hg] using a.shift_eq hf hg' hs (-t)⟩
  refine Subset.antisymm (range_subset_iff.mpr fun s => a.lands (hf s)) fun x hx => ?_
  by_contra hn
  obtain ⟨y,hy,h₁,h₂⟩ := hc _ _ (hu (range f)) (hu (range f)ᶜ)
    (fun y hy => (em (y ∈ range f)).imp (fun h => hi h) (he hy))
    ⟨f 0,a.lands (hf _),hi ⟨_,rfl⟩⟩ ⟨x,hx,he hx hn⟩
  exact (show y ∉ range f from mem_of_mem_nhdsWithin hy h₂) (mem_of_mem_nhdsWithin hy h₁)

private lemma returns : ∃ t > (0:ℝ), f t = f 0 := by
  obtain ⟨x,hx,u,hu,ht⟩ := a.compact.tendsto_subseq (x := fun n : ℕ => f n)
    (fun _ => a.lands (hf _))
  obtain ⟨g,hg,hp⟩ := a.follow hx
  have hv := a.open_arc hp _ (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) one_pos)
  rw [hg] at hv
  have hT := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun n => a.lands (hf (u n)))⟩
  have he : ∀ᶠ n in atTop, ∃ t : ℝ, (u n:ℝ)-1 < t ∧ t < u n+1 ∧ f t = x := by
    filter_upwards [hT.eventually hv] with n hn
    obtain ⟨s,hs,he⟩ := hn
    refine ⟨-s+u n,by linarith [hs.2],by linarith [hs.1],?_⟩
    simpa [hg] using a.shift_eq hf hp he.symm (-s)
  obtain ⟨n,s,_,_,hs⟩ := he.exists
  obtain ⟨m,⟨t,hm,_,ht⟩,ht'⟩ := (he.and ((tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop).eventually
    (eventually_gt_atTop (s+1)))).exists
  change s+1 < (u m : ℝ) at ht'
  refine ⟨t-s,by linarith,?_⟩
  simpa [sub_eq_add_neg,add_comm] using a.shift_eq hf hf (ht.trans hs.symm) (-s)

theorem first_return : ∃ L > (0:ℝ), Function.Periodic f L ∧
    ∀ s t, s < t → t < s+L → f s ≠ f t := by
  obtain ⟨g,he,hg,hu,_⟩ := a.charts _ (a.lands (hf 0))
  have ha := a.unique (by simpa using hg.self_of_nhds : P g) (by simpa using hf 0 : P f) he
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (ha.and hu)
  have hbound (t : ℝ) (ht : 0 < t) (hr : f t = f 0) : δ ≤ t := by
    by_contra! h
    have h' := hh (show t ∈ ball (0:ℝ) δ by simpa [Real.dist_eq,abs_of_pos ht] using h)
    exact ht.ne' (h'.2 (h'.1.trans hr))
  obtain ⟨r,hr,hr'⟩ := a.returns hf
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => a.continuous (hf t))
  have hk := (isCompact_Icc (a := δ) (b := r)).inter_right (isClosed_eq hc (continuous_const (y := f 0)))
  obtain ⟨L,⟨⟨hL,hL'⟩,he⟩,hmin⟩ := hk.exists_isLeast ⟨r,⟨hbound r hr hr',le_rfl⟩,hr'⟩
  refine ⟨L,hδ.trans_le hL,fun t => by simpa using a.shift_eq hf hf he t,?_⟩
  intro s t hst ht heq
  have hret : f (t-s) = f 0 := by
    simpa [sub_eq_add_neg,add_comm] using a.shift_eq hf hf heq.symm (-s)
  exact (show t-s < L by linarith).not_ge (hmin ⟨⟨hbound _ (sub_pos.mpr hst) hret,by linarith⟩,hret⟩)

end Atlas

end Steklov.Plane
