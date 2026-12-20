module

public import Steklov.Supports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! A side direction is unique once its orientation is fixed. A short
step along it leaves a straight germ on both sides of the new point. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology

variable {Ω : Set ℂ} {q : ℕ} {x y d u v : ℂ} {k : ℝ}

lemma Polygon.vertex (p : Polygon q Ω) (hq : 3 ≤ q) :
    ∃ x ∈ frontier Ω, x ∈ (closure Ω).extremePoints ℝ := by
  obtain ⟨V,hV,_,he,_⟩ := p.hull
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hx' : x ∈ (closure Ω).extremePoints ℝ := by rw [he]; exact hx
  refine ⟨x,?_,hx'⟩
  rw [p.convex.mem_extremePoints_iff_forall_add_sub] at hx'
  rw [p.domain.1.frontier_eq]; refine ⟨hx'.1,fun h => ?_⟩
  have ht : Tendsto (fun t : ℝ => x+t) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have hu : Tendsto (fun t : ℝ => x-t) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x-t) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t,hh,hh',ht'⟩ := ((ht.eventually (p.domain.1.mem_nhds h)).and
    ((hu.eventually (p.domain.1.mem_nhds h)).and self_mem_nhdsWithin)).exists
  exact ofReal_ne_zero.mpr (show 0 < t from ht').ne'
    (hx'.2 _ (subset_closure hh) (subset_closure hh'))

lemma unit_ne {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

namespace Side

lemma positive (h : Side Ω x k d) (p : Polygon q Ω) (hk : k ≠ 0) (hy : y ∈ Ω) :
    0 < orient k d (y-x) := strict_side p.domain.1 hk (unit_ne h.unit)
      (fun z hz => h.support z (subset_closure hz)) hy

lemma base (h : Side Ω x k d) (p : Polygon q Ω) (hk : k ≠ 0) : x ∈ frontier Ω := by
  rw [p.domain.1.frontier_eq]
  refine ⟨by simpa using h.travel.self_of_nhds le_rfl,fun hx => ?_⟩
  have := h.positive p hk hx
  simp [orient] at this

lemma on_ray (h : Side Ω x k d) (ht : Travel Ω x v) : 0 ≤ orient k d v := by
  obtain ⟨t,ht,hp⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  change 0 < t at hp
  have := h.support _ (ht hp.le)
  rw [add_sub_cancel_left,scale_right] at this
  exact nonneg_of_mul_nonneg_right this hp

lemma unique (hu : Side Ω x k u) (hv : Side Ω x k v) (p : Polygon q Ω) (hk : k ≠ 0) : u = v := by
  obtain ⟨y,hy⟩ := p.1
  have hz := hv.on_ray hu.travel
  rw [flip,neg_nonneg] at hz
  have he := resolve k u (y-x) v
  rw [hz.antisymm (hu.on_ray hv.travel),zero_smul,add_zero] at he
  have ha := hu.positive p hk hy
  have hb := hv.positive p hk hy
  have hn := congrArg norm he
  rw [norm_smul,norm_smul,hu.unit,hv.unit,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le,mul_one,mul_one] at hn
  rw [← hn] at he
  exact (smul_right_inj ha.ne').mp he.symm

lemma midway (h : Side Ω x k d) : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
    Side Ω (x+s • d) k d ∧ Side Ω (x+s • d) (-k) (-d) := by
  filter_upwards [h.travel.eventually_nhds] with s hs
  intro hp
  have ht := hs.and (lt_mem_nhds hp)
  have he (z : ℂ) : orient k d (z-(x+s • d)) = orient k d (z-x) := by
    simp only [orient,sub_re,sub_im,add_re,add_im,smul_re,smul_im,smul_eq_mul]; ring
  refine ⟨⟨h.unit,?_,fun z hz => (he z).ge.trans' (h.support z hz)⟩,
    ⟨(norm_neg _).trans h.unit,?_,?_⟩⟩
  · have hc : Tendsto (fun t => s+t) (𝓝 0) (𝓝 s) := by
      simpa using (show Continuous (fun t => s+t) by fun_prop).tendsto 0
    filter_upwards [hc.eventually ht] with t hy
    intro _; rw [add_assoc,← add_smul]; exact hy.1 hy.2.le
  · have hc : Tendsto (fun t => s-t) (𝓝 0) (𝓝 s) := by
      simpa using (show Continuous (fun t => s-t) by fun_prop).tendsto 0
    filter_upwards [hc.eventually ht] with t hy
    intro _; rw [add_assoc,smul_neg,← sub_eq_add_neg,← sub_smul]; exact hy.1 hy.2.le
  · intro z hz
    rw [show ∀ w, orient (-k) (-d) w = orient k d w from fun w => by simp [orient]; ring,he]
    exact h.support _ hz

lemma spans (hu : Side Ω x 1 u) (hv : Side Ω x (-1) v) (p : Polygon q Ω) :
    ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ 0 < orient 1 u (z-x) ∧ 0 < orient (-1) v (z-x) := by
  obtain ⟨y,hy⟩ := p.1
  have ha := sweep p hy hu.travel (hu.positive p one_ne_zero hy)
  have hb := sweep p hy hv.travel (hv.positive p (by norm_num) hy)
  filter_upwards [ha,hb] with z ha hb
  refine ⟨fun hz => ⟨hu.positive p one_ne_zero hz,hv.positive p (by norm_num) hz⟩,fun h => ?_⟩
  rcases le_total 0 (orient 1 (z-x) (y-x)) with he|he
  · exact ha he h.1
  · exact hb (by simpa [orient] using he) h.2

end Side

end Steklov.Plane
