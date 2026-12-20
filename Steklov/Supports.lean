module

public import Steklov.Tour
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Oriented support at *any* point of the frontier of a finite hull.
Fix an interior point y. On each side of xy take the outermost vertex
direction. Small triangles with apex y give both support and local fill. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology

variable {Ω : Set ℂ} {q : ℕ} {x y d u v : ℂ} {k : ℝ}

lemma Polygon.hull (p : Polygon q Ω) : ∃ V : Finset ℂ, V.card = q ∧
    closure Ω = convexHull ℝ (V : Set ℂ) ∧ (closure Ω).extremePoints ℝ = V ∧
    interior (closure Ω) = Ω := by
  obtain ⟨hne,V,hV,rfl,he⟩ := p
  have hc := (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne
  rw [(V.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at hc
  exact ⟨V,hV,hc,by rw [hc,he],by rw [hc]⟩

lemma Polygon.solid (p : Polygon q Ω) : interior (closure Ω) = Ω := by
  obtain ⟨_,_,_,_,h⟩ := p.hull; exact h

lemma Polygon.convex (p : Polygon q Ω) : Convex ℝ (closure Ω) := by
  obtain ⟨_,_,h,_⟩ := p.hull; rw [h]; exact convex_convexHull _ _

lemma Polygon.connected (p : Polygon q Ω) : IsPreconnected (frontier Ω) := by
  have h := p.convex.interior
  rw [p.solid] at h
  obtain ⟨e,_,_,he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h
    (by rw [p.domain.1.interior_eq]; exact p.1) p.domain.2
  have hc := isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 1
  rw [← he] at hc
  simpa [image_image,Function.comp_def] using hc.image e.symm e.symm.continuous.continuousOn

def orient (k : ℝ) (u v : ℂ) := k * (u.re * v.im - u.im * v.re)

lemma flip (k : ℝ) (u v : ℂ) : orient k v u = -orient k u v := by unfold orient; ring

lemma scale_left (k t : ℝ) (u v : ℂ) : orient k (t • u) v = t * orient k u v := by
  simp only [orient,smul_re,smul_im,smul_eq_mul]; ring

lemma scale_right (k t : ℝ) (u v : ℂ) : orient k u (t • v) = t * orient k u v := by
  simp only [orient,smul_re,smul_im,smul_eq_mul]; ring

lemma resolve (k : ℝ) (d w u : ℂ) :
    orient k d w • u = orient k u w • d + orient k d u • w := by
  apply Complex.ext <;> simp only [orient,smul_re,smul_im,smul_eq_mul,add_re,add_im] <;> ring

lemma half_plane (k : ℝ) (x d : ℂ) : Convex ℝ {z | 0 ≤ orient k d (z-x)} := by
  intro u hu v hv a b ha hb hab
  change 0 ≤ orient k d (a • u + b • v - x)
  have he : a • u + b • v - x = a • (u-x) + b • (v-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rw [he,show ∀ u v, orient k d (u+v) = orient k d u + orient k d v from
    fun u v => by simp only [orient,add_re,add_im]; ring,scale_right,scale_right]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

lemma strict_side (ho : IsOpen Ω) (hk : k ≠ 0) (hd : d ≠ 0)
    (h : ∀ z ∈ Ω, 0 ≤ orient k d (z-x)) (hy : y ∈ Ω) : 0 < orient k d (y-x) := by
  have ht : Tendsto (fun t : ℝ => y - t • (k • (I*d))) (𝓝[>] 0) (𝓝 y) := by
    simpa using (show Continuous (fun t : ℝ => y - t • (k • (I*d))) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t,hy',ht'⟩ := ((ht.eventually (ho.mem_nhds hy)).and self_mem_nhdsWithin).exists
  have hz := h _ hy'
  have he : orient k d (y - t • (k • (I*d)) - x) = orient k d (y-x) - t*k^2*‖d‖^2 := by
    simp only [orient,sub_re,sub_im,smul_re,smul_im,smul_eq_mul,mul_re,mul_im,I_re,I_im,
      Complex.sq_norm,normSq_apply]; ring
  rw [he] at hz
  exact lt_of_lt_of_le (mul_pos (mul_pos (show 0 < t from ht') (sq_pos_of_ne_zero hk))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))) (sub_nonneg.mp hz)

def Travel (Ω : Set ℂ) (x d : ℂ) := ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → x + t • d ∈ closure Ω

lemma along (p : Polygon q Ω) (hx : x ∈ closure Ω) (hv : v ∈ closure Ω) : Travel Ω x (v-x) := by
  filter_upwards [gt_mem_nhds (one_pos : (0:ℝ) < 1)] with t ht
  intro ht'
  rw [show x + t • (v-x) = (1-t) • x + t • v by module]
  exact p.convex hx hv (sub_nonneg.mpr ht.le) ht' (by ring)

lemma sweep (p : Polygon q Ω) (hy : y ∈ Ω) (hd : Travel Ω x d) (hp : 0 < orient k d (y-x)) :
    ∀ᶠ z in 𝓝 x, 0 ≤ orient k (z-x) (y-x) → 0 < orient k d (z-x) → z ∈ Ω := by
  let a (z) := orient k d (z-x) / orient k d (y-x)
  let b (z) := orient k (z-x) (y-x) / orient k d (y-x)
  have ha : Continuous a := by unfold a orient; fun_prop
  have hb : Continuous b := by unfold b orient; fun_prop
  have hz : a x = 0 := by simp [a,orient]
  have hz' : b x = 0 := by simp [b,orient]
  have ht : Tendsto (fun z => b z / (1-a z)) (𝓝 x) (𝓝 0) := by
    have h := (hb.tendsto x).div (tendsto_const_nhds.sub (ha.tendsto x))
      (show (1:ℝ)-a x ≠ 0 by simp [hz])
    rw [hz',zero_div] at h; exact h
  filter_upwards [(ha.tendsto x).eventually (gt_mem_nhds (show a x < 1 by simp [hz])),
    ht.eventually hd] with z ha' hb'
  intro h₁ h₂
  have hl := sub_pos.mpr ha'
  have hc := hb' (div_nonneg (show 0 ≤ b z from div_nonneg h₁ hp.le) hl.le)
  have hi := p.convex.combo_self_interior_mem_interior hc (show y ∈ interior (closure Ω) by
    rw [p.solid]; exact hy) hl.le (show 0 < a z from div_pos h₂ hp) (by ring)
  have he : z-x = b z • d + a z • (y-x) := by
    rw [show b z • d + a z • (y-x) = (orient k d (y-x))⁻¹ •
      (orient k (z-x) (y-x) • d + orient k d (z-x) • (y-x)) by
        simp only [a,b,smul_add,smul_smul,div_eq_inv_mul],← resolve,inv_smul_smul₀ hp.ne']
  rw [p.solid,smul_add,smul_smul,mul_div_cancel₀ _ hl.ne',
    show (1-a z) • x + b z • d + a z • y = x + (b z • d + a z • (y-x)) by module,
    ← he,add_sub_cancel] at hi
  exact hi

private lemma other_half (p : Polygon q Ω) (hx : x ∈ frontier Ω) (hy : y ∈ Ω)
    (hd : Travel Ω x d) (hp : 0 < orient k d (y-x)) (hu : u ∈ closure Ω)
    (hh : orient k (u-x) (y-x) ≤ 0) : 0 ≤ orient k d (u-x) := by
  by_contra! hn
  have ht : Tendsto (fun t : ℝ => x + (-t) • (u-x)) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + (-t) • (u-x)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t,hh',ht'⟩ := ((ht.eventually (sweep p hy hd hp)).and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  rw [add_sub_cancel_left,scale_left,scale_right] at hh'
  have hs := hh' (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht'.le) hh)
    (mul_pos_of_neg_of_neg (neg_neg_of_pos ht') hn)
  have hc : 0 < (1+t)⁻¹ := by positivity
  have h := p.convex.combo_interior_self_mem_interior
    (show x + (-t) • (u-x) ∈ interior (closure Ω) by rwa [p.solid]) hu hc
    (mul_nonneg hc.le ht'.le) (by field_simp)
  rw [p.solid,mul_smul,← smul_add,show x + (-t) • (u-x) + t • u = (1+t) • x by module,
    inv_smul_smul₀ (by positivity)] at h
  rw [p.domain.1.frontier_eq] at hx
  exact hx.2 h

structure Side (Ω : Set ℂ) (x : ℂ) (k : ℝ) (d : ℂ) : Prop where
  unit : ‖d‖ = 1
  travel : Travel Ω x d
  support : ∀ z ∈ closure Ω, 0 ≤ orient k d (z-x)

theorem Polygon.side (p : Polygon q Ω) (hx : x ∈ frontier Ω) (hk : k ≠ 0) :
    ∃ d, Side Ω x k d := by
  obtain ⟨y,hy⟩ := p.1
  have hn : y-x ≠ 0 := sub_ne_zero.mpr fun he => by
    rw [p.domain.1.frontier_eq] at hx; exact hx.2 (he ▸ hy)
  obtain ⟨V,_,he,_⟩ := p.hull
  let W := {z ∈ (V:Set ℂ) | 0 < orient k (z-x) (y-x)}
  have hw : W.Finite := V.finite_toSet.subset (fun _ h => h.1)
  have hne : W.Nonempty := by
    by_contra h
    have hs : closure Ω ⊆ {z | 0 ≤ orient k (y-x) (z-x)} := by
      rw [he]; apply convexHull_min _ (half_plane _ _ _)
      intro z hz
      change 0 ≤ orient k (y-x) (z-x)
      rw [flip,neg_nonneg]
      exact le_of_not_gt fun hp => h ⟨z,hz,hp⟩
    have hb := strict_side (x := x) p.domain.1 hk hn (fun z hz => hs (subset_closure hz)) hy
    simp [orient,mul_comm] at hb
  obtain ⟨e,he₀,he'⟩ := hne
  obtain ⟨z,⟨hz,hz'⟩,hl⟩ := hw.isCompact.exists_isMinOn ⟨e,he₀,he'⟩ (hw.continuousOn
    (fun z => orient k (e-x) (z-x) / orient k (z-x) (y-x)))
  have ht := along p (frontier_subset_closure hx) (show z ∈ closure Ω by
    rw [he]; exact subset_convexHull ℝ _ hz)
  have hp : 0 < ‖z-x‖ := norm_pos_iff.mpr fun h => by simp [h,orient] at hz'
  refine ⟨‖z-x‖⁻¹ • (z-x),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · have hc : Tendsto (fun t : ℝ => t*‖z-x‖⁻¹) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t*‖z-x‖⁻¹) by fun_prop).tendsto 0
    filter_upwards [hc.eventually ht] with t ha
    intro h; rw [smul_smul]; exact ha (mul_nonneg h (by positivity))
  · intro w hw
    rw [scale_left]
    apply mul_nonneg (by positivity)
    change w ∈ {u | 0 ≤ orient k (z-x) (u-x)}
    rw [he] at hw
    refine convexHull_min ?_ (half_plane _ _ _) hw
    intro u hu
    change 0 ≤ orient k (z-x) (u-x)
    rcases le_or_gt (orient k (u-x) (y-x)) 0 with h|h
    · exact other_half p hx hy ht hz' (by rw [he]; exact subset_convexHull ℝ _ hu) h
    have hb := (div_le_div_iff₀ hz' h).mp (hl (show u ∈ W from ⟨hu,h⟩))
    apply nonneg_of_mul_nonneg_right _ he'
    have hi : orient k (e-x) (y-x) * orient k (z-x) (u-x) =
        orient k (e-x) (u-x) * orient k (z-x) (y-x) - orient k (e-x) (z-x) * orient k (u-x) (y-x) := by
      unfold orient; ring
    rw [hi]; exact sub_nonneg.mpr hb

end Steklov.Plane
