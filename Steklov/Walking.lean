module

public import Steklov.Strip
import Mathlib.Tactic.Linarith

/-! Continuing local oriented unit-speed arcs without assuming a global
parametrization. The transition maps in either atlas are translations. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Metric
open scoped Topology NNReal

abbrev Walk := ℝ → ℂ

def slide (f : Walk) (s t : ℝ) := f (t+s)

@[simp] lemma slide_zero (f : Walk) : slide f 0 = f := by funext; simp [slide]

@[simp] lemma slide_slide (f : Walk) (s t : ℝ) : slide (slide f s) t = slide f (t+s) := by
  funext; simp [slide,add_assoc]

lemma slide_congr {f g : Walk} {s : ℝ} (he : f =ᶠ[𝓝 s] g) : slide f s =ᶠ[𝓝 0] slide g s := by
  have ht : Tendsto (fun t => t+s) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous (fun t => t+s) by fun_prop).tendsto 0
  exact ht.eventually he

lemma unslide {f g : Walk} {s : ℝ} (he : slide f s =ᶠ[𝓝 0] slide g s) : f =ᶠ[𝓝 s] g := by
  have ht : Tendsto (fun t => t-s) (𝓝 s) (𝓝 0) := by
    simpa using (show Continuous (fun t => t-s) by fun_prop).tendsto s
  change ∀ᶠ t in 𝓝 s, f t = g t
  simpa only [slide,sub_add_cancel] using ht.eventually he

structure Atlas (B : Set ℂ) (P : Walk → Prop) : Prop where
  compact : IsCompact B
  mem : ∀ {f}, P f → f 0 ∈ B
  cont : ∀ {f}, P f → ContinuousAt f 0
  congr : ∀ {f g}, P f → g =ᶠ[𝓝 0] f → P g
  unique : ∀ {f g}, P f → P g → f 0 = g 0 → f =ᶠ[𝓝 0] g
  charts : ∀ x ∈ B, ∃ f : Walk, f 0 = x ∧ (∀ᶠ t in 𝓝 0, P (slide f t)) ∧
    (∀ᶠ t in 𝓝 0, f t = x → t = 0) ∧ ∀ J ∈ 𝓝 (0:ℝ), f '' J ∈ 𝓝[B] x

namespace Atlas

variable {B : Set ℂ} {P : Walk → Prop} (a : Atlas B P) {I J : Set ℝ} {f g : Walk} {x : ℂ}

include a

lemma lands {t : ℝ} (hf : P (slide f t)) : f t ∈ B := by simpa [slide] using a.mem hf

lemma continuous {t : ℝ} (hf : P (slide f t)) : ContinuousAt f t := by
  have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun s => s-t) by fun_prop).tendsto t
  simpa only [Function.comp_def,slide,sub_add_cancel,zero_add,ContinuousAt] using (a.cont hf).tendsto.comp ht

lemma match_on (ho : IsOpen I) (hc : IsPreconnected I)
    (hf : ∀ t ∈ I, P (slide f t)) (hg : ∀ t ∈ I, P (slide g t))
    {s} (hs : s ∈ I) (he : f s = g s) : EqOn f g I := by
  let D := I ∩ {t | f t = g t}
  have hd : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => inter_mem (ho.mem_nhds ht.1) ?_
    exact unslide (a.unique (hf t ht.1) (hg t ht.1) (by simpa [slide] using ht.2))
  have hu : closure D ∩ I ⊆ D := by
    rintro t ⟨ht,ht'⟩
    exact ⟨ht',tendsto_nhds_unique_of_frequently_eq (a.continuous (hf t ht')).tendsto
      (a.continuous (hg t ht')).tendsto ((mem_closure_iff_frequently.mp ht).mono fun _ h => h.2)⟩
  exact fun _ ht => (hc.subset_of_closure_inter_subset hd ⟨s,hs,hs,he⟩ hu ht).2

private lemma uniform_step : ∃ δ > (0:ℝ), ∀ x ∈ B, ∃ f : Walk, f 0 = x ∧
    ∀ t ∈ Ioo (-δ) δ, P (slide f t) := by
  let R (K : ℝ≥0) := ((K:ℝ)+1)⁻¹
  let W (K : ℝ≥0) (x : ℂ) := x ∈ B → ∃ f : Walk, f 0 = x ∧
    ∀ t ∈ Ioo (-(R K)) (R K), P (slide f t)
  have hm : ∀ {K L}, K ≤ L → ∀ x, W K x → W L x := by
    intro K L h x hx hb
    obtain ⟨f,hf,hh⟩ := hx hb
    have hl : R L ≤ R K := by unfold R; gcongr
    exact ⟨f,hf,fun t ht => hh t (Ioo_subset_Ioo (neg_le_neg hl) hl ht)⟩
  obtain ⟨K,hK⟩ := uniform_bound a.compact (P := W) hm (by
    intro x hx
    obtain ⟨f,_,h,_,hcov⟩ := a.charts x hx
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨c,hc⟩ := exists_gt ((r/2)⁻¹)
    let K := c.toNNReal
    have hK : R K < r/2 := (inv_lt_comm₀ (by positivity) (by positivity)).mpr
      ((hc.trans_le (Real.le_coe_toNNReal c)).trans (lt_add_one _))
    obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (hcov _ (ball_mem_nhds _ (half_pos hr)))
    refine ⟨K,?_⟩
    filter_upwards [hU] with y hy
    intro hb
    obtain ⟨s,hs',rfl⟩ := hu ⟨hy,hb⟩
    refine ⟨slide f s,by simp [slide],fun t ht => ?_⟩
    rw [slide_slide]
    apply hs
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at hs' ⊢
    constructor <;> linarith [ht.1,ht.2])
  exact ⟨R K,by unfold R; positivity,fun x hx => (eventually_nhdsSet_iff_forall.mp hK x hx).self_of_nhds hx⟩

private def Reached (P : Walk → Prop) (x : ℂ) (s : ℝ) :=
  ∃ (I : Set ℝ) (f : Walk), IsOpen I ∧ IsPreconnected I ∧ 0 ∈ I ∧ s ∈ I ∧ f 0 = x ∧
    ∀ t ∈ I, P (slide f t)

private lemma grow (hx : x ∈ B) : ∀ t, Reached P x t := by
  classical
  obtain ⟨δ,hδ,hs⟩ := a.uniform_step
  have h (t u) (ht : Reached P x t) (hu : dist u t < δ) : Reached P x u := by
    obtain ⟨I,f,ho,hc,h₀,ht,hf,hp⟩ := ht
    obtain ⟨g,hg,hq⟩ := hs _ (a.lands (hp _ ht))
    let J := ball t δ
    have ht' : t ∈ J := mem_ball_self hδ
    have hj : IsPreconnected J := (convex_ball t δ).isPreconnected
    have hq' (s) (hs' : s ∈ J) : P (slide (slide g (-t)) s) := by
      rw [slide_slide,← sub_eq_add_neg]
      exact hq _ (abs_lt.mp (by rwa [← Real.dist_eq]))
    have he := a.match_on (ho.inter isOpen_ball) (hc.ordConnected.inter hj.ordConnected).isPreconnected
      (fun s h => hp s h.1) (fun s h => hq' s h.2) ⟨ht,ht'⟩ (by simp [slide,hg])
    let p := I.piecewise f (slide g (-t))
    refine ⟨I ∪ J,p,ho.union isOpen_ball,hc.union' ⟨t,ht,ht'⟩ hj,Or.inl h₀,Or.inr hu,
      (piecewise_eq_of_mem _ _ _ h₀).trans hf,?_⟩
    rintro s (h|h)
    · refine a.congr (hp _ h) (slide_congr ?_)
      filter_upwards [ho.mem_nhds h] with y hy using piecewise_eq_of_mem _ _ _ hy
    · refine a.congr (hq' _ h) (slide_congr ?_)
      filter_upwards [isOpen_ball.mem_nhds h] with y hy
      by_cases hy' : y ∈ I
      · exact (piecewise_eq_of_mem _ _ _ hy').trans (he ⟨hy',hy⟩)
      · exact piecewise_eq_of_notMem _ _ _ hy'
  let S := {t | Reached P x t}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht =>
    mem_of_superset (ball_mem_nhds t hδ) fun u hu => h t u ht hu
  have hc : IsClosed S := isClosed_of_closure_subset fun u hu => by
    obtain ⟨t,ht,hh⟩ := Metric.mem_closure_iff.mp hu δ hδ
    exact h t u ht hh
  obtain ⟨f,hf,hp⟩ := hs x hx
  have hz : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have he : S = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,_,f,isOpen_Ioo,isPreconnected_Ioo,hz,hz,hf,hp⟩
  exact fun t => he.ge (mem_univ t)

theorem follow (hx : x ∈ B) : ∃ f : Walk, f 0 = x ∧ ∀ s, P (slide f s) := by
  classical
  choose I p ho hc hz ht he hp using a.grow hx
  let f (t) := p t t
  have h (s) : f =ᶠ[𝓝 s] p s := by
    filter_upwards [(ho s).mem_nhds (ht s)] with t hts
    exact a.match_on ((ho t).inter (ho s)) ((hc t).ordConnected.inter (hc s).ordConnected).isPreconnected
      (fun y h => hp t y h.1) (fun y h => hp s y h.2) ⟨hz t,hz s⟩ ((he t).trans (he s).symm)
      ⟨ht t,hts⟩
  exact ⟨f,he 0,fun s => a.congr (hp s s (ht s)) (slide_congr (h s))⟩

end Atlas

end Steklov.Plane
