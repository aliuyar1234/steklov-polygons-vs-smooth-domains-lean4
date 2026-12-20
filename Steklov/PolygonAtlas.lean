module

public import Steklov.Bisector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! From two supporting sides at each point to a single simple periodic
traversal of the whole frontier, starting at a genuine corner. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology

variable {Ω : Set ℂ} {q : ℕ} {x u v : ℂ}

def elbow (x u v : ℂ) (t : ℝ) := x + if 0 ≤ t then t • u else (-t) • v

@[simp] lemma elbow_zero (x u v : ℂ) : elbow x u v 0 = x := by simp [elbow]

lemma elbow_cont (x u v : ℂ) : Continuous (elbow x u v) :=
  continuous_const.add (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_const continuous_id' (by intro t h; simp [← h]))

lemma elbow_line {c : Fan Ω x} (hu : c.b*u = c.lower) (hv : c.b*v = c.upper) (s : ℝ) :
    c.b * (elbow x u v s - x) = c.line s := by
  rw [elbow,add_sub_cancel_left]
  split_ifs with h
  · rw [mul_smul_comm,hu,c.on_right h]
  · rw [mul_smul_comm,hv,c.on_left (le_of_not_ge h)]

def PolygonArc (Ω : Set ℂ) (f : Walk) := ∃ u v, Side Ω (f 0) 1 u ∧ Side Ω (f 0) (-1) v ∧
  f =ᶠ[𝓝 0] elbow (f 0) u v

private lemma translates (hu : Side Ω x 1 u) (hv : Side Ω x (-1) v) :
    ∀ᶠ s in 𝓝 (0:ℝ), PolygonArc Ω (slide (elbow x u v) s) := by
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [hu.midway,hn.eventually hv.midway] with s ha hb
  rcases lt_trichotomy 0 s with h|h|h
  · have he : slide (elbow x u v) s 0 = x + s • u := by simp [slide,elbow,h.le]
    refine ⟨u,-u,he.symm ▸ (ha h).1,he.symm ▸ (ha h).2,?_⟩
    rw [he]
    filter_upwards [lt_mem_nhds (neg_neg_of_pos h)] with t ht
    simp only [slide,elbow,ite_eq_left (by linarith : 0 ≤ t+s)]
    split_ifs <;> module
  · subst s; rw [slide_zero]; unfold PolygonArc; rw [elbow_zero]
    exact ⟨u,v,hu,hv,EventuallyEq.rfl⟩
  · have he : slide (elbow x u v) s 0 = x + (-s) • v := by simp [slide,elbow,h.not_ge]
    obtain ⟨h₁,h₂⟩ := hb (neg_pos.mpr h)
    rw [neg_neg] at h₂
    refine ⟨-v,v,he.symm ▸ h₂,he.symm ▸ h₁,?_⟩
    rw [he]
    filter_upwards [gt_mem_nhds (neg_pos.mpr h)] with t ht
    simp only [slide,elbow,ite_eq_right (by linarith : ¬ 0 ≤ t+s)]
    split_ifs <;> module

theorem Polygon.atlas (p : Polygon q Ω) : Atlas (frontier Ω) (PolygonArc Ω) := by
  refine ⟨p.domain.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,
    ?_,?_,?_,?_,?_⟩
  · rintro f ⟨_,_,h,_⟩; exact h.base p one_ne_zero
  · rintro f ⟨u,v,_,_,he⟩; exact (elbow_cont _ _ _).continuousAt.congr he.symm
  · rintro f g ⟨u,v,hu,hv,h⟩ he
    unfold PolygonArc; rw [he.eq_of_nhds]; exact ⟨u,v,hu,hv,he.trans h⟩
  · rintro f g ⟨u,v,hu,hv,h⟩ ⟨u',v',hu',hv',h'⟩ he
    rw [he] at hu hv h
    rw [hu.unique hu' p one_ne_zero,hv.unique hv' p (by norm_num)] at h
    exact h.trans h'.symm
  intro x hx
  obtain ⟨u,hu⟩ := p.side hx one_ne_zero
  obtain ⟨v,hv⟩ := p.side hx (show (-1:ℝ) ≠ 0 by norm_num)
  obtain ⟨c,h₁,h₂⟩ := hu.fan hv p
  refine ⟨elbow x u v,elbow_zero _ _ _,translates hu hv,?_,?_⟩
  · refine .of_forall fun t he => ?_
    have h := elbow_line h₁ h₂ t
    rw [he,sub_self,mul_zero] at h
    have hi : 0 = -(c.m*t) := congrArg im h
    exact (mul_eq_zero.mp (neg_eq_zero.mp hi.symm)).resolve_left c.hm.ne'
  intro J hJ
  have ht : Tendsto (fun z => -(c.b*(z-x)).im / c.m) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun z => -(c.b*(z-x)).im / c.m) by fun_prop).tendsto x
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ht hJ,c.inside] with z hz he
  intro hz'
  rw [p.domain.1.frontier_eq] at hz'
  have hh := (c.support z hz'.1).antisymm (not_lt.mp (he.not.mp hz'.2))
  refine ⟨_,hz,(sub_left_inj (a := x)).mp (mul_left_cancel₀ (unit_ne c.norm) ?_)⟩
  rw [elbow_line h₁ h₂]; exact c.read hh

theorem Polygon.tour (p : Polygon q Ω) (hq : 3 ≤ q) :
    ∃ l : Tour Ω (PolygonArc Ω), l.γ 0 ∈ (closure Ω).extremePoints ℝ := by
  obtain ⟨x,hx,hv⟩ := p.vertex hq
  obtain ⟨l,hl⟩ := p.atlas.tour hx fun _ _ h => p.atlas.onto h p.connected
  exact ⟨l,hl.symm ▸ hv⟩

end Steklov.Plane
