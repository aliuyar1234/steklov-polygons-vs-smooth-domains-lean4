module

public import Steklov.Closed
public import Steklov.Frames
public import Steklov.Rational
import Mathlib.Analysis.Convex.Topology

/-! The reduction for subsets of the complex plane. Data in a collar
refer to unminimized extensions, with no estimates or spectral inputs. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Real Module Collar
open scoped Topology RealInnerProductSpace ContDiff

variable {Ω Q U : Set ℂ}

def Extensions (a : Dial Ω) (h : ℝ) (F : ℝ → ℝ → Frame) :=
  ∀ (j : ℕ) (u b : ℝ → ℝ), u 0 = 1 → u h = 0 → Continuous b →
  (∀ t, HasDerivAt u (-b t) t) → ∃ x y : Field Ω,
    (x,a.d • a.axis (0,j)) ∈ pairs Ω ∧ (y,a.d • a.axis (1,j)) ∈ pairs Ω ∧
    π * (‖x‖^2 + ‖y‖^2) = ∫ t in Ioo 0 h, ∫ s in circle,
      density (F s t) (((j:ℝ)+1)*u t) (b t)

lemma Extensions.trial {a : Dial Ω} {h : ℝ} {F : ℝ → ℝ → Frame} (he : Extensions a h F) :
    Trial a.v h F := by
  intro j u b h₀ h₁ hc hd
  obtain ⟨x,y,hx,hy,he⟩ := he j u b h₀ h₁ hc hd
  exact (mul_le_mul_of_nonneg_left (add_le_add (a.least _ hx) (a.least _ hy)) pi_pos.le).trans_eq he

def Straight (a : Dial Ω) := Nonempty (Wedge Ω a.γ) ∧
  ∃ V A h F, Strips V A h F ∧ Extensions a h F

def Regular (a : Dial Ω) := ∃ γ : ℝ → ℂ, (∀ s, a.γ s = (a.d^2) • γ s) ∧
  ContDiff ℝ ∞ γ ∧ (∀ s, ‖deriv γ s‖ = 1) ∧
  ∀ᶠ h in 𝓝[>] (0:ℝ), Extensions a h (jet γ)

lemma Straight.estimate {a : Dial Ω} (p : Straight a) : PairEstimate a.v 0 := by
  obtain ⟨V,A,h,F,hf,he⟩ := p.2
  exact Collar.polygon hf he.trial

lemma Regular.estimate {a : Dial Ω} (p : Regular a) : PairEstimate a.v 9 := by
  obtain ⟨γ,_,hg,hu,he⟩ := p
  exact Collar.smooth hg hu (he.mono fun _ h => h.trial)

lemma Clock.estimate (a : Clock Ω) {q : ℕ} (h : PairEstimate a.v q) :
    a.boundary.modes.PairBound q := by
  have hl (i : Mode) : ‖a.boundary.modes.v i‖^2 ≤ ‖a.v i‖^2 := by
    apply a.G.minimum (x := a.boundary.lift i) _ (a.trace_v i)
    have ht := a.G.pair (a.boundary.lift i)
    rw [a.boundary.value] at ht
    change ((a.boundary.lift i : Field Ω), a.d • (a.basis i : Data Ω)) ∈ pairs Ω at ht
    rw [a.basis_eq] at ht
    exact ht
  obtain ⟨C,hc,hC⟩ := h
  exact ⟨C,hc,fun j => (add_le_add (hl _) (hl _)).trans (hC j)⟩

theorem smooth_determinant {a : Clock Ω} (h : Regular a.toDial) {σ : ℕ → ℝ}
    (S : TraceSystem a.boundary.modes σ) : Paired σ ∧ deriv (relativeZeta σ) 0 = 0 := by
  have hb := a.estimate h.estimate
  have he : Paired σ := S.fourth_order a.boundary.full hb
  exact ⟨he,he.det_relative S.pos (S.product_of_excess a.boundary.full hb.smooth_sum)⟩

lemma Polygon.domain {q : ℕ} (p : Polygon q Q) : IsOpen Q ∧ Bornology.IsBounded Q := by
  obtain ⟨_,V,_,rfl,_⟩ := p
  exact ⟨isOpen_interior,(V.finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset⟩

/-- A single genuine supporting corner suffices. Both eigenspaces are
defined by the Euclidean all-tests problem, with no scale factor. -/
theorem separation (a : Clock Q) (b : Clock U) (ho : IsOpen Q) (hb : Bornology.IsBounded Q)
    (ha : Straight a.toDial) (hc : Regular b.toDial) : Different Q U := by
  have h := a.estimate ha.estimate
  have k := b.estimate hc.estimate
  obtain ⟨σ,_,⟨S⟩⟩ := a.boundary.ordered h
  obtain ⟨τ,_,⟨T⟩⟩ := b.boundary.ordered k
  obtain ⟨w⟩ := ha.1
  by_contra he
  have heq (t : ℝ) (ht : 0 < t) : finrank ℝ (weak a.G.pairs t) = finrank ℝ (weak b.G.pairs t) := by
    have hd := TraceGraph.divergent (S.weyl_of_excess a.boundary.full h.rough_sum) a.G
    have hd' := TraceGraph.divergent (T.weyl_of_excess b.boundary.full k.rough_sum) b.G
    exact of_not_not fun hn => he ⟨t,ht,(TraceGraph.multiplicity S ht hd).1,
      (TraceGraph.multiplicity T ht hd').1,hn⟩
  have hσ := (TraceGraph.normalized_eq S T h k heq).2
  apply w.obstruction (a := a) ho hb S
  have hr : ratio σ = ratio τ := by ext; simp only [ratio,hσ]
  rw [hr]
  exact T.product_of_excess b.boundary.full k.smooth_sum

end Steklov.Plane
