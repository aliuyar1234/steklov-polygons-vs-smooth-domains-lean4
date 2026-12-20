module

public import Steklov.Coordinates

/-! Separation with only boundary geometry as input. No hypothesis refers
to the weak problem, a trace, eigenfunctions, or a sequence of numbers. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Collar
open scoped ContDiff Topology

variable {Q U : Set ℂ}

def CornerCollar (Q : Set ℂ) := ∃ l : Loop Q, Nonempty (Wedge Q l.γ) ∧
  ∃ V a h F, Strips V a h F ∧ Nonempty (Tube l h F)

def SmoothCollar (U : Set ℂ) := ∃ (l : Loop U) (γ : ℝ → ℂ), (∀ s, l.γ s = (l.d^2) • γ s) ∧
  ContDiff ℝ ∞ γ ∧ (∀ s, ‖deriv γ s‖ = 1) ∧
  ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (Tube l h (jet γ))

lemma CornerCollar.clock (p : CornerCollar Q) (ho : IsOpen Q) (hb : Bornology.IsBounded Q) :
    ∃ a : Clock Q, Straight a.toDial := by
  obtain ⟨l,hw,V,d,h,F,hf,⟨c⟩⟩ := p
  obtain ⟨a,hg,_⟩ := c.dial ho hb
  have hs : Straight a := ⟨hg.symm ▸ hw,V,d,h,F,hf,c.extensions ho hb a hg⟩
  exact ⟨⟨a,a.exactness ho hb (c.stokes ho hb) hs.estimate⟩,hs⟩

lemma SmoothCollar.clock (p : SmoothCollar U) (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    ∃ a : Clock U, Regular a.toDial := by
  obtain ⟨l,γ,he,hg,hu,hc⟩ := p
  obtain ⟨_,⟨c⟩⟩ := hc.exists
  obtain ⟨a,ha,hd⟩ := c.dial ho hb
  have hs : Regular a := ⟨γ,by rw [ha,hd]; exact he,hg,hu,
    hc.mono fun _ h => h.elim fun b => b.extensions ho hb a ha⟩
  exact ⟨⟨a,a.exactness ho hb (c.stokes ho hb) hs.estimate⟩,hs⟩

/-- Separation of the unscaled eigenspaces defined on the two plane domains. -/
theorem separation_of_collars (ho : IsOpen Q) (hb : Bornology.IsBounded Q)
    (ho' : IsOpen U) (hb' : Bornology.IsBounded U)
    (p : CornerCollar Q) (u : SmoothCollar U) : Different Q U := by
  obtain ⟨a,ha⟩ := p.clock ho hb
  obtain ⟨b,hb'⟩ := u.clock ho' hb'
  exact separation a b ho hb ha hb'

def PolygonCharts : Prop := ∀ q : ℕ, 3 ≤ q → ∀ Q, Polygon q Q → CornerCollar Q
def SmoothCharts : Prop := ∀ U, Smooth U → SmoothCollar U

theorem from_geometry (polygons : PolygonCharts) (smooth : SmoothCharts) : Conjecture := by
  intro q hq Q U p u
  exact separation_of_collars p.domain.1 p.domain.2 u.1 u.2.1 (polygons q hq Q p) (smooth U u)

end Steklov.Plane
