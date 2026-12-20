import Steklov

/-! A statement check for reviewers. The definitions through `Statement` use
only mathlib. The proof below them checks the correspondence with the library.
Run `lake env lean Audit.lean` after `lake build`. -/

noncomputable section

namespace Audit

open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

abbrev State (Ω : Set ℂ) := Lp ℝ 2 (volume.restrict Ω) × Lp ℂ 2 (volume.restrict Ω)
abbrev Boundary (Ω : Set ℂ) := Lp ℝ 2 (μH[1].restrict (frontier Ω))

def Solves {Ω : Set ℂ} {H : Submodule ℝ (State Ω)} (T : H →L[ℝ] Boundary Ω) (t : ℝ) (u : H) :=
  ∀ v : H, (∫ z in Ω, ⟪u.val.2 z, v.val.2 z⟫) =
    t * (∫ z in frontier Ω, T u z * T v z ∂μH[1])

/-- `H` is the full distributional gradient graph, `T` the continuous extension
of restriction, and `E` the full solution space, including the zero function. -/
def Multiplicity (Ω : Set ℂ) (t : ℝ) (m : ℕ) : Prop :=
  ∃ H : Submodule ℝ (State Ω),
    (∀ p : State Ω, p ∈ H ↔ ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → ∀ v : ℂ, (∫ z in Ω, fderiv ℝ ψ z v * p.1 z + ψ z * ⟪v,p.2 z⟫) = 0) ∧
    ∃ T : H →L[ℝ] Boundary Ω,
      (∀ f : ℂ → ℝ, (∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) → ∀ u : H,
        (u.val.1 : ℂ → ℝ) =ᵐ[volume.restrict Ω] f →
        (u.val.2 : ℂ → ℂ) =ᵐ[volume.restrict Ω] gradient f →
        (T u : ℂ → ℝ) =ᵐ[μH[1].restrict (frontier Ω)] f) ∧
      ∃ E : Submodule ℝ H, (∀ u, u ∈ E ↔ Solves T t u) ∧
        FiniteDimensional ℝ E ∧ Module.finrank ℝ E = m

def Statement : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ (Q U : Set ℂ) (V : Finset ℂ),
  V.card = q → Q = interior (convexHull ℝ (V : Set ℂ)) → Q.Nonempty →
  (convexHull ℝ (V : Set ℂ)).extremePoints ℝ = V →
  IsOpen U → Bornology.IsBounded U → IsSimplyConnected U →
  (∀ z ∈ frontier U, ∃ f : ℂ → ℝ, f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ (w ∈ U ↔ f w < 0))) →
  ∃ t > (0 : ℝ), ∃ i j : ℕ, i ≠ j ∧
    (∀ m, Multiplicity Q t m ↔ m = i) ∧ (∀ m, Multiplicity U t m ↔ m = j)

open Steklov.Plane

private theorem count {Ω : Set ℂ} {t : ℝ} {T : H1 Ω →L[ℝ] Data Ω}
    (graph : ∀ p : State Ω, p ∈ H1 Ω ↔ HasWeakGradient p.1 p.2)
    (ht : IsTrace T) (hu : ∀ S, IsTrace S → S = T) (hf : FiniteDimensional ℝ (H1weak T t)) :
    ∀ m, Multiplicity Ω t m ↔ m = Module.finrank ℝ (H1weak T t) := by
  have hw (u : H1 Ω) : u ∈ H1weak T t ↔ Solves T t u := by
    change (∀ v : H1 Ω, ⟪u.val.2,v.val.2⟫ = t * ⟪T u,T v⟫) ↔ _
    refine forall_congr' fun v => ?_
    rw [L2.inner_def,L2.inner_def]
    simp only [Real.inner_apply]
    rfl
  intro m
  constructor
  · rintro ⟨H,hH,S,hS,E,hE,_,rfl⟩
    have h : H = H1 Ω := Submodule.ext fun p => (hH p).trans (graph p).symm
    subst H
    have he : S = T := hu S hS
    subst S
    change Submodule ℝ (H1 Ω) at E
    exact congrArg (fun F : Submodule ℝ (H1 Ω) => Module.finrank ℝ F)
      (show E = H1weak T t from Submodule.ext fun p => (hE p).trans (hw p).symm)
  · rintro rfl
    exact ⟨H1 Ω,graph,T,ht,H1weak T t,hw,hf,rfl⟩

theorem dryden : Statement := by
  intro q hq Q U V hv hi hn he ho hb hc hd
  have p : Polygon q Q := ⟨hn,V,hv,hi,he⟩
  have s : Smooth U := ⟨ho,hb,hc,hd⟩
  obtain ⟨⟨T,hT,hT'⟩,⟨S,hS,hS'⟩,t,ht,h⟩ := dryden_6_18_h1 q hq Q U p s
  obtain ⟨ha,hb,hm⟩ := h T S hT hS
  exact ⟨t,ht,_,_,hm,count (fun _ => p.mem_H1_iff hq) hT hT' ha,
    count (fun _ => s.mem_H1_iff) hS hS' hb⟩

#print axioms dryden

end Audit
