import Steklov

/-! A statement check for reviewers. The definitions through `Ordered` use
only mathlib. The proofs below them check the correspondence with the library.
Run `lake env lean Audit.lean` after `lake build`. -/

noncomputable section

namespace Audit

open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology Laplacian

abbrev State (Ω : Set ℂ) := Lp ℝ 2 (volume.restrict Ω) × Lp ℂ 2 (volume.restrict Ω)
abbrev Boundary (Ω : Set ℂ) := Lp ℝ 2 (μH[1].restrict (frontier Ω))

def IsH1 (Ω : Set ℂ) (H : Submodule ℝ (State Ω)) :=
  ∀ p : State Ω, p ∈ H ↔ ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → ∀ v : ℂ, (∫ z in Ω, fderiv ℝ ψ z v * p.1 z + ψ z * ⟪v,p.2 z⟫) = 0

def Restriction {Ω : Set ℂ} {H : Submodule ℝ (State Ω)} (T : H → Boundary Ω) :=
  ∀ f : ℂ → ℝ, (∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) → ∀ u : H,
    (u.val.1 : ℂ → ℝ) =ᵐ[volume.restrict Ω] f →
    (u.val.2 : ℂ → ℂ) =ᵐ[volume.restrict Ω] gradient f →
    (T u : ℂ → ℝ) =ᵐ[μH[1].restrict (frontier Ω)] f

def Solves {Ω : Set ℂ} {H : Submodule ℝ (State Ω)} (T : H →L[ℝ] Boundary Ω) (t : ℝ) (u : H) :=
  ∀ v : H, (∫ z in Ω, ⟪u.val.2 z, v.val.2 z⟫) =
    t * (∫ z in frontier Ω, T u z * T v z ∂μH[1])

/-- `H` is the full distributional gradient graph, `T` the continuous extension
of restriction, and `E` the full solution space, including the zero function. -/
def Multiplicity (Ω : Set ℂ) (t : ℝ) (m : ℕ) : Prop :=
  ∃ H : Submodule ℝ (State Ω), IsH1 Ω H ∧
  ∃ T : H →L[ℝ] Boundary Ω, Restriction T ∧
  ∃ E : Submodule ℝ H, (∀ u, u ∈ E ↔ Solves T t u) ∧
    FiniteDimensional ℝ E ∧ Module.finrank ℝ E = m

abbrev ds₂ (Ω : Set ℂ) := (μH[1].restrict (frontier Ω)).prod (μH[1].restrict (frontier Ω))
abbrev TraceState (Ω : Set ℂ) := Boundary Ω × Lp ℝ 2 (ds₂ Ω)

/-- The full W^{1/2,2} space in its graph norm, independent of interior traces. -/
def IsHalf (Ω : Set ℂ) (B : Submodule ℝ (TraceState Ω)) :=
  ∀ p : TraceState Ω, p ∈ B ↔ (p.2 : ℂ × ℂ → ℝ) =ᵐ[ds₂ Ω]
    fun z => (p.1 z.1 - p.1 z.2) / dist z.1 z.2

/-- `K f` is the unique H¹ lift of f with a classically harmonic representative.
The Laplacian vanishes pointwise in the open domain. Green's identity
specifies the exterior normal derivative D f by testing against every H¹ lift.
The last test runs over the whole boundary space, with physical arclength. -/
def DtNMultiplicity (Ω : Set ℂ) (t : ℝ) (m : ℕ) : Prop :=
  ∃ H : Submodule ℝ (State Ω), IsH1 Ω H ∧
  ∃ B : Submodule ℝ (TraceState Ω), IsHalf Ω B ∧
  ∃ (T : H →L[ℝ] B) (K : B →L[ℝ] H) (D : B →L[ℝ] B →L[ℝ] ℝ),
    Restriction (fun u => (T u).val.1) ∧
    (∀ f u, u = K f ↔ T u = f ∧ ∃ h : ℂ → ℝ, (u.val.1 : ℂ → ℝ) =ᵐ[volume.restrict Ω] h ∧
      ∀ z ∈ Ω, ContDiffAt ℝ 2 h z ∧ Δ h z = 0) ∧
    (∀ f v, D f (T v) = ∫ z in Ω, ⟪(K f).val.2 z,v.val.2 z⟫) ∧
    ∃ E : Submodule ℝ B,
      (∀ f, f ∈ E ↔ ∀ g, D f g = t * (∫ z in frontier Ω, f.val.1 z * g.val.1 z ∂μH[1])) ∧
      FiniteDimensional ℝ E ∧ Module.finrank ℝ E = m

def OnDomains (P : Set ℂ → Set ℂ → Prop) : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ (Q U : Set ℂ) (V : Finset ℂ),
  V.card = q → Q = interior (convexHull ℝ (V : Set ℂ)) → Q.Nonempty →
  (convexHull ℝ (V : Set ℂ)).extremePoints ℝ = V →
  IsOpen U → Bornology.IsBounded U → IsSimplyConnected U →
  (∀ z ∈ frontier U, ∃ f : ℂ → ℝ, f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ (w ∈ U ↔ f w < 0))) → P Q U

def Separation (M : Set ℂ → ℝ → ℕ → Prop) := OnDomains fun Q U =>
  ∃ t > (0 : ℝ), ∃ i j : ℕ, i ≠ j ∧
    (∀ m, M Q t m ↔ m = i) ∧ (∀ m, M U t m ↔ m = j)

def Statement := Separation Multiplicity
def DtNStatement := Separation DtNMultiplicity

def Ordered (Ω : Set ℂ) := ∃ σ : ℕ → ℝ,
  σ 0 = 0 ∧ (∀ j, 0 < σ (j+1)) ∧ Monotone σ ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
  ∀ t : ℝ, {j | σ j = t}.Finite ∧
    (∀ m, Multiplicity Ω t m ↔ m = {j | σ j = t}.ncard) ∧
    (∀ m, DtNMultiplicity Ω t m ↔ m = {j | σ j = t}.ncard)

open Steklov.Plane

private theorem count {Ω : Set ℂ} {t : ℝ} {T : H1 Ω →L[ℝ] Data Ω}
    (graph : IsH1 Ω (H1 Ω))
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

private theorem boundary_count {Ω : Set ℂ} {t : ℝ} {D : Half Ω →L[ℝ] MinusHalf Ω}
    (graph : IsH1 Ω (H1 Ω)) (h : H1Bounds Ω)
    (hd : IsDtN D) (hf : FiniteDimensional ℝ (DtNSpace D t)) :
    ∀ m, DtNMultiplicity Ω t m ↔ m = Module.finrank ℝ (DtNSpace D t) := by
  have hw (f : Half Ω) : f ∈ DtNSpace D t ↔ ∀ g : Half Ω,
      D f g = t * (∫ z in frontier Ω, f.val.1 z * g.val.1 z ∂μH[1]) := by
    rw [mem_DtNSpace,ContinuousLinearMap.ext_iff]
    refine forall_congr' fun g => ?_
    change (D f g = t * pivot Ω f g) ↔ _
    rw [pivot_apply]; rfl
  have hh : IsHalf Ω (Half Ω) := fun _ => Iff.rfl
  intro m
  constructor
  · rintro ⟨H,hH,B,hB,T,K,A,hT,hK,hA,E,hE,_,rfl⟩
    have h₁ : H = H1 Ω := Submodule.ext fun p => (hH p).trans (graph p).symm
    have h₂ : B = Half Ω := Submodule.ext fun p => (hB p).trans (hh p).symm
    subst H B
    have ha : IsDtN A := ⟨T,K,hT,hK,fun f v => (hA f v).trans (L2.inner_def _ _).symm⟩
    have he := IsDtN.unique h hd ha
    subst A
    change Submodule ℝ (Half Ω) at E
    exact congrArg (fun F : Submodule ℝ (Half Ω) => Module.finrank ℝ F)
      (show E = DtNSpace D t from Submodule.ext fun p => (hE p).trans (hw p).symm)
  · rintro rfl
    obtain ⟨T,K,r⟩ := hd
    exact ⟨H1 Ω,graph,Half Ω,hh,T,K,D,r.trace,r.lift,fun f v => (r.green f v).trans
      (L2.inner_def _ _),DtNSpace D t,hw,hf,rfl⟩

theorem dryden_dtn : DtNStatement := by
  intro q hq Q U V hv hi hn he ho hb hc hd
  have p : Polygon q Q := ⟨hn,V,hv,hi,he⟩
  have s : Smooth U := ⟨ho,hb,hc,hd⟩
  obtain ⟨⟨D,hD,_⟩,⟨F,hF,_⟩,t,ht,h⟩ := dryden_6_18_dtn q hq Q U p s
  obtain ⟨ha,hb,hm⟩ := h D F hD hF
  exact ⟨t,ht,_,_,hm,
    boundary_count (fun _ => p.mem_H1_iff hq) (p.h1_bounds hq) hD ha,
    boundary_count (fun _ => s.mem_H1_iff) s.h1_bounds hF hb⟩

private theorem ordered {Ω : Set ℂ} {σ : ℕ → ℝ} (graph : IsH1 Ω (H1 Ω))
    (h : H1Bounds Ω) (hd : ∃! D : Half Ω →L[ℝ] MinusHalf Ω, IsDtN D)
    (hs : IsSpectrum Ω σ) : Ordered Ω := by
  obtain ⟨D,hD,_⟩ := hd
  obtain ⟨T,ht,hu,_⟩ := h.trace
  refine ⟨σ,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,fun t => ?_⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hs.2.2.2.1.eventually (Filter.eventually_gt_atTop t))
  obtain ⟨hf,hc⟩ := IsSpectrum.dtn h hs hD t
  obtain ⟨e⟩ := IsDtN.equivalence h hD ht t
  rw [← hc,← e.finrank_eq]
  refine ⟨(Set.finite_Iio N).subset (fun j hj => ?_),
    count graph ht hu (e.symm.finiteDimensional (V := DtNSpace D t)),?_⟩
  · exact lt_of_not_ge fun hn => (hN j hn).ne' hj
  · rw [e.finrank_eq]; exact boundary_count graph h hD hf

/-- A single ordered sequence counts both formulations at every real t. -/
theorem transfer : OnDomains fun Q U => Ordered Q ∧ Ordered U := by
  intro q hq Q U V hv hi hn he ho hb hc hd
  have p : Polygon q Q := ⟨hn,V,hv,hi,he⟩
  have s : Smooth U := ⟨ho,hb,hc,hd⟩
  obtain ⟨_,hp,_⟩ := p.spectral_law hq
  obtain ⟨_,hs,_⟩ := s.spectral_law
  exact ⟨ordered (fun _ => p.mem_H1_iff hq) (p.h1_bounds hq) (p.dtn hq) hp,
    ordered (fun _ => s.mem_H1_iff) s.h1_bounds s.dtn hs⟩

#print axioms dryden
#print axioms dryden_dtn
#print axioms transfer

end Audit
