module

public import Steklov.Laplacian
public import Steklov.Laws

/-! Dryden et al., §1, p. 2. In H^{-1/2} the exterior normal derivative of
a harmonic function is defined by Green's identity against arbitrary lifts.
The eigenvalue equation uses the arclength L² inclusion into the dual. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Module Filter
open scoped RealInnerProductSpace

abbrev MinusHalf (Ω : Set ℂ) := Half Ω →L[ℝ] ℝ

variable {Ω : Set ℂ} {T : H1 Ω →L[ℝ] Half Ω} {H : Half Ω →L[ℝ] H1 Ω}
  {D : Half Ω →L[ℝ] MinusHalf Ω} {f : Half Ω} {t : ℝ}

def ExteriorDerivative (T : H1 Ω →L[ℝ] Half Ω) (u : H1 Ω) (g : MinusHalf Ω) :=
  ∀ v : H1 Ω, g (T v) = ⟪u.val.2,v.val.2⟫

structure RealizesDtN (T : H1 Ω →L[ℝ] Half Ω) (H : Half Ω →L[ℝ] H1 Ω)
    (D : Half Ω →L[ℝ] MinusHalf Ω) : Prop where
  trace : IsHalfTrace T
  lift : ∀ f u, u = H f ↔ T u = f ∧ ClassicallyHarmonic u
  green : ∀ f, ExteriorDerivative T (H f) (D f)

def IsDtN (D : Half Ω →L[ℝ] MinusHalf Ω) : Prop := ∃ T H, RealizesDtN T H D

def pivot (Ω : Set ℂ) : Half Ω →L[ℝ] MinusHalf Ω :=
  (innerSL ℝ).bilinearComp (Half.value Ω) (Half.value Ω)

theorem pivot_apply (f g : Half Ω) :
    pivot Ω f g = ∫ z in frontier Ω, Half.value Ω f z * Half.value Ω g z ∂μH[1] := by
  change ⟪Half.value Ω f,Half.value Ω g⟫ = _
  rw [L2.inner_def]; simp only [Real.inner_apply]; rfl

theorem pivot_injective : Function.Injective (pivot Ω) := by
  refine (injective_iff_map_eq_zero _).mpr fun f h => Half.injective ?_
  rw [map_zero]
  exact inner_self_eq_zero.mp (show pivot Ω f f = 0 by rw [h]; rfl)

def DtNSpace (D : Half Ω →L[ℝ] MinusHalf Ω) (t : ℝ) : Submodule ℝ (Half Ω) :=
  LinearMap.eqLocus D.toLinearMap (t • pivot Ω).toLinearMap

theorem mem_DtNSpace : f ∈ DtNSpace D t ↔ D f = t • pivot Ω f := Iff.rfl

theorem RealizesDtN.restrict (r : RealizesDtN T H D) (f : Half Ω) : T (H f) = f :=
  ((r.lift f _).mp rfl).1

theorem RealizesDtN.dirichlet (r : RealizesDtN T H D) (f : Half Ω) : Dirichlet T f (H f) := by
  refine ⟨r.restrict f, fun v hv => ?_⟩
  rw [← r.green,hv,map_zero]

theorem RealizesDtN.energy (r : RealizesDtN T H D) (f g : Half Ω) :
    D f g = ⟪(H f).val.2,(H g).val.2⟫ := by
  rw [← r.green,r.restrict]

theorem IsDtN.unique (h : H1Bounds Ω) (hd : IsDtN D) {A : Half Ω →L[ℝ] MinusHalf Ω}
    (ha : IsDtN A) : A = D := by
  obtain ⟨T,H,r⟩ := hd
  obtain ⟨S,K,s⟩ := ha
  have ht : S = T := IsHalfTrace.unique h r.trace s.trace
  subst S
  have he : K = H := ContinuousLinearMap.ext fun f => (r.lift f _).mpr ((s.lift f _).mp rfl)
  subst K
  exact ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g =>
    (s.energy f g).trans (r.energy f g).symm

/-- Construction from the domain estimates. Green's identity holds for all
H¹ lifts, even though the defining bilinear form uses just harmonic lifts. -/
theorem H1Bounds.dtn (h : H1Bounds Ω) (hr : TraceRange Ω)
    (harmonic : ∀ {T : H1 Ω →L[ℝ] Half Ω} {f u}, IsHalfTrace T →
      (Dirichlet T f u ↔ T u = f ∧ ClassicallyHarmonic u)) :
    ∃! D : Half Ω →L[ℝ] MinusHalf Ω, IsDtN D := by
  obtain ⟨T,ht,_⟩ := h.half_trace hr
  obtain ⟨H,he,_⟩ := IsHalfTrace.extension h hr ht
  let J := (ContinuousLinearMap.snd ℝ (Bulk Ω) (Field Ω)).comp ((H1 Ω).subtypeL.comp H)
  let D : Half Ω →L[ℝ] MinusHalf Ω := (innerSL ℝ).bilinearComp J J
  have hd : IsDtN D := by
    refine ⟨T,H,ht,fun f u => ?_,fun f v => ?_⟩
    · rw [← harmonic ht]
      exact ⟨fun h => h.symm ▸ he f,fun hu => Dirichlet.unique h ht hu (he f)⟩
    have hz := (he f).2 (H (T v) - v) (by rw [map_sub,(he _).1,sub_self])
    rw [Submodule.coe_sub,Prod.snd_sub,inner_sub_right,sub_eq_zero] at hz
    exact hz
  exact ⟨D,hd,fun _ => IsDtN.unique h hd⟩

theorem Polygon.dtn {q} (p : Polygon q Ω) (hq : 3 ≤ q) :
    ∃! D : Half Ω →L[ℝ] MinusHalf Ω, IsDtN D :=
  (p.h1_bounds hq).dtn (p.trace_range hq) (p.dirichlet_classical hq)

theorem Smooth.dtn (s : Smooth Ω) : ∃! D : Half Ω →L[ℝ] MinusHalf Ω, IsDtN D :=
  s.h1_bounds.dtn s.trace_range s.dirichlet_classical

/-- Trace and harmonic extension are inverse linear maps, at every real
parameter, with the original arclength measure and no scaling. -/
theorem RealizesDtN.equivalence (h : H1Bounds Ω) (r : RealizesDtN T H D) (t : ℝ) :
    ∃ e : H1weak ((Half.value Ω).comp T) t ≃ₗ[ℝ] DtNSpace D t,
      (∀ u, (e u).val = T u) ∧ (∀ f, (e.symm f).val = H f) := by
  let S := (Half.value Ω).comp T
  have he (f : Half Ω) : H f ∈ H1weak S t ↔ f ∈ DtNSpace D t := by
    rw [mem_DtNSpace]
    constructor
    · intro hu
      refine ContinuousLinearMap.ext fun g => ?_
      have hh := hu (H g)
      rw [← r.energy] at hh
      simp only [S,ContinuousLinearMap.comp_apply,r.restrict] at hh
      exact hh
    · intro hf v
      rw [← r.green,hf]
      change t * ⟪Half.value Ω f, Half.value Ω (T v)⟫ =
        t * ⟪Half.value Ω (T (H f)), Half.value Ω (T v)⟫
      rw [r.restrict]
  have hu (u : H1weak S t) : H (T u) = u.val := by
    refine Dirichlet.unique h r.trace (r.dirichlet _) ⟨rfl,fun v hv => ?_⟩
    rw [u.property v,show S v = 0 by simp [S,hv],inner_zero_right,mul_zero]
  let e : H1weak S t ≃ₗ[ℝ] DtNSpace D t :=
    { toFun u := ⟨T u,(he _).mp (by rw [hu]; exact u.property)⟩
      invFun f := ⟨H f,(he _).mpr f.property⟩
      left_inv u := Subtype.ext (hu u)
      right_inv f := Subtype.ext (r.restrict f)
      map_add' u v := Subtype.ext (map_add T u.val v.val)
      map_smul' a u := Subtype.ext (map_smul T a u.val) }
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩

theorem IsDtN.equivalence (h : H1Bounds Ω) (hd : IsDtN D) {S : H1 Ω →L[ℝ] Data Ω}
    (hs : IsTrace S) (t : ℝ) : Nonempty (H1weak S t ≃ₗ[ℝ] DtNSpace D t) := by
  obtain ⟨T,_,r⟩ := hd
  obtain ⟨_,_,hu,_⟩ := h.trace
  rw [(hu _ hs).trans (hu _ r.trace).symm]
  exact ⟨(RealizesDtN.equivalence h r t).choose⟩

theorem IsDtN.symmetric (hd : IsDtN D) (f g : Half Ω) : D f g = D g f := by
  obtain ⟨_,_,h⟩ := hd
  rw [h.energy,h.energy,real_inner_comm]

/-- A generalized eigenvector cannot map to a nonzero eigenvector. -/
theorem IsDtN.no_chain (hd : IsDtN D) (hf : f ∈ DtNSpace D t) {g : Half Ω}
    (hg : D g - t • pivot Ω g = pivot Ω f) : f = 0 := by
  have hz : pivot Ω f f = 0 := by
    rw [← hg]
    change D g f - t * ⟪Half.value Ω g,Half.value Ω f⟫ = 0
    rw [hd.symmetric,mem_DtNSpace.mp hf,real_inner_comm]
    exact sub_self _
  apply Half.injective; rw [map_zero]
  exact inner_self_eq_zero.mp hz

theorem IsSpectrum.dtn (h : H1Bounds Ω) {σ : ℕ → ℝ} (hs : IsSpectrum Ω σ)
    (hd : IsDtN D) (t : ℝ) : FiniteDimensional ℝ (DtNSpace D t) ∧
      finrank ℝ (DtNSpace D t) = {j | σ j = t}.ncard := by
  obtain ⟨S,hS,_,e⟩ := h.trace
  obtain ⟨a⟩ := e t
  obtain ⟨b⟩ := IsDtN.equivalence h hd hS t
  obtain ⟨_,hm⟩ := hs.2.2.2.2 t
  exact ⟨(a.symm.trans b).finiteDimensional,(b.symm.trans a).finrank_eq.trans hm⟩

end Steklov.Plane
