module

public import Steklov.Multiplicity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Plane sets, the two Euclidean measures and the actual weak problem.
None of the definitions through `Conjecture` takes a spectral sequence,
an auxiliary Hilbert space or a choice of arclength parametrization. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Module
open scoped RealInnerProductSpace ContDiff Topology

def Polygon (q : ℕ) (Q : Set ℂ) : Prop :=
  Q.Nonempty ∧ ∃ V : Finset ℂ, V.card = q ∧ Q = interior (convexHull ℝ (V : Set ℂ)) ∧
    (convexHull ℝ (V : Set ℂ)).extremePoints ℝ = V

/-- Local smooth defining functions with nonvanishing differential. -/
def Smooth (U : Set ℂ) : Prop := IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
  ∀ z ∈ frontier U, ∃ f : ℂ → ℝ, f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ (w ∈ U ↔ f w < 0))

def area (Ω : Set ℂ) : Measure ℂ := volume.restrict Ω
def edge (Ω : Set ℂ) : Measure ℂ := μH[1].restrict (frontier Ω)

abbrev Field (Ω : Set ℂ) := Lp ℂ 2 (area Ω)
abbrev Data (Ω : Set ℂ) := Lp ℝ 2 (edge Ω)

def tests (Ω : Set ℂ) : Set (Field Ω × Data Ω) :=
  {p | ∃ f : ℂ → ℝ, (∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) ∧
    (p.1 : ℂ → ℂ) =ᵐ[area Ω] gradient f ∧ (p.2 : ℂ → ℝ) =ᵐ[edge Ω] f}

/-- Completion in gradient plus boundary norm. For bounded connected
Lipschitz domains the trace and Poincaré inequalities identify this with H¹. -/
def pairs (Ω : Set ℂ) := (Submodule.span ℝ (tests Ω)).topologicalClosure

def eigenspace (Ω : Set ℂ) (t : ℝ) := weak (pairs Ω) t

/-- Finiteness is explicit because `finrank` alone returns 0 in infinite dimension. -/
def Different (Q U : Set ℂ) : Prop := ∃ t > (0:ℝ),
  FiniteDimensional ℝ (eigenspace Q t) ∧ FiniteDimensional ℝ (eigenspace U t) ∧
    finrank ℝ (eigenspace Q t) ≠ finrank ℝ (eigenspace U t)

def Conjecture : Prop := ∀ q : ℕ, 3 ≤ q → ∀ Q U : Set ℂ, Polygon q Q → Smooth U → Different Q U

variable {Ω : Set ℂ} {d : ℝ}

def graph (Ω : Set ℂ) (hd : 0 < d) : TraceGraph (Field Ω) (Data Ω) where
  pairs := pairs Ω
  closed := Submodule.isClosed_topologicalClosure _
  d := d
  pos := hd

/-- Clockwise rotation of the actual vector field in area L². -/
def turn (Ω : Set ℂ) : Field Ω →ₗᵢ[ℝ] Field Ω where
  toFun x := (-Complex.I) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' r x := smul_comm _ r x
  norm_map' x := by
    change ‖(-Complex.I) • x‖ = ‖x‖
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

lemma twice (x : Field Ω) : turn Ω (turn Ω x) = -x := by
  change (-Complex.I) • (-Complex.I) • x = -x
  rw [smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]

/-- Planar exactness: a field is a gradient precisely when its rotation
is orthogonal to every gradient with zero trace. -/
def Exact (Ω : Set ℂ) : Prop := ∀ x : Field Ω, (∃ b, (x,b) ∈ pairs Ω) ↔
  ∀ w : Field Ω, (w,0) ∈ pairs Ω → ⟪turn Ω x,w⟫ = 0

lemma rotated {hd : 0 < d} (h : Exact Ω) (x : Field Ω) (hx : x ∈ (graph Ω hd).energy) :
    turn Ω x ∈ (graph Ω hd).energy := by
  let G := graph Ω hd
  have h₁ := (h (turn Ω x)).mpr fun w hw => by
    rw [twice,inner_neg_left,(G.Z.mem_orthogonal' x).mp hx.2 w hw, neg_zero]
  obtain ⟨b,hb⟩ := h₁
  exact ⟨G.head hb, (G.Z.mem_orthogonal' _).mpr ((h x).mp ⟨_,G.pair ⟨x,hx⟩⟩)⟩

lemma analytic_mem {hd : 0 < d} (h : Exact Ω) {x : Field Ω} {b c : Data Ω}
    (hx : (x,b) ∈ pairs Ω) (hy : (turn Ω x,c) ∈ pairs Ω) : x ∈ (graph Ω hd).energy := by
  let G := graph Ω hd
  refine ⟨G.head hx,(G.Z.mem_orthogonal' _).mpr fun w hw => ?_⟩
  simpa only [twice, inner_neg_left, neg_eq_zero] using (h _).mp ⟨_,hy⟩ w hw

lemma in_pairs {x : Field Ω} {b : Data Ω} (h : (x,b) ∈ tests Ω) : (x,b) ∈ pairs Ω :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span h)

lemma memLp_compact {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {s : Set ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → E} (hs : IsCompact s)
    (hf : ContinuousOn f s) (ha : ∀ᵐ z ∂μ, z ∈ s) : MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hs.measurableSet |>.mono_measure
    (le_of_eq (Measure.restrict_eq_self_of_ae_mem ha).symm)) C (ha.mono fun z hz => hC z hz)

end Steklov.Plane
