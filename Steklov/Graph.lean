module

public import Steklov.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A closed space of pairs (gradient, boundary value). We do not assume a
harmonic solution operator, boundedness of traces on harmonic gradients,
existence of a Steklov spectrum or any spectral theorem for the domain. -/

@[expose] public section

noncomputable section

namespace Steklov

open Filter Module InnerProductSpace
open scoped Topology RealInnerProductSpace

structure TraceGraph (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] where
  pairs : Submodule ℝ (A × B)
  closed : IsClosed (pairs : Set (A × B))
  d : ℝ
  pos : 0 < d

namespace TraceGraph

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] (G : TraceGraph A B)

/-- Gradients of zero-trace functions and traces of zero-gradient functions. -/
def Z := G.pairs.comap (LinearMap.inl ℝ A B)
def C := G.pairs.comap (LinearMap.inr ℝ A B)

def bdry := G.Cᗮ

/-- Harmonic gradients, with the *area* inner product inherited from `A`. -/
def energy := G.pairs.map (LinearMap.fst ℝ A B) ⊓ G.Zᗮ

lemma head {x : A} {b : B} (h : (x,b) ∈ G.pairs) :
    x ∈ G.pairs.map (LinearMap.fst ℝ A B) := ⟨(x,b),h,rfl⟩

instance complete_Z [CompleteSpace A] : CompleteSpace G.Z :=
  (G.closed.preimage (show Continuous (fun x : A => (x,(0 : B))) by fun_prop)).isComplete.completeSpace_coe

instance complete_C [CompleteSpace B] : CompleteSpace G.C :=
  (G.closed.preimage (show Continuous (fun b : B => ((0 : A),b)) by fun_prop)).isComplete.completeSpace_coe

instance complete_bdry [CompleteSpace B] : CompleteSpace G.bdry :=
  G.C.isClosed_orthogonal.isComplete.completeSpace_coe

/-- Subtract the projection to zero traces. -/
lemma minimize [CompleteSpace A] {x : A} {b : B} (h : (x,b) ∈ G.pairs) :
    ∃ y : G.energy, ((y : A),b) ∈ G.pairs ∧ x - (y : A) ∈ G.Z := by
  let z := G.Z.starProjection x
  have hz : (z,0) ∈ G.pairs := G.Z.starProjection_apply_mem x
  have hy : (x-z,b) ∈ G.pairs := by simpa using G.pairs.sub_mem h hz
  exact ⟨⟨x-z,G.head hy,Submodule.sub_starProjection_mem_orthogonal x⟩, hy,
    by change x - (x-z) ∈ G.Z; rw [sub_sub_cancel]; exact hz⟩

lemma minimum {x : G.energy} {b : B} (h : ((x : A),b) ∈ G.pairs) {y : A}
    (hy : (y,b) ∈ G.pairs) : ‖x‖^2 ≤ ‖y‖^2 := by
  have hz : (x : A)-y ∈ G.Z := by
    change ((x : A)-y,(0 : B)) ∈ G.pairs
    simpa using G.pairs.sub_mem h hy
  have hv := (G.Z.mem_orthogonal' _).mp x.property.2 _ hz
  have hn := sq_nonneg ‖(x : A)-y‖
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hv
  rw [norm_sub_sq_real] at hn
  change ‖(x : A)‖^2 ≤ _; linarith

variable [CompleteSpace B]

lemma center {x : A} {b : B} (h : (x,b) ∈ G.pairs) :
    ∃ u : G.bdry, (x,G.d • (u : B)) ∈ G.pairs ∧ b-G.d • (u : B) ∈ G.C := by
  let c := G.C.starProjection b
  have hc : (0,c) ∈ G.pairs := G.C.starProjection_apply_mem b
  let u : G.bdry := ⟨b-c,Submodule.sub_starProjection_mem_orthogonal b⟩
  refine ⟨G.d⁻¹ • u,?_⟩
  rw [Submodule.coe_smul_of_tower, smul_inv_smul₀ G.pos.ne']
  change (x,b-c) ∈ G.pairs ∧ b-(b-c) ∈ G.C
  rw [sub_sub_cancel]
  exact ⟨by simpa using G.pairs.sub_mem h hc,hc⟩

lemma exists_trace (x : G.energy) : ∃ u : G.bdry, ((x : A),G.d • (u : B)) ∈ G.pairs := by
  obtain ⟨⟨y,b⟩,hy,he⟩ := x.property.1
  change y = (x : A) at he
  subst y
  obtain ⟨u,h,_⟩ := G.center hy
  exact ⟨u,h⟩

omit [CompleteSpace B] in
lemma unique {x : A} {u v : G.bdry} (hu : (x,G.d • (u : B)) ∈ G.pairs)
    (hv : (x,G.d • (v : B)) ∈ G.pairs) : u = v := by
  have hz : G.d • ((u : B)-(v : B)) ∈ G.C := by
    change (0,G.d • ((u : B)-(v : B))) ∈ G.pairs
    simpa [smul_sub] using G.pairs.sub_mem hu hv
  apply Subtype.ext
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp G.C.orthogonal_disjoint _
    ((G.C.smul_mem_iff G.pos.ne').mp hz) (G.bdry.sub_mem u.property v.property))

/-- Normalized trace. For Euclidean arclength the scaling is `d²=L/(2π)`. -/
def tr : G.energy →ₗ[ℝ] G.bdry where
  toFun x := (G.exists_trace x).choose
  map_add' x y := G.unique (G.exists_trace _).choose_spec (by
    simpa [smul_add] using G.pairs.add_mem (G.exists_trace x).choose_spec (G.exists_trace y).choose_spec)
  map_smul' r x := G.unique (G.exists_trace _).choose_spec (by
    simpa [smul_comm r G.d] using G.pairs.smul_mem r (G.exists_trace x).choose_spec)

lemma pair (x : G.energy) : ((x : A),G.d • (G.tr x : B)) ∈ G.pairs :=
  (G.exists_trace x).choose_spec

lemma injective : Function.Injective G.tr := by
  intro x y he
  have h := G.pair (x-y)
  rw [map_sub, he, sub_self, Submodule.coe_zero, smul_zero] at h
  exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp G.Z.orthogonal_disjoint _ h
    (x-y).property.2))

variable [CompleteSpace A]

lemma decompose {x : A} {b : B} (h : (x,b) ∈ G.pairs) :
    ∃ y : G.energy, x-(y : A) ∈ G.Z ∧ b-G.d • (G.tr y : B) ∈ G.C := by
  obtain ⟨y,hy,hz⟩ := G.minimize h
  obtain ⟨u,hu,hc⟩ := G.center hy
  exact ⟨y,hz,(G.unique hu (G.pair y)) ▸ hc⟩

lemma complete (hc : IsCompactOperator G.tr) : CompleteSpace G.energy := by
  let T : G.energy →L[ℝ] G.bdry := ⟨G.tr,hc.continuous⟩
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
    (G.energy.subtypeₗᵢ.isometry.uniformContinuous.comp_cauchySeq hx)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (T.uniformContinuous.comp_cauchySeq hx)
  have h := G.closed.mem_of_tendsto (hy.prodMk_nhds
    ((tendsto_subtype_rng.mp hb).const_smul G.d)) (Eventually.of_forall fun i => G.pair (x i))
  exact ⟨⟨y,G.head h,G.Z.isClosed_orthogonal.mem_of_tendsto hy
    (Eventually.of_forall fun i => (x i).property.2)⟩,tendsto_subtype_rng.mpr hy⟩

/-- Data before solving any boundary value problem. `turn` is rotation of
gradients through minus 90 degrees. `stokes` only tests lifts of modes. -/
structure Boundary (G : TraceGraph A B) where
  turn : A →ₗᵢ[ℝ] A
  conjugate : ∀ x ∈ G.energy, turn x ∈ G.energy
  e : HilbertBasis Mode ℝ G.bdry
  lifts : ∀ i, ∃ x : A, (x,G.d • (e i : B)) ∈ G.pairs
  stokes : ∀ i x y (b : G.bdry), (x,G.d • (e i : B)) ∈ G.pairs →
    (y,G.d • (b : B)) ∈ G.pairs → ⟪turn ((freq i)⁻¹ • x),y⟫ = ⟪velocity e i,b⟫

namespace Boundary

variable {G} (a : Boundary G)

def conjugation : G.energy →ₗᵢ[ℝ] G.energy :=
  ⟨(a.turn.toLinearMap.comp G.energy.subtype).codRestrict G.energy
    (fun x => a.conjugate _ x.property),fun x => a.turn.norm_map (x : A)⟩

lemma extension (i : Mode) : ∃ x : G.energy, G.tr x = a.e i := by
  obtain ⟨y,hy⟩ := a.lifts i
  obtain ⟨x,hx,_⟩ := G.minimize hy
  exact ⟨x,G.unique (G.pair x) hx⟩

def lift (i : Mode) := (a.extension i).choose

@[simp] lemma value (i : Mode) : G.tr (a.lift i) = a.e i := (a.extension i).choose_spec

lemma traces : G.tr ∘ a.lift = a.e := funext a.value

def modes : Modes G.energy G.bdry where
  tr := G.tr
  J := a.conjugation
  v := a.lift
  ortho := by rw [a.traces]; exact a.e.orthonormal
  stokes i x := by
    rw [a.traces]
    exact a.stokes i _ _ _ (by rw [← a.value i]; exact G.pair _) (G.pair x)

lemma full : a.modes.Full := by
  intro x
  change HasSum (fun i => ⟪G.tr (a.lift i),x⟫^2) _
  simpa only [a.value, Real.norm_eq_abs, sq_abs] using a.e.hasSum_norm_inner_sq x

theorem ordered {q : ℕ} (hb : a.modes.PairBound q) :
    ∃ σ : ℕ → ℝ, σ 0 = 0 ∧ Nonempty (TraceSystem a.modes σ) := by
  have hc := hb.compact a.full
  let : CompleteSpace G.energy := G.complete hc
  exact a.modes.ordered hc G.injective

end Boundary
end TraceGraph
end Steklov
