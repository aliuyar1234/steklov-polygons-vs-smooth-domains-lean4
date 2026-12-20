module

public import Steklov.Clock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the normalized trace before invoking conjugation. This gives a
closed space of gradients, so the reverse implication of exactness reduces
to producing zero-trace potentials for divergence-free fields. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Filter Real
open scoped RealInnerProductSpace Topology

variable {Ω : Set ℂ}

def grads (Ω : Set ℂ) := (pairs Ω).map (LinearMap.fst ℝ (Field Ω) (Data Ω))

/-- The smooth Stokes formula only requires that the tangential derivative
of each smooth test is represented by an L² function. -/
def Stokes (Ω : Set ℂ) : Prop := ∀ z ∈ tests Ω, ∃ b : Data Ω,
  ∀ u ∈ tests Ω, ⟪turn Ω z.1,u.1⟫ = ⟪b,u.2⟫

lemma turn_inner (x y : Field Ω) : ⟪turn Ω x,y⟫ = -⟪turn Ω y,x⟫ := by
  rw [real_inner_comm x (turn Ω y),← (turn Ω).inner_map_map x (turn Ω y),twice,inner_neg_right,neg_neg]

lemma Stokes.zero (h : Stokes Ω) {x w : Field Ω} {b : Data Ω}
    (hx : (x,b) ∈ pairs Ω) (hw : (w,0) ∈ pairs Ω) : ⟪turn Ω x,w⟫ = 0 := by
  have hs (z) (hz : z ∈ tests Ω) : ⟪turn Ω w,z.1⟫ = 0 * ⟪(0:Data Ω),z.2⟫ := by
    obtain ⟨c,hc⟩ := h z hz
    have he := Dial.test_closure (turn Ω z.1) 1 c (by simpa using hc) (w,0) hw
    rw [turn_inner]; simpa using he
  rw [turn_inner]; simpa using Dial.test_closure _ _ _ hs _ hx

namespace Dial

variable (a : Dial Ω)

lemma minimize (i : Mode) : ∃ x : a.G.energy,
    ((x : Field Ω),a.d • a.axis i) ∈ pairs Ω := by
  obtain ⟨x,h,_⟩ := a.extend i
  obtain ⟨y,hy,_⟩ := a.G.minimize h
  exact ⟨y,hy⟩

def v (i : Mode) : Field Ω := (a.minimize i).choose

lemma trace_v (i : Mode) : (a.v i,a.d • a.axis i) ∈ pairs Ω := (a.minimize i).choose_spec

lemma least (i : Mode) {y : Field Ω} (h : (y,a.d • a.axis i) ∈ pairs Ω) : ‖a.v i‖^2 ≤ ‖y‖^2 :=
  a.G.minimum (x := (a.minimize i).choose) (a.trace_v i) h

private def dual (i : Mode) := if i.1 = 0 then turn Ω (primitive a.v (1,i.2))
  else -turn Ω (primitive a.v (0,i.2))

private lemma on_mode (hs : Stokes Ω) {x : Field Ω} {b : a.G.bdry}
    (h : (x,a.d • (b : Data Ω)) ∈ pairs Ω) (i : Mode) : ⟪a.dual i,x⟫ = ⟪a.basis i,b⟫ := by
  have hh (j : Mode) : ⟪turn Ω (primitive a.v j),x⟫ = ⟪velocity a.axis j,(b : Data Ω)⟫ := by
    obtain ⟨y,hy,hf⟩ := a.flux j
    have hw : (a.v j-y,0) ∈ pairs Ω := by simpa using (pairs Ω).sub_mem (a.trace_v j) hy
    have he := hs.zero h hw
    rw [turn_inner,neg_eq_zero,map_sub,inner_sub_left,sub_eq_zero] at he
    have hd := hf _ h
    simpa [primitive,map_smul,he,real_inner_smul_left,real_inner_smul_right,a.pos.ne'] using hd
  rw [a.basis_eq]
  change _ = ⟪a.axis i,(b : Data Ω)⟫
  obtain ⟨k,j⟩ := i
  fin_cases k <;> simp [dual,hh,velocity,Fin.rev,inner_neg_left]

private lemma biorthogonal (hs : Stokes Ω) (i j : Mode) :
    ⟪a.dual i,a.v j⟫ = if i = j then 1 else 0 := by
  rw [a.on_mode (b := a.axis₀ j) hs (a.trace_v j),a.basis_eq]
  exact orthonormal_iff_ite.mp a.ortho i j

private lemma error (hs : Stokes Ω) (i : Mode) :
    ‖a.v i - freq i • a.dual i‖^2 =
      ‖a.v (0,i.2)‖^2 + ‖a.v (1,i.2)‖^2 - 2*freq i := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,a.biorthogonal hs,ite_eq_left rfl,
    norm_smul]
  obtain ⟨k,j⟩ := i
  have hp : 0 < (j:ℝ)+1 := by positivity
  fin_cases k <;> simp [freq,dual,primitive,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hp.ne'] <;> ring

lemma trace_bound {q : ℕ} (hs : Stokes Ω) (hb : PairEstimate a.v q) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x : Field Ω) (b : a.G.bdry), (x,a.d • (b : Data Ω)) ∈ pairs Ω →
      ‖b‖ ≤ M*‖x‖ := by
  obtain ⟨C,hc,hC⟩ := hb
  let w := fun i => (freq i ^ 2)⁻¹ * C
  have hw : Summable w := summable_freq.mul_right C
  have hp (i) : 0 ≤ w i := by unfold w; positivity
  have ht : 0 < 2/((↑(0:ℕ):ℝ)+1) + ∑' i, w i := add_pos_of_pos_of_nonneg (by positivity)
    (tsum_nonneg hp)
  refine ⟨_,sqrt_pos.mpr ht,fun x b hx => ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt ht.le]
  refine hasSum_le_of_sum_le (a.basis.hasSum_norm_inner_sq b) fun s => ?_
  have he : ∑ i ∈ s, (freq i ^ 2)⁻¹ * ‖a.v i - freq i • a.dual i‖^2 ≤ ∑' i, w i := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hw.sum_le_tsum s fun i _ => hp i)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [a.error hs i]
    have h : 1 ≤ freq i := by simp [freq]
    exact sub_le_iff_le_add'.mpr ((hC _).trans (add_le_add le_rfl (div_le_self hc (one_le_pow₀ h))))
  simpa only [Real.norm_eq_abs,sq_abs,a.on_mode hs hx] using
    Modes.dual_bessel (n := 0) a.v a.dual (a.biorthogonal hs) (by simp) he x

theorem closed {q : ℕ} (hs : Stokes Ω) (hb : PairEstimate a.v q) :
    IsClosed (grads Ω : Set (Field Ω)) := by
  obtain ⟨M,hM,h⟩ := a.trace_bound hs hb
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_closure_iff_seq_limit.mp hz
  have hc (n : ℕ) : ∃ b : a.G.bdry, (x n,a.d • (b : Data Ω)) ∈ pairs Ω := by
    obtain ⟨⟨y,c⟩,hy,r⟩ := hx n
    change y = x n at r
    subst y
    obtain ⟨b,hb,_⟩ := a.G.center hy
    exact ⟨b,hb⟩
  choose b hb using hc
  have ht : CauchySeq b := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε/M) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hd := (lt_div_iff₀' hM).mp (hN m hm n hn)
    rw [dist_eq_norm] at hd ⊢
    refine (h _ _ ?_).trans_lt hd
    simpa [smul_sub] using (pairs Ω).sub_mem (hb m) (hb n)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete ht
  exact a.G.head (a.G.closed.mem_of_tendsto (hz.prodMk_nhds
    ((tendsto_subtype_rng.mp hy).const_smul a.d)) (Eventually.of_forall hb))

theorem exact_of_zero {q : ℕ} (hs : Stokes Ω) (hb : PairEstimate a.v q)
    (hz : ∀ y ∈ (grads Ω)ᗮ, (turn Ω y,0) ∈ pairs Ω) : Exact Ω := by
  intro x
  constructor
  · rintro ⟨b,h⟩ y hy
    exact hs.zero h hy
  · intro h
    have hc : x ∈ (grads Ω)ᗮᗮ := ((grads Ω)ᗮ.mem_orthogonal' _).mpr fun y hy => by
      simpa using h _ (hz y hy)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hc
    obtain ⟨⟨y,b⟩,hy,r⟩ := (a.closed hs hb).closure_subset hc
    change y = x at r
    exact ⟨b,r ▸ hy⟩

end Dial
end Steklov.Plane
