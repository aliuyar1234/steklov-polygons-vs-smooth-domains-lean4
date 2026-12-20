module

public import Steklov.Plane
public import Steklov.Trigonometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The arclength map and Stokes on smooth tests give the abstract Fourier
and rotation data for the concrete, closed graph. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Filter Real Pole
open scoped RealInnerProductSpace ENNReal Topology

/-- The clock runs at speed `d²` on `[-π,π]`. `axis` is a function on the
physical boundary, not on a different measure space. Stokes is required for
one choice of extension per mode, against smooth tests only. -/
structure Dial (Ω : Set ℂ) where
  d : ℝ
  pos : 0 < d
  γ : ℝ → ℂ
  continuous : Continuous γ
  on_edge : MapsTo γ period (frontier Ω)
  length : edge Ω = ENNReal.ofReal (d^2) • (volume.restrict period).map γ
  axis : Mode → Data Ω
  values : ∀ i, ∀ᵐ s ∂volume.restrict period, axis i (γ s) = trig i s / (d * √π)
  extend : ∀ i, ∃ x : Field Ω, (x,d • axis i) ∈ pairs Ω ∧
    ∀ z ∈ tests Ω, ⟪turn Ω ((freq i)⁻¹ • x),z.1⟫ = d⁻¹ * ⟪velocity axis i,z.2⟫

namespace Dial

variable {Ω : Set ℂ} (a : Dial Ω)

abbrev G := graph Ω a.pos

include a in
lemma finite : IsFiniteMeasure (edge Ω) := by
  rw [isFiniteMeasure_iff,a.length,smul_apply,smul_eq_mul,
    Measure.map_apply a.continuous.measurable MeasurableSet.univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem perimeter : (edge Ω).real univ = 2 * π * a.d^2 := by
  rw [a.length,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), Measure.map_apply a.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,← measureReal_def,volume_real_Icc,sub_neg_eq_add,
    ← two_mul,max_eq_left (by positivity),mul_comm]

private lemma nonzero : ENNReal.ofReal (a.d^2) ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (pow_pos a.pos _)

lemma pull {P : ℂ → Prop} (hp : ∀ᵐ z ∂edge Ω, P z) : ∀ᵐ s ∂volume.restrict period, P (a.γ s) := by
  rw [a.length,Measure.ae_ennreal_smul_measure_eq a.nonzero] at hp
  exact ae_of_ae_map a.continuous.aemeasurable hp

lemma lp (b : Data Ω) : MemLp (fun s => b (a.γ s)) 2 (volume.restrict period) := by
  have h := (Lp.memLp b).smul_measure (ENNReal.inv_ne_top.mpr a.nonzero)
  have he : (ENNReal.ofReal (a.d^2))⁻¹ • edge Ω = (volume.restrict period).map a.γ := by
    rw [a.length,smul_smul,ENNReal.inv_mul_cancel a.nonzero ENNReal.ofReal_ne_top,one_smul]
  rw [he] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable a.continuous.aemeasurable).mp h

lemma integral (b c : Data Ω) :
    ⟪b,c⟫ = a.d^2 * ∫ s in period, b (a.γ s) * c (a.γ s) := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  have h (f : ℂ → ℝ) (hf : StronglyMeasurable f) :
      (∫ z, f z ∂edge Ω) = a.d^2 * ∫ s in period, f (a.γ s) := by
    rw [a.length,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
      integral_map_of_stronglyMeasurable a.continuous.measurable hf]
  exact h _ ((Lp.stronglyMeasurable b).mul (Lp.stronglyMeasurable c))

lemma coordinate (i : Mode) (b : Data Ω) :
    ⟪a.axis i,b⟫ = a.d / √π * ∫ s in period, trig i s * b (a.γ s) := by
  rw [a.integral,← integral_const_mul,← integral_const_mul]
  have hd := a.pos
  refine integral_congr_ae ((a.values i).mono fun s hs => ?_)
  dsimp only; rw [hs]; field_simp

theorem orthonormal : Orthonormal ℝ a.axis := by
  rw [orthonormal_iff_ite]
  intro i j
  have h : (∫ s in period, trig i s * a.axis j (a.γ s)) =
      (∫ s in period, trig i s * trig j s) / (a.d*√π) := by
    rw [← integral_div]
    refine integral_congr_ae ((a.values j).mono fun s hs => ?_)
    dsimp only; rw [hs,mul_div_assoc]
  have hd := a.pos
  rw [a.coordinate,h,trig_product]
  split
  · field_simp
    exact (Real.sq_sqrt pi_pos.le).symm
  · simp

lemma test_closure (x : Field Ω) (c : ℝ) (b : Data Ω)
    (hs : ∀ z ∈ tests Ω, ⟪x,z.1⟫ = c * ⟪b,z.2⟫) :
    ∀ z ∈ pairs Ω, ⟪x,z.1⟫ = c * ⟪b,z.2⟫ := by
  let F (z : Field Ω × Data Ω) := ⟪x,z.1⟫
  let V (z : Field Ω × Data Ω) := c * ⟪b,z.2⟫
  have hh : IsClosed {z | F z = V z} := isClosed_eq (by unfold F; fun_prop) (by unfold V; fun_prop)
  refine closure_minimal ?_ hh
  intro z hz
  change z ∈ Submodule.span ℝ (tests Ω) at hz
  induction hz using Submodule.span_induction with
  | mem z h => exact hs z h
  | zero => simp [F,V]
  | add z w _ _ hz hw =>
    change F z = V z at hz
    change F w = V w at hw
    exact (show F (z+w) = V (z+w) by
      unfold F V at *; simp only [Prod.fst_add,Prod.snd_add,inner_add_right,mul_add,hz,hw])
  | smul r z _ hz =>
    change F z = V z at hz
    exact (show F (r • z) = V (r • z) by
      unfold F V at *; simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,hz]; ring)

lemma flux (i : Mode) : ∃ x : Field Ω, (x,a.d • a.axis i) ∈ pairs Ω ∧
    ∀ z ∈ pairs Ω, ⟪turn Ω ((freq i)⁻¹ • x),z.1⟫ = a.d⁻¹ * ⟪velocity a.axis i,z.2⟫ := by
  obtain ⟨x,hx,hs⟩ := a.extend i
  exact ⟨x,hx,test_closure _ _ _ hs⟩

lemma axis_mem (i : Mode) : a.axis i ∈ a.G.bdry := by
  apply (a.G.C.mem_orthogonal' _).mpr
  intro c hc
  obtain ⟨x,_,hs⟩ := a.flux (i.1.rev,i.2)
  have hh : ⟪velocity a.axis (i.1.rev,i.2),c⟫ = 0 := by
    have h := hs (0,c) hc
    simpa [a.pos.ne'] using h.symm
  obtain ⟨j,k⟩ := i
  fin_cases j <;> simpa [velocity,Fin.rev,inner_neg_left] using hh

def axis₀ (i : Mode) : a.G.bdry := ⟨a.axis i,a.axis_mem i⟩

lemma ortho : Orthonormal ℝ a.axis₀ := by
  rw [orthonormal_iff_ite]; exact orthonormal_iff_ite.mp a.orthonormal

private lemma fourier_zero {e c : Data Ω} (he : ∀ᵐ z ∂edge Ω, e z = 1)
    (hv : ⟪e,c⟫ = 0) (hz : ∀ i, ⟪a.axis i,c⟫ = 0) : c = 0 := by
  have hc : (∫ s in period, c (a.γ s)) = 0 := by
    rw [a.integral] at hv
    refine Eq.trans ?_ ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ a.pos.ne'))
    exact integral_congr_ae ((a.pull he).mono fun _ h => by simp only [h,one_mul])
  have ht (i : Mode) : (∫ s in period, trig i s * c (a.γ s)) = 0 := by
    have h := hz i
    rw [a.coordinate] at h
    exact (mul_eq_zero.mp h).resolve_left (div_pos a.pos (sqrt_pos.mpr pi_pos)).ne'
  have h : ⟪c,c⟫ = 0 := by
    rw [a.integral]; simp_rw [← sq,trig_complete (a.lp c) hc ht,mul_zero]
  exact inner_self_eq_zero.mp h

/-- All and only constant boundary values occur with a zero gradient. -/
lemma constants : ∃ e : Data Ω, (∀ᵐ z ∂edge Ω, e z = 1) ∧ e ≠ 0 ∧ e ∈ a.G.C ∧
    ∀ b ∈ a.G.C, ∃ m : ℝ, b = m • e := by
  let : IsFiniteMeasure (edge Ω) := a.finite
  have h := memLp_const (μ := edge Ω) (p := 2) (1:ℝ)
  let e := h.toLp (fun _ => 1)
  have he : e ∈ a.G.C := in_pairs ⟨Function.const _ 1,fun _ _ => contDiffAt_const,by
    simpa only [funext (fun z : ℂ => gradient_const z (1:ℝ))] using! Lp.coeFn_zero ℂ 2 (area Ω),
    h.coeFn_toLp⟩
  have hn : e ≠ 0 := by
    intro hz
    have hh : ∀ᵐ _ ∂edge Ω, (1:ℝ) = 0 := h.coeFn_toLp.symm.trans
      (show (e : ℂ → ℝ) =ᵐ[edge Ω] 0 by rw [hz]; exact Lp.coeFn_zero _ _ _)
    have hu : edge Ω univ = 0 := by simpa [ae_iff] using hh
    have hp := a.perimeter
    rw [measureReal_def,hu,ENNReal.toReal_zero] at hp
    exact (ne_of_gt (mul_pos (by positivity) (pow_pos a.pos 2))) hp.symm
  refine ⟨e,h.coeFn_toLp,hn,he,fun b hb => ⟨⟪e,b⟫ / ⟪e,e⟫,?_⟩⟩
  apply sub_eq_zero.mp
  refine a.fourier_zero (e := e) h.coeFn_toLp ?_ fun i =>
    (a.G.C.mem_orthogonal' _).mp (a.axis_mem i) _ (a.G.C.sub_mem hb (a.G.C.smul_mem _ he))
  rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ (mt inner_self_eq_zero.mp hn),sub_self]

lemma total : (Submodule.span ℝ (range a.axis₀))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro b hb
  obtain ⟨e,he,_,hm,_⟩ := a.constants
  exact Subtype.ext (a.fourier_zero he ((a.G.C.mem_orthogonal _).mp b.property e hm) fun i =>
    (Submodule.mem_orthogonal _ _).mp hb (a.axis₀ i) (Submodule.subset_span (mem_range_self _)))

def basis : HilbertBasis Mode ℝ a.G.bdry := HilbertBasis.mkOfOrthogonalEqBot a.ortho a.total

lemma basis_eq : ⇑a.basis = a.axis₀ := HilbertBasis.coe_mkOfOrthogonalEqBot a.ortho a.total

end Dial

structure Clock (Ω : Set ℂ) extends Dial Ω where
  exactness : Exact Ω

namespace Clock

variable {Ω : Set ℂ} (a : Clock Ω)

def boundary : a.G.Boundary where
  turn := turn Ω
  conjugate := rotated a.exactness
  e := a.basis
  lifts i := by
    rw [a.basis_eq]
    obtain ⟨x,h,_⟩ := a.flux i
    exact ⟨x,h⟩
  stokes i x y b hx hy := by
    rw [a.basis_eq] at hx ⊢
    obtain ⟨z,hz,hs⟩ := a.flux i
    have hh : (x-z,0) ∈ pairs Ω := by
      change (x,a.d • a.axis i) ∈ pairs Ω at hx
      simpa using (pairs Ω).sub_mem hx hz
    have ho := (a.exactness _).mp ⟨_,hy⟩ _ hh
    have he : ⟪turn Ω x,y⟫ = ⟪turn Ω z,y⟫ := by
      rw [← sub_eq_zero,← inner_sub_left,← map_sub,real_inner_comm]
      rw [← (turn Ω).inner_map_map, twice, inner_neg_right,ho,neg_zero]
    have h := hs _ hy
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right,
      show a.G.d = a.d from rfl,inv_mul_cancel_left₀ a.pos.ne'] at h ⊢
    rw [he,h]
    unfold velocity; split <;> rfl

end Clock
end Steklov.Plane
