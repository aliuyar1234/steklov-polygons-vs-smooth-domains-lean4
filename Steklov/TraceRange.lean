module

public import Steklov.HalfFourier
public import Steklov.Synthesis
public import Steklov.Seams
public import Steklov.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Trace onto the intrinsic half-order space. Synthesis extends data by
convergent finite sums. Stokes applied to the same lifts in the opposite
direction proves that every trace has finite half-order seminorm. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Collar
open scoped RealInnerProductSpace Topology

variable {Ω : Set ℂ} {q : ℕ} {a : Dial Ω} {x : Mode → Field Ω} {C : ℝ}

private lemma synthesize (hx : ∀ i, (x i,a.d • a.axis i) ∈ pairs Ω)
    (bound : ∀ (S : Finset Mode) (b : Mode → ℝ),
      ‖∑ i ∈ S, b i • x i‖^2 ≤ C * ∑ i ∈ S, freq i * (b i)^2)
    {b : Data Ω} (h : Summable fun i => freq i * ⟪a.axis i,b⟫^2) :
    ∃ y, (y,b) ∈ pairs Ω := by
  let m := a.G.C.starProjection b
  have hm : (0,m) ∈ pairs Ω := a.G.C.starProjection_apply_mem b
  let f : a.G.bdry := ⟨b-m,Submodule.sub_starProjection_mem_orthogonal b⟩
  let B (i : Mode) := ⟪a.axis i,b⟫
  have hB : HasSum (fun i => B i • a.axis i) (b-m) := by
    refine ((a.basis.hasSum_repr f).mapL a.G.bdry.subtypeL).congr_fun fun i => ?_
    have hz := (a.G.C.mem_orthogonal' _).mp (a.axis_mem i) m hm
    have he : (a.basis.repr f) i = B i := by
      rw [HilbertBasis.repr_apply_apply,a.basis_eq]
      change ⟪a.axis i,b-m⟫ = _
      rw [inner_sub_right,hz,sub_zero]
    rw [he,map_smul,a.basis_eq]; rfl
  have hs : Summable (fun i => B i • x i) := by
    refine summable_iff_vanishing_norm.mpr fun ε he => ?_
    obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp (h.mul_left C) (ε^2) (by positivity)
    refine ⟨S, fun T ht => (sq_lt_sq₀ (norm_nonneg _) he.le).mp ((bound T B).trans_lt ?_)⟩
    have H := hS T ht
    rw [← Finset.mul_sum,Real.norm_eq_abs] at H
    exact (abs_lt.mp H).2
  have he : (∑' i, B i • x i,a.d • (b-m)) ∈ pairs Ω := by
    refine a.G.closed.mem_of_tendsto (hs.hasSum.prodMk (hB.const_smul a.d))
      (.of_forall fun S => (pairs Ω).sum_mem fun i _ => ?_)
    rw [smul_comm a.d]
    exact (pairs Ω).smul_mem (B i) (hx i)
  refine ⟨a.d⁻¹ • (∑' i, B i • x i),?_⟩
  simpa [a.pos.ne'] using (pairs Ω).add_mem ((pairs Ω).smul_mem a.d⁻¹ he) hm

private lemma analyze (hs : Stokes Ω) (hc : 0 ≤ C) (hx : ∀ i, (x i,a.d • a.axis i) ∈ pairs Ω)
    (bound : ∀ (S : Finset Mode) (b : Mode → ℝ),
      ‖∑ i ∈ S, b i • x i‖^2 ≤ C * ∑ i ∈ S, freq i * (b i)^2)
    {b : Data Ω} {y : Field Ω} (hy : (y,b) ∈ pairs Ω) :
    Summable fun i => freq i * ⟪a.axis i,b⟫^2 := by
  let B (i : Mode) := ⟪velocity a.axis i,b⟫
  have hf (i : Mode) : a.d * ⟪turn Ω (x i),y⟫ = freq i * B i := by
    obtain ⟨w,hw,he⟩ := a.flux i
    have hz := hs.zero hy (w := x i-w) (by simpa using (pairs Ω).sub_mem (hx i) hw)
    rw [turn_inner,neg_eq_zero,map_sub,inner_sub_left,sub_eq_zero] at hz
    have H := he _ hy
    rw [map_smul,real_inner_smul_left,← hz] at H
    change (freq i)⁻¹ * ⟪turn Ω (x i),y⟫ = a.d⁻¹ * B i at H
    have := a.pos
    have := freq_pos i
    field_simp at H
    exact (mul_comm _ _).trans H
  have h : Summable fun i => freq i * (B i)^2 := by
    refine summable_of_sum_le (c := a.d^2*C*‖y‖^2)
      (fun i => mul_nonneg (freq_pos i).le (sq_nonneg _)) fun S => ?_
    let v := ∑ i ∈ S, B i • x i
    let A := ∑ i ∈ S, freq i * (B i)^2
    have he : a.d * ⟪turn Ω v,y⟫ = A := by
      simp only [v,A,map_sum,map_smul,sum_inner,real_inner_smul_left,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm,hf]; ring
    have H : A^2 ≤ A * (a.d^2*C*‖y‖^2) := by
      calc
        _ = a.d^2 * |⟪turn Ω v,y⟫|^2 := by rw [← he,mul_pow,sq_abs]
        _ ≤ a.d^2 * (‖turn Ω v‖*‖y‖)^2 := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ a.d^2 * (C*A*‖y‖^2) := by
          rw [mul_pow,(turn Ω).norm_map]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bound S B) (sq_nonneg _))
            (sq_nonneg _)
        _ = _ := by ring
    rcases (show 0 ≤ A from Finset.sum_nonneg fun i _ =>
      mul_nonneg (freq_pos i).le (sq_nonneg _)).eq_or_lt with hz|hp
    · change A ≤ _; rw [← hz]; positivity
    · rw [sq] at H; exact le_of_mul_le_mul_left H hp
  rw [← (Equiv.prodCongr (Fin.revPerm (n := 2)) (Equiv.refl ℕ)).summable_iff]
  refine h.congr fun i => ?_
  change freq i * (B i)^2 = freq i * ⟪a.axis (i.1.rev,i.2),b⟫^2
  unfold B velocity
  split <;> simp

def TraceRange (Ω : Set ℂ) := ∀ b : Data Ω,
  (∃ y, (y,b) ∈ pairs Ω) ↔ ∃ f : Half Ω, Half.value Ω f = b

theorem Tube.trace_range {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Frame}
    (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hj : ∀ t ∈ Ioo 0 h, ∀ s ∈ circle, 1/2 ≤ jac (F s t)) : TraceRange Ω := by
  obtain ⟨a,ha,_⟩ := c.dial ho hb
  obtain ⟨_,_,hc,hx,hb'⟩ := c.bounded_lifts ho hb a ha hj
  intro b
  rw [Half.fourier c ha]
  exact ⟨fun ⟨_,hy⟩ => analyze (c.stokes ho hb) hc hx hb' hy,synthesize hx hb'⟩

theorem Polygon.trace_range (p : Polygon q Ω) (hq : 3 ≤ q) : TraceRange Ω := by
  obtain ⟨_,_,_,_,_,_,hf,⟨c⟩⟩ := polygon_charts q hq Ω p
  exact c.trace_range p.domain.1 p.domain.2 fun t ht s hs => (hf.2.2 t ht s hs).1.1

theorem Smooth.trace_range (s : Smooth Ω) : TraceRange Ω := by
  obtain ⟨_,_,_,hg,hu,hc⟩ := smooth_charts Ω s
  have hj : Continuous jac := by unfold jac; fun_prop
  obtain ⟨_,⟨c⟩,h⟩ := (hc.and (thin (hj.comp (jet_continuous hg)) (fun t => jet_base (hu t)))).exists
  exact c.trace_range s.1 s.2.1 h

end Steklov.Plane
