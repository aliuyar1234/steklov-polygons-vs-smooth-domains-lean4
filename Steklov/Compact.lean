module

public import Steklov.Asymptotics
public import Steklov.Eigenbasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The variational comparison also implies compactness of the trace. The
estimate uses only finite sums and is valid before completing the energy space. -/

@[expose] public section

noncomputable section

namespace Steklov.Modes

open Real Finset Filter
open scoped Topology RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : Modes H B}

private def weight (D : Modes H B) (i : Mode) := (freq i ^ 2)⁻¹ * ‖D.err i‖^2

private def remainder (D : Modes H B) (n : ℕ) :=
  2/((n : ℝ)+1) + ∑' i : ↑(↑(band n) : Set Mode)ᶜ, weight D i

private lemma weight_pos (i : Mode) : 0 ≤ weight D i := by unfold weight; positivity

private lemma remainder_pos (n : ℕ) : 0 ≤ remainder D n :=
  add_nonneg (by positivity) (tsum_nonneg fun _ => weight_pos _)

private lemma cut_le {n : ℕ} {s : Finset Mode} {M : ℝ} (v d : Mode → H)
    (hb : ∀ i j, ⟪d i,v j⟫ = if i = j then 1 else 0)
    (hs : ∀ i ∈ s, i ∉ band n)
    (hw : ∑ i ∈ s, (freq i ^ 2)⁻¹ * ‖v i - freq i • d i‖^2 ≤ M) (c : Mode → ℝ) :
    ‖∑ i ∈ s, c i • d i‖^2 ≤ (2/((n:ℝ)+1)+M) * ∑ i ∈ s, c i ^ 2 := by
  let z := ∑ i ∈ s, c i • d i
  let y := ∑ i ∈ s, (c i / freq i) • (v i - freq i • d i)
  have hdiag (i : Mode) (hi : i ∈ s) : ⟪v i,z⟫ = c i := by
    unfold z
    rw [inner_sum, sum_eq_single_of_mem _ hi]
    · rw [real_inner_smul_right, real_inner_comm, hb, ite_eq_left rfl, mul_one]
    · intro j _ hj
      rw [real_inner_smul_right, real_inner_comm, hb, ite_eq_right hj, mul_zero]
  have hu : ‖z‖^2 + ⟪y,z⟫ ≤ (∑ i ∈ s, c i ^ 2) / ((n : ℝ)+1) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i ∈ s, c i • d i,z⟫ + ⟪∑ i ∈ s, (c i / freq i) • (v i - freq i • d i),z⟫ ≤ _
    rw [sum_inner, sum_inner, ← sum_add_distrib, sum_div]
    apply sum_le_sum
    intro i hi
    have hk := freq_pos i
    have hl : (n : ℝ)+1 ≤ freq i := by
      unfold freq; gcongr; exact le_of_not_gt (mt (mem_band _ _).mpr (hs i hi))
    rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, hdiag _ hi]
    exact le_trans (b := c i^2 / freq i) (le_of_eq (by field_simp; ring))
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hl)
  have hy : ‖y‖ ^ 2 ≤ (∑ i ∈ s, c i ^ 2) * M := by
    have hcs := sum_mul_sq_le_sq_mul_sq s (fun i => |c i|) (fun i => ‖v i - freq i • d i‖/freq i)
    have hle : ‖y‖ ≤ ∑ i ∈ s, |c i| * (‖v i - freq i • d i‖/freq i) := by
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (freq_pos i)]; ring
    refine ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs).trans ?_
    simp only [sq_abs, div_eq_inv_mul, mul_pow, inv_pow]
    exact mul_le_mul_of_nonneg_left hw (sum_nonneg fun _ _ => sq_nonneg _)
  have hi : -⟪y,z⟫ ≤ ‖y‖*‖z‖ := (neg_le_abs _).trans (norm_inner_le_norm (𝕜 := ℝ) y z)
  change ‖z‖^2 ≤ _
  rw [div_eq_mul_inv] at hu ⊢
  linarith [sq_nonneg (‖y‖-‖z‖)]

lemma dual_bessel {n : ℕ} {s : Finset Mode} {M : ℝ} (v d : Mode → H)
    (hb : ∀ i j, ⟪d i,v j⟫ = if i = j then 1 else 0)
    (hs : ∀ i ∈ s, i ∉ band n)
    (hw : ∑ i ∈ s, (freq i ^ 2)⁻¹ * ‖v i - freq i • d i‖^2 ≤ M) (x : H) :
    ∑ i ∈ s, ⟪d i,x⟫^2 ≤ (2/((n:ℝ)+1)+M) * ‖x‖^2 := by
  let c (i) := ⟪d i,x⟫
  let z := ∑ i ∈ s, c i • d i
  have ha : ⟪z,x⟫ = ∑ i ∈ s, c i^2 := by
    simp only [z, c, sum_inner, real_inner_smul_left, sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) z x) 2
  rw [ha, Real.norm_eq_abs, sq_abs, mul_pow] at h
  have hl := h.trans (mul_le_mul_of_nonneg_right (cut_le v d hb hs hw c) (sq_nonneg _))
  have hp := le_trans (sum_nonneg (fun _ _ => by positivity)) hw
  rcases (sum_nonneg (s := s) (fun i _ => sq_nonneg (c i))).eq_or_lt with hk|hk
  · exact hk.symm.le.trans (by positivity)
  · exact le_of_mul_le_mul_left (by rw [sq] at hl; convert hl using 1; ring) hk

private lemma finite_trace (he : Summable (weight D)) {n : ℕ} {s : Finset Mode}
    (hs : ∀ i ∈ s, i ∉ band n) (x : H) :
    ∑ i ∈ s, ⟪D.tr (D.v i),D.tr x⟫^2 ≤ remainder D n * ‖x‖^2 := by
  have hw : ∑ i ∈ s, weight D i ≤ ∑' i : ↑(↑(band n) : Set Mode)ᶜ, weight D i := by
    have h := he.sum_le_tsum (band n ∪ s) (fun i _ => weight_pos i)
    rw [sum_union (disjoint_left.mpr fun i hi hi' => hs i hi' hi),
      ← he.sum_add_tsum_compl (s := band n)] at h
    exact le_of_add_le_add_left h
  have hb (i j) : ⟪D.dual i,D.v j⟫ = if i = j then 1 else 0 := by
    rw [D.dual_inner]; exact orthonormal_iff_ite.mp D.ortho i j
  simpa only [D.dual_inner,remainder] using dual_bessel D.v D.dual hb hs hw x

private def part (D : Modes H B) (n : ℕ) : H →L[ℝ] B :=
  ∑ i : Fin (2*n), (innerSL ℝ (D.dual (idx n i))).smulRight (D.tr (D.v (idx n i)))

private lemma part_apply (n : ℕ) (x : H) : part D n x = D.tr (D.P n x) := by
  simp only [part, P, map_sum, map_smul, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, D.dual_inner]

private lemma part_compact (D : Modes H B) (n : ℕ) : IsCompactOperator (part D n) := by
  unfold part
  induction (univ : Finset (Fin (2*n))) using Finset.induction_on with
  | empty => rw [sum_empty]; exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have hid : IsCompactOperator (id : ℝ → ℝ) := isCompactOperator_id
    exact ((hid.comp_clm (innerSL ℝ (D.dual (idx n i)))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (D.tr (D.v (idx n i))))).add ih

private lemma trace_error (h : D.Full) (he : Summable (weight D)) (n : ℕ) (x : H) :
    ‖D.tr x - part D n x‖ ≤ √(remainder D n) * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_sqrt (remainder_pos _)]
  refine hasSum_le_of_sum_le (h _) fun s => ?_
  rw [part_apply]
  simp only [inner_sub_right, project]
  let r := s \ band n
  refine le_trans (b := ∑ i ∈ r, ⟪D.tr (D.v i),D.tr x⟫^2) ?_
    (finite_trace he (fun i hi => (mem_sdiff.mp hi).2) x)
  rw [← sum_subset (sdiff_subset (t := band n)) (by
    intro i hi hi'
    have h' := (mem_band i n).mp (by by_contra hn; exact hi' (mem_sdiff.mpr ⟨hi,hn⟩))
    simp [h'])]
  exact (sum_congr rfl fun i hi => by simp [mt (mem_band i n).mpr (mem_sdiff.mp hi).2]).le

theorem PairBound.compact [CompleteSpace B] {q : ℕ} (hb : D.PairBound q) (h : D.Full) :
    IsCompactOperator D.tr := by
  have he : Summable (weight D) := hb.rough_sum
  let T := D.tr.mkContinuous √(remainder D 0) (fun x => by
    simpa only [part_apply, D.zero, map_zero, sub_zero] using trace_error h he 0 x)
  have ht : Tendsto (fun n => √(remainder D n)) atTop (𝓝 0) := by
    have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).add (tail_zero he)
    simpa only [remainder, ← mul_div_assoc, mul_one, mul_zero, zero_add, sqrt_zero] using h₁.sqrt
  have hc : Tendsto (part D) atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [norm_sub_rev]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (trace_error h he n)
  exact isCompactOperator_of_tendsto hc (Eventually.of_forall (part_compact D))

end Steklov.Modes
