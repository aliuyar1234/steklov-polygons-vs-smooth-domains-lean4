module

public import Steklov.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the ordinary product directly from summable mode excesses. This
proof is independent of the zeta proof and works without a Weyl law. -/

@[expose] public section

noncomputable section

namespace Steklov.TraceSystem

open Real Filter Finset Modes InnerProductSpace Module
open scoped Topology RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {D : Modes H B} {σ : ℕ → ℝ} (S : TraceSystem D σ)

private lemma restricted (n : ℕ) (z : H) (x : D.level n) :
    ⟪z, (x : H)⟫ = ⟪∑ i ∈ band n, ⟪z, D.v i⟫ • D.dual i, (x : H)⟫ := by
  let y := ∑ i ∈ band n, ⟪z, D.v i⟫ • D.dual i
  suffices ∀ u ∈ D.level n, ⟪z, u⟫ = ⟪y, u⟫ from this _ x.property
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    have hj : idx n j ∈ band n := mem_image_of_mem _ (mem_univ _)
    rw [Function.comp_apply, primitive, real_inner_smul_right, real_inner_smul_right]
    unfold y
    rw [sum_inner, sum_eq_single_of_mem _ hj]
    · have h : ‖D.tr (D.v (idx n j))‖ = 1 := D.ortho.1 _
      rw [real_inner_smul_left, D.dual_inner, real_inner_self_eq_norm_sq, h, one_pow, mul_one]
    · intro i _ hi
      rw [real_inner_smul_left, D.dual_inner,
        show ⟪D.tr (D.v i), D.tr (D.v (idx n j))⟫ = 0 from D.ortho.inner_eq_zero hi, mul_zero]
  | zero => simp
  | add _ _ _ _ h g => rw [inner_add_right, inner_add_right, h, g]
  | smul _ _ _ h => rw [real_inner_smul_right, real_inner_smul_right, h]

include S

private lemma low_bessel (n : ℕ) (b : OrthonormalBasis (Fin (2*n)) ℝ (D.level n)) (z : H) :
    ∑ j, ⟪z, (b j : H)⟫ ^ 2 ≤ (σ 1)⁻¹ * ∑ i ∈ band n, ⟪z, D.v i⟫ ^ 2 := by
  let y := ∑ i ∈ band n, ⟪z, D.v i⟫ • D.dual i
  let v := ∑ i ∈ band n, ⟪z, D.v i⟫ • (D.tr ∘ D.v) i
  have hy (x) : ⟪y, x⟫ = ⟪v, D.tr x⟫ := by
    simp only [y, v, sum_inner, real_inner_smul_left, D.dual_inner, Function.comp_apply]
  have hv := S.dual_norm 0 y v hy (by simp)
  rw [← real_inner_self_eq_norm_sq v] at hv
  unfold v at hv
  rw [D.ortho.inner_sum] at hv
  refine le_trans ?_ (show ‖y‖ ^ 2 ≤ _ by simpa only [sq, starRingEnd_apply, star_trivial] using hv)
  refine le_trans ?_ (bessel (b.orthonormal.comp_linearIsometry (D.level n).subtypeₗᵢ) univ y)
  exact le_of_eq (sum_congr rfl fun j _ => congrArg (· ^ 2)
    ((restricted n z (b j)).trans (real_inner_comm _ _)))

lemma loss_le (n : ℕ) :
    1 - ratio σ n ≤ (σ 1)⁻¹ * ∑ i ∈ band n, S.tail (2*n) (D.v i) := by
  let : FiniteDimensional ℝ (D.level n) := Module.Finite.of_basis (Basis.span (D.independent n))
  let b := gramSchmidtOrthonormalBasis (finrank_eq_card_basis (Basis.span (D.independent n)))
    (fun _ => (0 : D.level n))
  let x := (D.level n).subtypeₗᵢ ∘ b
  have hx : Orthonormal ℝ x := b.orthonormal.comp_linearIsometry _
  refine (sub_le_sub_left (S.cross_le_ratio n b) 1).trans
    ((projection_loss (S.first_ortho n) hx).trans ?_)
  have hz (j) : 1 - ∑ i, ⟪S.first n i, x j⟫ ^ 2 = S.tail (2*n) (x j) := by
    rw [S.tail_eq, hx.1 j, one_pow, ← Fin.sum_univ_eq_sum_range]; rfl
  simp_rw [hz]
  refine hasSum_le ?_ (hasSum_sum fun j _ => S.tail_sum (2*n) (x j))
    ((hasSum_sum fun i _ => S.tail_sum (2*n) (D.v i)).mul_left _)
  intro j
  exact low_bessel S n b _

private lemma leakage (n : ℕ) (hn : (n : ℝ) + 1/2 < σ (2*n+1)) (i : Mode) (hi : i ∈ band n) :
    S.tail (2*n) (D.v i) ≤ 9 * freq i ^ 2 * S.tail (2*n) (D.err i) := by
  refine hasSum_le ?_ (S.tail_sum _ _) ((S.tail_sum _ _).mul_left _)
  intro j
  let s := σ (j+2*n+1)
  have hk : freq i ≤ n := by unfold freq; exact_mod_cast (mem_band _ _).mp hi
  have hs : freq i + 1/2 < s := (add_le_add_left hk _).trans_lt
    (hn.trans_le (S.mono (Nat.le_add_left _ _)))
  have hp : 0 < s := S.pos _
  have h1 : 1 ≤ freq i := by simp [freq]
  have hc : s ≤ 3 * freq i * (s - freq i) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ s - freq i - 1/2 by linarith)]
  have hd : s * s ≤ 9 * freq i ^ 2 * (s - freq i) ^ 2 := by
    nlinarith [pow_le_pow_left₀ hp.le hc 2]
  rw [S.mode_entry, mul_pow, Real.sq_sqrt (S.pos _).le]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm s (9 * freq i ^ 2), S.moment, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

theorem product_of_excess [CompleteSpace B] (h : D.Full)
    (he : Summable fun i => freq i ^ 2 * ‖D.err i‖ ^ 2) : Tendsto (ratio σ) atTop (𝓝 1) := by
  have hw (i) : 0 ≤ freq i ^ 2 := sq_nonneg _
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have hl := (((S.weighted_tails hw he).comp ht).const_mul 9).const_mul (σ 1)⁻¹
  rw [mul_zero, mul_zero] at hl
  have hp := (S.pos 0).le
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hl
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (S.low_high n 0 0).1)
  filter_upwards [S.pair_gap h he] with n hn
  refine sub_le_comm.mp ((S.loss_le n).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp)))
  refine (sum_le_sum (S.leakage n hn.2)).trans ?_
  simp_rw [mul_assoc (9 : ℝ), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((S.weighted_sum _ hw he).sum_le_tsum _
    (fun _ _ => mul_nonneg (hw _) (S.tail_nonneg _ _))) (by norm_num)

end Steklov.TraceSystem
