module

public import Steklov.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two counting estimates. In the rectangle with `2*n` Fourier rows and
`m` eigenfunction columns, mass outside the rectangle pays for any difference
in the two dimensions. The weights come from the weak equation. -/

@[expose] public section

noncomputable section

namespace Steklov.TraceSystem

open Real Filter Finset Modes
open scoped Topology RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {D : Modes H B} {σ : ℕ → ℝ} (S : TraceSystem D σ)
  {w : Mode → ℝ} {c : ℝ}

include S

lemma entry_bound {i : Mode} {j : ℕ} {a : ℝ}
    (h : σ (j+1) ≤ a * (σ (j+1) - freq i) ^ 2) :
    S.entry i j ^ 2 ≤ a * ⟪S.energy j, D.err i⟫ ^ 2 := by
  apply le_of_mul_le_mul_left _ (S.pos j)
  rw [mul_left_comm _ a, S.moment, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma count_below (h : D.Full) (n m : ℕ) (hw : ∀ i, 0 ≤ w i)
    (he : Summable (fun i => w i * ‖D.err i‖ ^ 2)) (hc : 0 ≤ c)
    (gap : ∀ i ∉ band n, ∀ j < m, σ (j+1) ≤ c * w i * (σ (j+1) - freq i) ^ 2) :
    (m : ℝ) ≤ 2*n + c * ∑' i : ↑(↑(band n) : Set Mode)ᶜ, w i * ‖D.err i‖ ^ 2 := by
  let f (i : Mode) := ∑ j ∈ range m, S.entry i j ^ 2
  have hs : HasSum f (m : ℝ) := by
    simpa using hasSum_sum (s := range m) (fun j _ => S.column h j)
  have hl : ∑ i ∈ band n, f i ≤ 2 * (n : ℝ) := by
    have ha (i : Mode) (_ : i ∈ band n) : f i ≤ 1 :=
      ((S.row i).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq (S.row i).tsum_eq
    simpa using (band n).sum_le_card_nsmul f 1 ha
  have ht := hs.summable.sum_add_tsum_compl (s := band n)
  rw [← hs.tsum_eq, ← ht]
  apply add_le_add hl
  rw [← tsum_mul_left]
  apply (hs.summable.subtype _).tsum_le_tsum _ ((he.subtype _).mul_left c)
  intro i
  rw [Function.comp_apply, Function.comp_apply, ← mul_assoc]
  unfold f
  refine (Finset.sum_le_sum fun j hj => S.entry_bound (gap i i.property j (mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bessel S.energy.orthonormal _ _) (mul_nonneg hc (hw _))

lemma weighted_sum (m : ℕ) (hw : ∀ i, 0 ≤ w i)
    (he : Summable (fun i => w i * ‖D.err i‖ ^ 2)) :
    Summable (fun i => w i * S.tail m (D.err i)) :=
  he.of_nonneg_of_le (fun _ => mul_nonneg (hw _) (S.tail_nonneg _ _))
    (fun _ => mul_le_mul_of_nonneg_left (S.tail_le _ _) (hw _))

lemma count_above (h : D.Full) (n m : ℕ) (hw : ∀ i, 0 ≤ w i)
    (he : Summable (fun i => w i * ‖D.err i‖ ^ 2)) (hc : 0 ≤ c)
    (gap : ∀ i ∈ band n, ∀ j ≥ m, σ (j+1) ≤ c * w i * (σ (j+1) - freq i) ^ 2) :
    2*(n : ℝ) ≤ m + c * ∑' i, w i * S.tail m (D.err i) := by
  let f (j : ℕ) := ∑ i ∈ band n, S.entry i j ^ 2
  have hs : HasSum f (2*(n : ℝ)) := by
    simpa using hasSum_sum (s := band n) (fun i _ => S.row i)
  have hl : ∑ j ∈ range m, f j ≤ (m : ℝ) := by
    have ha (j : ℕ) (_ : j ∈ range m) : f j ≤ 1 :=
      ((S.column h j).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq
        (S.column h j).tsum_eq
    simpa using (range m).sum_le_card_nsmul f 1 ha
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m]
  apply add_le_add hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((S.weighted_sum m hw he).sum_le_tsum (band n)
      (fun _ _ => mul_nonneg (hw _) (S.tail_nonneg _ _))) hc)
  rw [Finset.mul_sum]
  refine hasSum_le ?_ ((summable_nat_add_iff m).mpr hs.summable).hasSum
    (hasSum_sum fun i _ => ((S.tail_sum m (D.err i)).mul_left (w i)).mul_left c)
  intro j
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  exact S.entry_bound (gap i hi _ (Nat.le_add_left m j))

/-- The weak equation puts a gap between pairs as soon as the weighted
sum of mode excesses is finite. No information on eigenvalue errors is assumed. -/
theorem pair_gap (h : D.Full) (he : Summable fun i => freq i ^ 2 * ‖D.err i‖ ^ 2) :
    ∀ᶠ n : ℕ in atTop, σ (2*n) < (n : ℝ) + 1/2 ∧ (n : ℝ) + 1/2 < σ (2*n+1) := by
  have hw (i) : 0 ≤ freq i ^ 2 := sq_nonneg _
  have ht := S.weighted_tails hw he
  have hm : Tendsto (fun n : ℕ => 2*n-1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n-1 by omega) tendsto_id
  filter_upwards [eventually_gt_atTop 0, (ht.comp hm).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/9)),
    (tail_zero he).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with n hn hs hb
  constructor
  · by_contra! hn'
    have hd : 2*n-1+1 = 2*n := by omega
    have hg (i) (hi : i ∈ band n) (j) (hj : 2*n-1 ≤ j) :
        σ (j+1) ≤ 9 * freq i ^ 2 * (σ (j+1) - freq i) ^ 2 := by
      have hl : freq i ≤ n := by
        unfold freq; exact_mod_cast (mem_band i n).mp hi
      have hu : (n : ℝ) + 1/2 ≤ σ (j+1) := hn'.trans (hd ▸ S.mono hj)
      have hk : 1 ≤ freq i := by simp [freq]
      have hp := S.pos j
      have h1 : σ (j+1) ≤ 3 * freq i * (σ (j+1) - freq i) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk)
          (show 0 ≤ σ (j+1) - freq i - 1/2 by linarith)]
      have hx := pow_le_pow_left₀ hp.le h1 2
      nlinarith
    have hcount := S.count_above h n (2*n-1) hw he (by norm_num) hg
    change (∑' i, freq i ^ 2 * S.tail (2*n-1) (D.err i)) < 1/9 at hs
    have hd' : ((2*n-1 : ℕ) : ℝ) + 1 = 2*n := by exact_mod_cast hd
    linarith
  · by_contra! hn'
    have hg (i) (hi : i ∉ band n) (j) (hj : j < 2*n+1) :
        σ (j+1) ≤ 4 * freq i ^ 2 * (σ (j+1) - freq i) ^ 2 := by
      have hl : (n : ℝ) + 1 ≤ freq i := by
        unfold freq; gcongr; exact le_of_not_gt (mt (mem_band _ _).mpr hi)
      have hu : σ (j+1) ≤ (n : ℝ) + 1/2 := (S.mono (Nat.le_of_lt_succ hj)).trans hn'
      have hk : 1 ≤ freq i := by simp [freq]
      have h1 : 1 ≤ 4 * (σ (j+1) - freq i) ^ 2 := by
        nlinarith [sq_nonneg (freq i - σ (j+1) - 1/2)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (freq i))]
    have hcount := S.count_below h n (2*n+1) hw he (by norm_num) hg
    push_cast at hcount
    linarith

end Steklov.TraceSystem
