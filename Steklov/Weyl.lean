module

public import Steklov.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weyl's constant from a square-summability criterion on the boundary
primitives. A uniform O(1) bound on the pair excess suffices, even at corners. -/

@[expose] public section

noncomputable section

namespace Steklov.TraceSystem

open Real Filter Finset Modes
open scoped Topology

private lemma far_below {s k t e : ℝ} (hk : 0 < k) (ht : 0 < t)
    (he : 0 < e) (he' : e ≤ 1/4) (hl : (1/2-e/2)*t ≤ k) (hu : s ≤ (1/2-e)*t) :
    s ≤ t / e ^ 2 * (k ^ 2)⁻¹ * (s-k) ^ 2 := by
  have hr : e*k ≤ k-s := by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-e by linarith),
      mul_nonneg (sq_nonneg e) ht.le]
  have hc : s ≤ t := hu.trans (mul_le_of_le_one_left ht.le (by linarith))
  have hd := mul_le_mul hc (pow_le_pow_left₀ (mul_pos he hk).le hr 2) (sq_nonneg _) ht.le
  field_simp
  linarith

private lemma far_above {s k t e : ℝ} (hs : 0 < s) (hk : 0 < k) (ht : 0 < t)
    (he : 0 < e) (he' : e ≤ 1/4) (hl : (1/2+e)*t ≤ s) (hu : k ≤ (1/2+e/2)*t) :
    s ≤ 4*t / e ^ 2 * (k ^ 2)⁻¹ * (s-k) ^ 2 := by
  have hr : e*s ≤ 2*(s-k) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2-e by linarith),
      mul_nonneg (mul_nonneg he.le (show 0 ≤ 1/2-e by linarith)) ht.le]
  have h1 : k ≤ s := by nlinarith
  have h2 : k ≤ t := hu.trans (mul_le_of_le_one_left ht.le (by linarith))
  have hc := mul_le_mul h1 h2 hk.le hs.le
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos he hs).le hr 2) ht.le
  field_simp
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ s*e^2 by positivity)]

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {D : Modes H B} {σ : ℕ → ℝ} (S : TraceSystem D σ)

include S in
theorem weyl_of_excess (h : D.Full) (he : Summable fun i => (freq i ^ 2)⁻¹ * ‖D.err i‖ ^ 2) :
    Tendsto (fun j : ℕ => σ (j+1) / ((j : ℝ)+1)) atTop (𝓝 (1/2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e := min ε (1/4)
  have hp : 0 < e := lt_min hε (by norm_num)
  have hq : e ≤ 1/4 := min_le_right _ _
  have hw (i) : 0 ≤ (freq i ^ 2)⁻¹ := by positivity
  have ht : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hn := tendsto_nat_floor_atTop.comp
    (ht.const_mul_atTop (show 0 < 1/2-e/2 by linarith))
  filter_upwards [((tail_zero he).comp hn).eventually (gt_mem_nhds (by positivity : 0 < e^3)),
    (S.weighted_tails hw he).eventually (gt_mem_nhds (by positivity : 0 < e^3/8)),
    ht.eventually (eventually_gt_atTop (2/e))] with j ha hb hj
  let t := (j : ℝ) + 1
  have ht' : 0 < t := by unfold t; positivity
  rw [Real.dist_eq]
  refine lt_of_lt_of_le (b := e) ?_ (min_le_left _ _)
  rw [abs_lt]
  constructor
  · suffices (1/2-e)*t < σ (j+1) by linarith [(lt_div_iff₀ ht').mpr this]
    by_contra! hs
    let n := ⌊(1/2-e/2)*t⌋₊
    have hg (i) (hi : i ∉ band n) (l) (hl : l < j+1) :
        σ (l+1) ≤ t/e^2 * (freq i ^ 2)⁻¹ * (σ (l+1) - freq i) ^ 2 := by
      refine far_below (freq_pos i) ht' hp hq ?_ ((S.mono (Nat.le_of_lt_succ hl)).trans hs)
      have hi' : n ≤ i.2 := le_of_not_gt (mt (mem_band _ _).mpr hi)
      exact (Nat.lt_floor_add_one _).le.trans (add_le_add_left (Nat.cast_le.mpr hi') _)
    have hu := S.count_below h n (j+1) hw he (by positivity) hg
    let r := ∑' i : ↑(↑(band n) : Set Mode)ᶜ, (freq i ^ 2)⁻¹ * ‖D.err i‖ ^ 2
    have hr : t/e^2 * r < t*e := calc
      _ < t/e^2 * e^3 := mul_lt_mul_of_pos_left ha (by positivity)
      _ = _ := by field_simp
    push_cast at hu
    change t ≤ 2*(n : ℝ) + t/e^2 * r at hu
    have hn' : (n : ℝ) ≤ (1/2-e/2)*t := Nat.floor_le (mul_nonneg (by linarith) ht'.le)
    linarith
  · suffices σ (j+1) < (1/2+e)*t by linarith [(div_lt_iff₀ ht').mpr this]
    by_contra! hs
    let n := ⌊(1/2+e/2)*t⌋₊
    have hg (i) (hi : i ∈ band n) (l) (hl : j ≤ l) :
        σ (l+1) ≤ 4*t/e^2 * (freq i ^ 2)⁻¹ * (σ (l+1) - freq i) ^ 2 := by
      refine far_above (S.pos l) (freq_pos i) ht' hp hq (hs.trans (S.mono hl)) ?_
      have hi' : freq i ≤ n := by unfold freq; exact_mod_cast (mem_band _ _).mp hi
      exact hi'.trans (Nat.floor_le (by positivity))
    have hu := S.count_above h n j hw he (by positivity) hg
    let r := ∑' i, (freq i ^ 2)⁻¹ * S.tail j (D.err i)
    have hr : 4*t/e^2 * r < t*e/2 := calc
      _ < 4*t/e^2 * (e^3/8) := mul_lt_mul_of_pos_left hb (by positivity)
      _ = _ := by field_simp; norm_num
    have hn' : (1/2+e/2)*t < n+1 := Nat.lt_floor_add_one _
    have ht'' : 2 < t * e := (div_lt_iff₀ hp).mp hj
    linarith [show t = (j : ℝ) + 1 from rfl]

end Steklov.TraceSystem
