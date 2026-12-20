module

public import Steklov.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.LinearCombination

/-! Summation by parts passes the estimate for sharp cutoffs to symmetric translations.
The frequency cutoff is `m²*N`: first `m` is fixed and `N` tends to infinity. -/

@[expose] public section

noncomputable section

namespace Steklov

open Finset Real Filter
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : ℕ → H → H} {C : ℝ} {N : ℕ} {f g u v : H}

/-- `u` is the average of the translates of `f` by `±1/N` in arclength.
The shell condition is the elementary translation formula, with both signs of frequency. -/
structure Packet (P : ℕ → H → H) (C : ℝ) (N : ℕ) (f u : H) : Prop where
  low : ∀ k, ‖P k f‖ ≤ C
  high : ∀ k, ‖f - P k f‖ ≤ C
  tail : ∀ m : ℕ, 0 < m → ‖u - P (m ^ 2 * N) u‖ ≤ C / m
  shell : ∀ k : ℕ, P (k + 1) u - P k u = cos (↑(k + 1) / (N : ℝ)) • (P (k + 1) f - P k f)

private theorem summation (h0 : ∀ x, P 0 x = 0) (hf : Packet P C N f u)
    (hg : Packet P C N g v) (L : ℕ) :
    ⟪P L u, g⟫ - ⟪f, P L v⟫ = cos (L / (N : ℝ)) * defect (P L) f g +
      ∑ k ∈ range L, (cos (k / (N : ℝ)) - cos (↑(k + 1) / (N : ℝ))) * defect (P k) f g := by
  induction L with
  | zero => simp [h0, defect]
  | succ k ih =>
    have hx := congrArg (fun x => ⟪x, g⟫) (hf.shell k)
    have hy := congrArg (fun y => ⟪f, y⟫) (hg.shell k)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hx hy
    rw [sum_range_succ]
    unfold defect at ih ⊢
    linear_combination hx - hy + ih

private lemma cosine_step (N k : ℕ) :
    |cos (k / (N : ℝ)) - cos (↑(k + 1) / (N : ℝ))| ≤ (N : ℝ)⁻¹ := by
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← sub_div, Nat.cast_add, Nat.cast_one, sub_add_cancel_left, abs_div, abs_neg, abs_one,
    abs_of_nonneg (Nat.cast_nonneg N), one_div]

private lemma wave_bound (h0 : ∀ x, P 0 x = 0) (hf : Packet P C N f u) (hg : Packet P C N g v)
    (a : ℕ → ℝ) (ha : ∀ k, |defect (P k) f g| ≤ a k) (m : ℕ) (hm : 0 < m) :
    |⟪u, g⟫ - ⟪f, v⟫| ≤ a (m ^ 2 * N) + (N : ℝ)⁻¹ * ∑ k ∈ range (m ^ 2 * N), a k +
      2 * C ^ 2 / m := by
  let L := m ^ 2 * N
  have hb : |⟪P L u, g⟫ - ⟪f, P L v⟫| ≤ a L + (N : ℝ)⁻¹ * ∑ k ∈ range L, a k := by
    rw [summation h0 hf hg, Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (ha L)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (cosine_step N k) (ha k) (abs_nonneg _) (by positivity)
  have hfn : ‖f‖ ≤ C := by simpa only [h0, sub_zero] using hf.high 0
  have hgn : ‖g‖ ≤ C := by simpa only [h0, sub_zero] using hg.high 0
  have hC := (norm_nonneg _).trans hfn
  have ht : |⟪u - P L u, g⟫ - ⟪f, v - P L v⟫| ≤ 2 * C ^ 2 / m := by
    refine (abs_sub _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)).trans ?_)
    calc
      _ ≤ C / m * C + C * (C / m) := by
        gcongr
        · exact hf.tail m hm
        · exact hg.tail m hm
      _ = _ := by ring
  have he : ⟪u, g⟫ - ⟪f, v⟫ = (⟪P L u, g⟫ - ⟪f, P L v⟫) +
      (⟪u - P L u, g⟫ - ⟪f, v - P L v⟫) := by rw [inner_sub_left, inner_sub_right]; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hb ht)

private lemma average {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {D : ℕ} (hD : 0 < D) :
    Tendsto (fun N : ℕ => a (D * N) + (N : ℝ)⁻¹ * ∑ k ∈ range (D * N), a k) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => D * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hD) tendsto_id
  have hne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hh := (ha.comp hd).add ((ha.cesaro.comp hd).const_mul (D : ℝ))
  simpa only [Function.comp_def, Nat.cast_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul, mul_zero, add_zero] using hh

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {σ : ℕ → ℝ} {M : Modes H B}

/-- The smooth product law would force every such pair of packet families to have
vanishing translation defect, even though the probes change with the frequency. -/
theorem TraceSystem.wave_limit (S : TraceSystem M σ) (hs : Tendsto (ratio σ) atTop (𝓝 1))
    {f g u v : ℕ → H} (hf : ∀ N, 0 < N → Packet M.P C N (f N) (u N))
    (hg : ∀ N, 0 < N → Packet M.P C N (g N) (v N)) :
    Tendsto (fun N => ⟪u N, g N⟫ - ⟪f N, v N⟫) atTop (𝓝 0) := by
  let a (k : ℕ) := 2 * C ^ 2 * √(1 - ratio σ k ^ 2)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (((hs.pow 2).const_sub 1).sqrt.const_mul (2 * C ^ 2))
  have ht : Tendsto (fun m : ℕ => 2 * C ^ 2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
  have hlim := (average ha (pow_pos hm 2)).add_const (2 * C ^ 2 / (m : ℝ))
  rw [zero_add] at hlim
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds he)] with N hn hN
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (wave_bound M.zero (hf N hn) (hg N hn) a (fun k =>
    S.defect_le k _ _ ((hf N hn).low k) ((hf N hn).high k) ((hg N hn).low k) ((hg N hn).high k))
    m hm) hN

end Steklov
