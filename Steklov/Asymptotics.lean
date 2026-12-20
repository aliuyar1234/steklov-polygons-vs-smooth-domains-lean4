module

public import Steklov.Product
public import Steklov.Weyl
public import Steklov.Smooth
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From a non-spectral estimate on a pair of trial functions to the ordered,
twofold asymptotic with fourth-order error. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real Finset Filter Modes
open scoped Topology RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : Modes H B} {σ : ℕ → ℝ}

lemma summable_freq : Summable fun i => (freq i ^ 2)⁻¹ := by
  refine (summable_prod_of_nonneg (fun i => inv_nonneg.mpr (sq_nonneg (freq i)))).mpr
    ⟨fun a => ?_, (hasSum_fintype _).summable⟩
  simpa only [freq, one_div, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

/-- `q = 0` for the polygon, `q = 9` for the smooth collar. Both bounds
involve only Dirichlet energies of the given boundary modes. -/
def PairEstimate (v : Mode → H) (q : ℕ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
  ‖v (0,k)‖ ^ 2 + ‖v (1,k)‖ ^ 2 ≤ 2*((k : ℝ)+1) + C/((k : ℝ)+1)^q

def Modes.PairBound (D : Modes H B) (q : ℕ) := PairEstimate D.v q

lemma Modes.PairBound.excess {q : ℕ} (h : D.PairBound q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖D.err i‖ ^ 2 ≤ C / freq i ^ q := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,fun ⟨a,k⟩ => ?_⟩
  rw [D.err_sq, freq]
  linarith [h k]

lemma Modes.PairBound.rough_sum {q : ℕ} (h : D.PairBound q) :
    Summable fun i => (freq i ^ 2)⁻¹ * ‖D.err i‖ ^ 2 := by
  obtain ⟨C,hc,h⟩ := h.excess
  refine (summable_freq.mul_right C).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have hk : 1 ≤ freq i := by simp [freq]
  exact mul_le_mul_of_nonneg_left ((h i).trans (div_le_self hc (one_le_pow₀ hk))) (by positivity)

lemma Modes.PairBound.smooth_sum (h : D.PairBound 9) :
    Summable fun i => freq i ^ 2 * ‖D.err i‖ ^ 2 := by
  obtain ⟨C,hc,h⟩ := h.excess
  refine (summable_freq.mul_right C).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have hk : 1 ≤ freq i := by simp [freq]
  have hp := freq_pos i
  exact (mul_le_mul_of_nonneg_left ((h i).trans
    (div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_right₀ hk (by decide : 4 ≤ 9))))
      (sq_nonneg _)).trans_eq (by field_simp)

namespace TraceSystem

variable (S : TraceSystem D σ)

include S

private lemma near_disk (h : D.Full) (he : Summable fun i => freq i ^ 2 * ‖D.err i‖ ^ 2) :
    ∀ᶠ j : ℕ in atTop, disk j - 1/2 < σ (j+1) ∧ σ (j+1) < disk j + 1/2 := by
  have ht : Tendsto (fun j : ℕ => j / 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with j hj using by omega
  have ht' : Tendsto (fun j : ℕ => j / 2 + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) ht
  filter_upwards [ht.eventually (S.pair_gap h he), ht'.eventually (S.pair_gap h he)] with j ha hb
  have hx := ha.2.trans_le (S.mono (show 2*(j/2) ≤ j by omega))
  have hy : σ (j+1) < ((j/2+1 : ℕ) : ℝ) + 1/2 := by
    refine (S.mono (show j ≤ 2*(j/2)+1 by omega)).trans_lt ?_
    change σ (2*(j/2)+1+1) < _
    rw [show 2*(j/2)+1+1 = 2*(j/2+1) by omega]; exact hb.1
  unfold disk
  push_cast at hy
  constructor <;> linarith

private lemma outside (j : ℕ) (hl : disk j - 1/2 < σ (j+1)) (hu : σ (j+1) < disk j + 1/2)
    (i : Mode) (hi : i.2 ≠ j/2) :
    S.entry i j ^ 2 ≤ 9 * (freq i ^ 2 * S.tail j (D.err i)) := by
  have hp := S.pos j
  have hk : 1 ≤ freq i := by simp [freq]
  have hb : σ (j+1) ≤ 9 * freq i ^ 2 * (σ (j+1) - freq i)^2 := by
    rcases lt_or_gt_of_ne hi with h | h
    · have hd : freq i + 1 ≤ disk j := by unfold freq disk; exact_mod_cast Nat.succ_le_succ h
      have hs : σ (j+1) ≤ 3 * freq i * (σ (j+1) - freq i) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ σ (j+1)-freq i-1/2 by linarith)]
      nlinarith [pow_le_pow_left₀ hp.le hs 2]
    · have hd : disk j + 1 ≤ freq i := by unfold freq disk; exact_mod_cast Nat.succ_le_succ h
      have hs : 1 ≤ 9 * (σ (j+1) - freq i)^2 := by
        nlinarith [sq_nonneg (freq i - σ (j+1) - 1/2)]
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (freq i))]
  rw [← mul_assoc]
  refine (S.entry_bound hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs := (S.tail_sum j (D.err i)).summable.le_tsum 0 (fun _ _ => sq_nonneg _)
  simpa only [zero_add, tail] using hs

/-- Each late eigenfunction has at least half of its boundary mass in its
own sine-cosine pair. The basis inside a multiple eigenspace is arbitrary. -/
lemma pair_mass (h : D.Full) (he : Summable fun i => freq i ^ 2 * ‖D.err i‖ ^ 2) :
    ∀ᶠ j : ℕ in atTop, 1/2 ≤ S.entry (0,j/2) j ^ 2 + S.entry (1,j/2) j ^ 2 := by
  have hw (i) : 0 ≤ freq i ^ 2 := sq_nonneg _
  filter_upwards [S.near_disk h he, (S.weighted_tails hw he).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/18))] with j hj ht
  let p : Finset Mode := {(0,j/2), (1,j/2)}
  have hs := S.column h j
  have hp := (hs.summable.sum_add_tsum_compl (s := p)).trans hs.tsum_eq
  have hb : ∑' i : ↑(↑p : Set Mode)ᶜ, S.entry i j ^ 2 ≤
      9 * ∑' i, freq i ^ 2 * S.tail j (D.err i) := by
    have hv := (S.weighted_sum j hw he).mul_left 9
    rw [← tsum_mul_left]
    refine le_trans ?_ (hv.tsum_subtype_le _ (↑p : Set Mode)ᶜ (fun i =>
      mul_nonneg (by norm_num) (mul_nonneg (hw i) (S.tail_nonneg _ _))))
    refine (hs.summable.subtype _).tsum_le_tsum ?_ (hv.subtype _)
    intro i
    apply S.outside j hj.1 hj.2
    intro hi
    apply i.property
    have ha : i.val.1 = 0 ∨ i.val.1 = 1 := by omega
    simp only [p, Finset.mem_coe, mem_insert, mem_singleton]
    exact ha.imp (fun h => Prod.ext h hi) (fun h => Prod.ext h hi)
  have hf : ∑ i ∈ p, S.entry i j ^ 2 = S.entry (0,j/2) j ^ 2 + S.entry (1,j/2) j ^ 2 := by
    simp [p]
  linarith

theorem fourth_order (h : D.Full) (hb : D.PairBound 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, |σ (j+1) - disk j| ≤ C / ((j : ℝ)+1)^4 := by
  obtain ⟨C,hc,hC⟩ := hb.excess
  refine ⟨16 * √(8*C), by positivity, ?_⟩
  filter_upwards [S.pair_mass h hb.smooth_sum, S.near_disk h hb.smooth_sum] with j hm hj
  have hd : 1 ≤ disk j := by simp [disk]
  have hp : 0 < disk j := by linarith
  have he (a : Fin 2) : (σ (j+1) - disk j)^2 * S.entry (a,j/2) j ^ 2 ≤ 2*C / disk j^8 := by
    let i : Mode := (a,j/2)
    have hi := ((S.parseval (D.err i)).summable.le_tsum j (fun _ _ => sq_nonneg _)).trans_eq
      (S.parseval (D.err i)).tsum_eq
    rw [show disk j = freq i from rfl, ← S.moment]
    have hk : 0 < freq i := freq_pos _
    exact (mul_le_mul (show σ (j+1) ≤ 2 * freq i by change σ (j+1) ≤ 2*disk j; linarith [hj.2])
      (hi.trans (hC i)) (sq_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hs : (σ (j+1) - disk j)^2 ≤ 8*C / disk j^8 := by
    have hx := mul_le_mul_of_nonneg_left hm (sq_nonneg (σ (j+1) - disk j))
    rw [show 8*C / disk j^8 = 4*(2*C / disk j^8) by ring]
    linarith [he 0, he 1]
  have hl : (j : ℝ)+1 ≤ 2 * disk j := by unfold disk; exact_mod_cast (show j+1 ≤ 2*(j/2+1) by omega)
  calc
    _ ≤ √(8*C) / disk j^4 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, div_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      exact hs
    _ = 16 * √(8*C) / (2 * disk j)^4 := by ring
    _ ≤ _ := by gcongr

end TraceSystem
end Steklov
