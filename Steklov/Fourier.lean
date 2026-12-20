module

public import Steklov.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Energy bounds for the probes from the trace inequality, two Parseval
bounds and the action of the shifts on individual Fourier coefficients. -/

@[expose] public section

noncomputable section

namespace Steklov

open Finset Real
open scoped RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : Modes H B}

def midpoint (x y : H) : H := (2 : ℝ)⁻¹ • (x + y)

/-- The positive frequency `j+1`, normalized for the measure `ds/(2π)`. -/
def Modes.coeff (D : Modes H B) (j : ℕ) : H →ₗ[ℝ] ℂ where
  toFun x := (↑⟪D.tr (D.v (0, j)), D.tr x⟫ - Complex.I * ↑⟪D.tr (D.v (1, j)), D.tr x⟫) /
    (2 * ↑(√π))
  map_add' x y := by simp [inner_add_right]; ring
  map_smul' r x := by simp [real_inner_smul_right, Complex.real_smul]; ring

lemma Modes.coeff_P (D : Modes H B) (j k : ℕ) (h : H) :
    D.coeff j (D.P k h) = if j < k then D.coeff j h else 0 := by
  by_cases h' : j < k <;> simp [coeff, D.project, h']

/-- Upper trace inequality, expressed in terms of finite partial sums. -/
structure Arclength (D : Modes H B) where
  A : ℝ
  pos : 0 < A
  energy : ∀ h R, (∀ n, ∑ j ∈ range n, (↑(j + 1) : ℝ) * ‖D.coeff j h‖ ^ 2 ≤ R) →
    ‖h‖ ^ 2 ≤ A * R

lemma Arclength.separates (a : Arclength D) (x y : H)
    (h : ∀ j, D.coeff j x = D.coeff j y) : x = y := by
  have he := a.energy (x - y) 0 (fun n => by simp [h])
  rw [mul_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))

/-- `y(s) = f(s+1/N)` and `z(s) = f(s-1/N)`. Only the central function
needs size estimates. The same `M` works for every `N` at fixed width. -/
structure Translates (a : Arclength D) (M : ℝ) (N : ℕ) (f y z : H) : Prop where
  l2 : ∀ n, ∑ j ∈ range n, ‖D.coeff j f‖ ^ 2 ≤ M / N
  derivative : ∀ n, ∑ j ∈ range n, (↑(j + 1) : ℝ) ^ 2 * ‖D.coeff j f‖ ^ 2 ≤ M * N
  plus : ∀ j, D.coeff j y =
    Complex.exp (↑(↑(j + 1) / (N : ℝ)) * Complex.I) * D.coeff j f
  minus : ∀ j, D.coeff j z =
    Complex.exp (-↑(↑(j + 1) / (N : ℝ)) * Complex.I) * D.coeff j f

variable {a : Arclength D} {M : ℝ} {N : ℕ} {f y z : H}

private lemma Translates.control (t : Translates a M N f y z) (hN : 0 < N) (g : H)
    (hg : ∀ j, ‖D.coeff j g‖ ≤ ‖D.coeff j f‖) : ‖g‖ ≤ √(a.A * (2 * M)) := by
  have hn : (0 : ℝ) < N := by positivity
  apply Real.le_sqrt_of_sq_le
  apply a.energy
  intro n
  calc
    _ ≤ ∑ j ∈ range n, (N * ‖D.coeff j f‖ ^ 2 +
        (↑(j + 1) : ℝ) ^ 2 * ‖D.coeff j f‖ ^ 2 / N) := by
      refine sum_le_sum fun j _ => ?_
      have hw (x : ℝ) : x ≤ N + x ^ 2 / N := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hn]
        nlinarith [sq_nonneg (x - N)]
      calc
        _ ≤ (N + (↑(j + 1) : ℝ) ^ 2 / N) * ‖D.coeff j f‖ ^ 2 := by
          gcongr
          · apply hw
          · exact hg j
        _ = _ := by ring
    _ ≤ (N : ℝ) * (M / N) + (M * N) / N := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div]
      exact add_le_add (mul_le_mul_of_nonneg_left (t.l2 n) hn.le)
        (div_le_div_of_nonneg_right (t.derivative n) hn.le)
    _ = _ := by rw [mul_div_cancel₀ _ hn.ne', mul_div_cancel_right₀ _ hn.ne', two_mul]

private lemma Translates.cosine (t : Translates a M N f y z) (j : ℕ) :
    D.coeff j (midpoint y z) = (cos (↑(j + 1) / (N : ℝ)) : ℂ) * D.coeff j f := by
  rw [midpoint, map_smul, map_add, Complex.real_smul, t.plus, t.minus,
    Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

private lemma Translates.tail (t : Translates a M N f y z) (hN : 0 < N) (m : ℕ) (hm : 0 < m) :
    ‖midpoint y z - D.P (m ^ 2 * N) (midpoint y z)‖ ≤ √(a.A * (2 * M)) / m := by
  have hn : (0 : ℝ) < N := by positivity
  have hM : 0 ≤ M := by
    have h : 0 ≤ M * (N : ℝ) := by simpa using t.derivative 0
    exact nonneg_of_mul_nonneg_left h hn
  have ha := a.pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, sq_sqrt (by positivity), mul_div_assoc]
  apply a.energy
  intro n
  calc
    _ ≤ ∑ j ∈ range n, (↑(j + 1) : ℝ) ^ 2 * ‖D.coeff j f‖ ^ 2 / ((m : ℝ) ^ 2 * N) := by
      refine sum_le_sum fun j _ => ?_
      rw [map_sub, D.coeff_P]
      split
      · rw [sub_self, norm_zero, zero_pow (by decide), mul_zero]; positivity
      next hj =>
        rw [sub_zero, t.cosine, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hcos := mul_le_of_le_one_left (norm_nonneg (D.coeff j f))
          (abs_cos_le_one (↑(j + 1) / (N : ℝ)))
        have hk : (m : ℝ) ^ 2 * N ≤ (↑(j + 1) : ℝ) := by
          exact_mod_cast (show m ^ 2 * N ≤ j + 1 by omega)
        rw [le_div_iff₀ (by positivity)]
        calc
          _ ≤ (↑(j + 1) : ℝ) * ‖D.coeff j f‖ ^ 2 * ↑(j + 1) := by gcongr
          _ = _ := by ring
    _ ≤ (M * N) / ((m : ℝ) ^ 2 * N) := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (t.derivative n) (by positivity)
    _ ≤ _ := by rw [mul_div_mul_right _ _ hn.ne']; gcongr; linarith

theorem Translates.packet (t : Translates a M N f y z) (hN : 0 < N) :
    Packet D.P √(a.A * (2 * M)) N f (midpoint y z) where
  low k := t.control hN _ fun j => by rw [D.coeff_P]; split <;> simp
  high k := t.control hN _ fun j => by rw [map_sub, D.coeff_P]; split <;> simp
  tail := t.tail hN
  shell k := by
    apply a.separates
    intro j
    simp only [map_sub, map_smul, D.coeff_P, Complex.real_smul]
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.trans (Nat.lt_succ_self k)]
    · subst j; simp [t.cosine]
    · simp [not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]

end Steklov
