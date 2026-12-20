module

public import Steklov.Secant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit inverse of the three linear pieces. The positive part
`excess w` measures the distance in the parameter beyond the right
seam. Using it and its reflection makes the inverse Lipschitz even
as a function on the ambient plane. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Bend

open Complex
open scoped ComplexConjugate

def excess (c : Bend) (a : ℝ) (w : ℂ) := max 0 (-(c.D a*w.re)-c.A a*w.im)

def back (c : Bend) (a : ℝ) (w : ℂ) : ℂ :=
  ⟨(-a*w.im + c.r*(c.excess a (conj w) - c.excess a w)) / c.D a,
    (w.re - c.r*(c.excess a w + c.excess a (conj w))) / c.A a⟩

def Inside (c : Bend) (w : ℂ) : Prop := c.r * |w.im| < c.m * w.re

lemma back_conj (c : Bend) (a : ℝ) (w : ℂ) : c.back a (conj w) = -conj (c.back a w) := by
  apply Complex.ext <;> simp only [back,neg_re,neg_im,conj_re,conj_im,starRingEnd_self_apply] <;> ring

@[simp] lemma back_zero (c : Bend) (a : ℝ) : c.back a 0 = 0 := by
  apply Complex.ext <;> simp [back,excess]

variable {a : ℝ} {c : Bend} {z w : ℂ}

@[simp] lemma inside_conj : c.Inside (conj w) ↔ c.Inside w := by simp [Inside]

lemma Inside.pos (hw : c.Inside w) : 0 < w.re :=
  pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg c.hr (abs_nonneg _)) hw) c.hm.le

private lemma back_center (hw : |c.A a*w.im| ≤ c.D a*w.re) :
    c.back a w = ⟨-a*w.im/c.D a,w.re/c.A a⟩ := by
  rw [abs_le] at hw
  have h₁ : c.excess a w = 0 := max_eq_left (by linarith)
  have h₂ : c.excess a (conj w) = 0 := max_eq_left (by rw [conj_re,conj_im]; linarith)
  simp only [back,h₁,h₂,sub_zero,add_zero,mul_zero]

private lemma Wide.back_right (h : c.Wide a) (hw : 0 ≤ w.re)
    (hs : c.A a*w.im ≤ -(c.D a*w.re)) :
    c.back a w = ⟨c.r*w.re-c.m*w.im,c.m*w.re+c.r*w.im⟩ := by
  have h₁ : c.excess a w = -(c.D a*w.re)-c.A a*w.im := max_eq_right (sub_nonneg.mpr hs)
  have h₂ : c.excess a (conj w) = 0 := max_eq_left (by
    rw [conj_re,conj_im]; linarith [mul_nonneg h.hD.le hw])
  apply Complex.ext <;> simp only [back,h₁,h₂,zero_sub,add_zero]
  · rw [div_eq_iff h.hD.ne']; linear_combination w.im * c.mD a
  · rw [div_eq_iff h.hA.ne']; linear_combination -w.re * c.mA a

private lemma Wide.from_center (h : c.Wide a) (hs : |z.re| ≤ a*z.im) :
    c.back a (splice a c.line z) = z ∧ (0 < z.im → c.Inside (splice a c.line z)) := by
  have hn := h.pos
  have hl := h.hD
  have hr := h.hA
  have he : |(c.middle a z).im| ≤ c.D a*z.im := by
    simp only [middle,abs_mul,abs_neg,abs_of_pos (div_pos hl hn)]
    exact (mul_le_mul_of_nonneg_left hs (div_pos hl hn).le).trans_eq (by field_simp)
  rw [h.central hs,back_center (show |c.A a*(c.middle a z).im| ≤ c.D a*(c.middle a z).re by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left he hr.le).trans_eq (by simp only [middle]; ring))]
  constructor
  · apply Complex.ext <;> simp only [middle] <;> field_simp
  · intro hp
    refine (mul_le_mul_of_nonneg_left he c.hr).trans_lt ?_
    simp only [middle,← mul_assoc,c.mA]
    linarith

private lemma Wide.from_right (h : c.Wide a) (ht : 0 ≤ z.im) (hs : a*z.im ≤ z.re) :
    c.back a (splice a c.line z) = z ∧ (0 < z.im → c.Inside (splice a c.line z)) := by
  let w := c.lower*z
  have hw : 0 ≤ w.re := by
    simp only [w,lower,mul_re,neg_mul,sub_neg_eq_add]
    exact add_nonneg (mul_nonneg c.hr ((mul_nonneg h.pos.le ht).trans hs)) (mul_nonneg c.hm.le ht)
  have he : c.D a*w.re + c.A a*w.im = a*z.im-z.re := by
    simp only [w,lower,mul_re,mul_im,D,A]
    linear_combination (a*z.im-z.re) * c.sq
  have hh : c.A a*w.im ≤ -(c.D a*w.re) := by linarith
  rw [h.right ht hs,h.back_right hw hh]
  constructor
  · apply Complex.ext <;> simp only [w,lower,mul_re,mul_im]
    · linear_combination z.re * c.sq
    · linear_combination z.im * c.sq
  · intro hp
    have hi : w.im ≤ 0 := nonpos_of_mul_nonpos_right
      (hh.trans (neg_nonpos.mpr (mul_nonneg h.hD.le hw))) h.hA
    change c.r*|w.im| < c.m*w.re
    rw [abs_of_nonpos hi]
    have hu : c.m*w.re+c.r*w.im = z.im := by
      simp only [w,lower,mul_re,mul_im]; linear_combination z.im * c.sq
    linarith

theorem Wide.undo (h : c.Wide a) (ht : 0 ≤ z.im) :
    c.back a (splice a c.line z) = z ∧ (0 < z.im → c.Inside (splice a c.line z)) := by
  rcases le_or_gt |z.re| (a*z.im) with hs|hs
  · exact h.from_center hs
  rcases lt_abs.mp hs with hs|hs
  · exact h.from_right ht hs.le
  have h' := h.from_right (z := -conj z) (by simpa) (by simpa using hs.le)
  simpa only [reflect,back_conj,neg_inj,(conj : ℂ →+* ℂ).injective.eq_iff,
    neg_im,conj_im,neg_neg,inside_conj] using h'

private lemma Wide.to_right (h : c.Wide a) (hw : c.Inside w)
    (hs : c.A a*w.im ≤ -(c.D a*w.re)) :
    splice a c.line (c.back a w) = w ∧ 0 < (c.back a w).im := by
  have ht : 0 < c.m*w.re+c.r*w.im := by
    have hh := (mul_le_mul_of_nonneg_left (neg_le_abs w.im) c.hr).trans_lt hw
    linarith
  rw [h.back_right hw.pos.le hs]
  refine ⟨?_,ht⟩
  rw [h.right (show 0 ≤ (⟨c.r*w.re-c.m*w.im,c.m*w.re+c.r*w.im⟩:ℂ).im from ht.le)
    (by simp only [D,A] at hs; dsimp; linarith)]
  apply Complex.ext <;> simp only [lower,mul_re,mul_im]
  · linear_combination w.re * c.sq
  · linear_combination w.im * c.sq

theorem Wide.onto (h : c.Wide a) (hw : c.Inside w) :
    splice a c.line (c.back a w) = w ∧ 0 < (c.back a w).im := by
  rcases le_or_gt |c.A a*w.im| (c.D a*w.re) with hs|hs
  · rw [back_center hs]
    have ha := h.pos
    have hd := h.hD
    have hA := h.hA
    refine ⟨?_,div_pos hw.pos hA⟩
    rw [h.central (by
      simp only [abs_div,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos hd]
      rw [abs_mul,abs_of_pos hA] at hs
      field_simp; linarith)]
    apply Complex.ext <;> simp only [middle] <;> field_simp
  rcases lt_abs.mp hs with hs|hs
  · have h' := h.to_right (inside_conj.mpr hw) (by rw [conj_im,conj_re]; linarith)
    simpa [back_conj,reflect,(conj : ℂ →+* ℂ).injective.eq_iff] using h'
  · exact h.to_right hw (by linarith)

end Steklov.Plane.Bend
