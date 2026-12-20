module

public import Steklov.Corners
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The collar takes the midpoint of a chord plus its rotated secant.
On a single line it is an isometry, and across a vertex it is linear
in bisector coordinates. Choose one width for all the corners. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex Collar Pole
open scoped Topology Real ComplexConjugate

def splice (a : ℝ) (f : Walk) (z : ℂ) : ℂ :=
  let p := f (z.re + a*z.im)
  let q := f (z.re - a*z.im)
  (1/2:ℝ) • (p+q) + (1/(2*a)) • (I*(p-q))

@[simp] lemma splice_base (a : ℝ) (f : Walk) (s : ℝ) : splice a f s = f s := by
  simp only [splice,ofReal_re,ofReal_im,mul_zero,add_zero,sub_zero,sub_self]
  simp [← two_smul ℝ]

lemma splice_period {f : Walk} (a : ℝ) (hp : Function.Periodic f (2*π)) :
    Function.Periodic (splice a f) ((2*π:ℝ):ℂ) := by
  intro z
  simp only [splice,add_re,add_im,ofReal_re,ofReal_im,add_zero,
    add_right_comm z.re (2*π),add_sub_right_comm z.re (2*π),hp _]

namespace Bend

variable (c : Bend) (a : ℝ)

def A := c.m + a*c.r
def D := a*c.m - c.r

def Wide := 1 ≤ a ∧ 2*c.r ≤ a*c.m

def middle (z : ℂ) : ℂ := ⟨c.A a * z.im, -(c.D a / a) * z.re⟩

variable {a c} {z : ℂ}

lemma Wide.pos (h : c.Wide a) : 0 < a := zero_lt_one.trans_le h.1

lemma Wide.hA (h : c.Wide a) : 0 < c.A a :=
  add_pos_of_pos_of_nonneg c.hm (mul_nonneg h.pos.le c.hr)

lemma Wide.hD (h : c.Wide a) : 0 < c.D a := by
  unfold D; linarith [h.2,mul_pos h.pos c.hm]

lemma mA (c : Bend) (a : ℝ) : c.m * c.A a = 1 + c.r * c.D a := by
  unfold A D; linarith [c.sq]

lemma mD (c : Bend) (a : ℝ) : c.m * c.D a = a - c.r * c.A a := by
  unfold A D; linear_combination a * c.sq

lemma Wide.central (h : c.Wide a) (hs : |z.re| ≤ a*z.im) : splice a c.line z = c.middle a z := by
  have hn := h.pos.ne'
  rw [abs_le] at hs
  apply Complex.ext <;> simp only [splice,line,middle,A,D,smul_re,smul_im,smul_eq_mul,
    add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,
    abs_of_nonneg (by linarith : 0 ≤ z.re + a*z.im),abs_of_nonpos (sub_nonpos.mpr hs.2)] <;>
    field_simp <;> ring

lemma Wide.right (h : c.Wide a) (hp : 0 ≤ z.im) (hs : a*z.im ≤ z.re) :
    splice a c.line z = c.lower * z := by
  have hn := h.pos.ne'
  have ha := mul_nonneg h.pos.le hp
  apply Complex.ext <;> simp only [splice,line,lower,smul_re,smul_im,smul_eq_mul,
    add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,
    abs_of_nonneg (by linarith : 0 ≤ z.re + a*z.im),abs_of_nonneg (sub_nonneg.mpr hs)] <;>
    field_simp <;> ring

lemma Wide.left (h : c.Wide a) (hp : 0 ≤ z.im) (hs : z.re ≤ -(a*z.im)) :
    splice a c.line z = (-c.upper) * z := by
  have hn := h.pos.ne'
  have ha := mul_nonneg h.pos.le hp
  apply Complex.ext <;> simp only [splice,line,upper,neg_re,neg_im,smul_re,smul_im,smul_eq_mul,
    add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,
    abs_of_nonpos (by linarith : z.re + a*z.im ≤ 0),abs_of_nonpos (by linarith : z.re-a*z.im ≤ 0)] <;>
    field_simp <;> ring

lemma Wide.flat (h : c.Wide a) (hr : c.r = 0) (z : ℂ) : splice a c.line z = c.lower * z := by
  have hn := h.pos.ne'
  apply Complex.ext <;> simp only [splice,line,lower,hr,smul_re,smul_im,smul_eq_mul,
    add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,zero_mul] <;> field_simp <;> ring

lemma reflect (c : Bend) (a : ℝ) (z : ℂ) : splice a c.line (-conj z) = conj (splice a c.line z) := by
  apply Complex.ext <;> simp only [splice,line,neg_re,neg_im,conj_re,conj_im,neg_neg,
    smul_re,smul_im,smul_eq_mul,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,
    show -z.re+a*z.im = -(z.re-a*z.im) by ring,show -z.re-a*z.im = -(z.re+a*z.im) by ring,
    abs_neg] <;> ring

end Bend

lemma Corners.width {Ω : Set ℂ} {l : Loop Ω} (b : Corners l) :
    ∃ a, ∀ s ∈ period, (b.c s).Wide a := by
  let f s := 2 * (b.c s).r / (b.c s).m
  obtain ⟨M,hM⟩ := (b.V.finite_toSet.image f).exists_le
  refine ⟨max 1 M,fun s hs => ⟨le_max_left _ _,?_⟩⟩
  by_cases h : s ∈ b.V
  · exact (div_le_iff₀ (b.c s).hm).mp ((hM _ ⟨s,h,rfl⟩).trans (le_max_right _ _))
  · rw [b.flat s hs h,mul_zero]; exact mul_nonneg (by positivity) (b.c s).hm.le

end Steklov.Plane
