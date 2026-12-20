module

public import Steklov.PolygonSheets
public import Steklov.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalized derivative columns. Their determinant is at least one
half, even in the triangles meeting the vertices. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex Collar
open scoped Topology

variable {Ω : Set ℂ} {l : Loop Ω} {a : ℝ} {u z : ℂ} {w : Frame}

def columns (w : Frame) : ℂ →L[ℝ] ℂ := reCLM.smulRight w.1 + imCLM.smulRight w.2

lemma columns_apply (w : Frame) (z : ℂ) : columns w z = z.re • w.1 + z.im • w.2 := rfl

def rotate (u : ℂ) (w : Frame) : Frame := (u*w.1,u*w.2)

lemma columns_rotate (u : ℂ) (w : Frame) (z : ℂ) : columns (rotate u w) z = u * columns w z := by
  rw [columns_apply,columns_apply,mul_add,mul_smul_comm,mul_smul_comm]; rfl

lemma rotate_stretch (u : ℂ) (w : Frame) : stretch (rotate u w) = u * stretch w := by
  simp only [rotate,stretch]; ring

lemma rotate_control (hu : ‖u‖ = 1) (h : Controlled a w) : Controlled a (rotate u w) := by
  have hj : jac (rotate u w) = jac w := by
    simpa only [orient,one_mul,jac,rotate] using (orient_rotate hu 1 w.1 w.2).symm
  rw [Controlled,hj,rotate_stretch]
  simpa [rotate,hu,Controlled] using h

def turn_frame (u : ℂ) : Frame := (u,I*u)

lemma turn_apply (u z : ℂ) : columns (turn_frame u) z = u*z := by
  rw [columns_apply,real_smul,real_smul,turn_frame]
  simp only
  linear_combination u * re_add_im z

lemma turn_stretch (u : ℂ) : stretch (turn_frame u) = 0 := by
  simp [stretch,turn_frame,← mul_assoc]

lemma turn_control (ha : 0 < a) (hu : ‖u‖ = 1) : Controlled a (turn_frame u) := by
  have hj : jac (turn_frame u) = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [Complex.sq_norm,normSq_apply,one_pow] at h
    simpa [jac,turn_frame] using h
  rw [Controlled,hj,turn_stretch,norm_zero]
  exact ⟨by norm_num,hu.le,by positivity⟩

def Bend.core_frame (c : Bend) (a : ℝ) : Frame := (⟨0,-(c.D a / a)⟩,⟨c.A a,0⟩)

lemma Bend.core_apply (c : Bend) (a : ℝ) (z) : columns (c.core_frame a) z = c.middle a z := by
  apply Complex.ext <;> simp [columns_apply,core_frame,middle,mul_comm]

lemma Bend.Wide.control {c : Bend} (h : c.Wide a) : Controlled a (c.core_frame a) := by
  have ha := h.pos
  have hr : c.r ≤ 1 := by nlinarith [c.sq,sq_nonneg c.m]
  have hm : c.m ≤ 1 := by nlinarith [c.sq,sq_nonneg c.r]
  have hA : c.A a ≤ 1+a := add_le_add hm (mul_le_of_le_one_right ha.le hr)
  have hD : c.D a/a ≤ c.m := (div_le_iff₀ ha).mpr (by unfold D; linarith [c.hr])
  have hd := div_pos h.hD ha
  have hu : c.D a/a ≤ c.A a := hD.trans (le_add_of_nonneg_right (mul_nonneg ha.le c.hr))
  refine ⟨?_,?_,?_⟩
  · have hl : c.m/2 ≤ c.D a/a := (le_div_iff₀ ha).mpr (by unfold D; linarith [h.2])
    have hb := mul_le_mul_of_nonneg_right hl h.hA.le
    simp only [jac,core_frame]
    linarith [c.mA a,mul_nonneg c.hr h.hD.le]
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    simpa [core_frame,abs_of_pos hd] using hD.trans hm
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [stretch,core_frame,add_re,add_im,mul_re,mul_im,I_re,I_im,zero_mul,one_mul,
      zero_sub,neg_zero,zero_add,abs_zero,neg_add_eq_sub,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (sub_le_self _ hd.le).trans hA

def actual (l : Loop Ω) (φ : ℂ → ℂ) (z : ℂ) : Frame :=
  ((l.d^2)⁻¹ • fderiv ℝ φ z 1,(l.d^2)⁻¹ • fderiv ℝ φ z I)

lemma actual_of_linear {φ : ℂ → ℂ} {x y : ℂ}
    (he : φ =ᶠ[𝓝 z] fun t => y + (l.d^2) • columns w (t-x)) :
    ContDiffAt ℝ 1 φ z ∧ actual l φ z = w := by
  refine ⟨(show ContDiffAt ℝ 1 (fun t => y + (l.d^2) • columns w (t-x)) z by
    fun_prop).congr_of_eventuallyEq he,?_⟩
  simp only [map_sub] at he
  have hf : HasFDerivAt φ ((l.d^2) • columns w) z :=
    ((((columns w).hasFDerivAt.sub_const (columns w x)).const_smul (l.d^2)).const_add y).congr_of_eventuallyEq he
  have hd := (pow_pos l.pos 2).ne'
  rw [actual,hf.fderiv]
  change ((l.d^2)⁻¹ • ((l.d^2) • columns w 1),(l.d^2)⁻¹ • ((l.d^2) • columns w I)) = w
  rw [inv_smul_smul₀ hd,inv_smul_smul₀ hd]; simp [columns_apply]

end Steklov.Plane
