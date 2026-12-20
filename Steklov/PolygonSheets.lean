module

public import Steklov.Unfold
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Moving the inverse in bisector coordinates to each boundary point.
The secant formula works without any choice of an incident side. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology Real ComplexConjugate

variable {Ω : Set ℂ} {l : Loop Ω}

lemma splice_lip (l : Loop Ω) (a : ℝ) : ∃ K, LipschitzWith K (splice a l.γ) := by
  have h := ((ContinuousLinearMap.lsmul ℝ ℝ a (E := ℝ)).lipschitzWith.comp imCLM.lipschitzWith)
  have hp := l.lip.comp (reCLM.lipschitzWith.add h)
  have hq := l.lip.comp (reCLM.lipschitzWith.sub h)
  have hm := (ContinuousLinearMap.lsmul ℝ ℝ (1/2) (E := ℂ)).lipschitzWith.comp (hp.add hq)
  have hd := (ContinuousLinearMap.lsmul ℝ ℂ I (E := ℂ)).lipschitzWith.comp (hp.sub hq)
  exact ⟨_,hm.add ((ContinuousLinearMap.lsmul ℝ ℝ (1/(2*a)) (E := ℂ)).lipschitzWith.comp hd)⟩

lemma Bend.back_lip (c : Bend) (a : ℝ) : ∃ K, LipschitzWith K (c.back a) := by
  let k := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have hx := reCLM.lipschitzWith
  have hy := imCLM.lipschitzWith
  have h : ∃ K, LipschitzWith K (c.excess a) := ⟨_,(LipschitzWith.const 0).max
    (((k (c.D a)).lipschitzWith.comp hx).neg.sub ((k (c.A a)).lipschitzWith.comp hy))⟩
  obtain ⟨_,h⟩ := h
  have h' := h.comp conjCLE.lipschitzWith
  have hs := ((k (-a)).lipschitzWith.comp hy).add ((k c.r).lipschitzWith.comp (h'.sub h))
  have ht := hx.sub ((k c.r).lipschitzWith.comp (h.add h'))
  unfold Bend.back
  simp only [div_eq_inv_mul]
  exact ⟨_,equivRealProdCLM.symm.lipschitzWith.comp
    (((k (c.D a)⁻¹).lipschitzWith.comp hs).prodMk ((k (c.A a)⁻¹).lipschitzWith.comp ht))⟩

namespace Corners

variable (b : Corners l) (a s : ℝ)

lemma model : ∀ᶠ z in 𝓝 (s:ℂ), splice a l.γ z = l.γ s + (l.d^2) •
    ((b.c s).b⁻¹ * splice a (b.c s).line (z-s)) := by
  have hp : Tendsto (fun z : ℂ => z.re + a*z.im) (𝓝 (s:ℂ)) (𝓝 s) := by
    simpa using (show Continuous (fun z : ℂ => z.re + a*z.im) by fun_prop).tendsto (s:ℂ)
  have hq : Tendsto (fun z : ℂ => z.re - a*z.im) (𝓝 (s:ℂ)) (𝓝 s) := by
    simpa using (show Continuous (fun z : ℂ => z.re - a*z.im) by fun_prop).tendsto (s:ℂ)
  filter_upwards [hp.eventually (b.germ s),hq.eventually (b.germ s)] with z h₁ h₂
  apply mul_left_cancel₀ (unit_ne (b.c s).norm)
  rw [mul_add,mul_smul_comm,mul_inv_cancel_left₀ (unit_ne (b.c s).norm)]
  simp only [splice,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,real_smul,
    add_sub_right_comm z.re (a*z.im) s,sub_right_comm z.re (a*z.im) s] at h₁ h₂ ⊢
  rw [show (↑(1/2:ℝ):ℂ) = 1/2 by norm_num]
  linear_combination ((1:ℂ)/2 + ↑(1/(2*a))*I) * h₁ + ((1:ℂ)/2 - ↑(1/(2*a))*I) * h₂

def center (s : ℝ) (w : ℂ) := (l.d^2)⁻¹ • ((b.c s).b * (w-l.γ s))

lemma center_lip : ∃ K, LipschitzWith K (b.center s) := by
  have ht := (LipschitzWith.id (α := ℂ)).sub (LipschitzWith.const (l.γ s))
  have hr := (ContinuousLinearMap.lsmul ℝ ℂ (b.c s).b (E := ℂ)).lipschitzWith.comp ht
  exact ⟨_,(ContinuousLinearMap.lsmul ℝ ℝ (l.d^2)⁻¹ (E := ℂ)).lipschitzWith.comp hr⟩

lemma center_inside : ∀ᶠ w in 𝓝 (l.γ s), w ∈ Ω ↔ (b.c s).Inside (b.center s w) := by
  have hp := inv_pos.mpr (pow_pos l.pos 2)
  filter_upwards [(b.c s).inside] with w hw
  rw [hw,Bend.Inside,center,smul_re,smul_im,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos hp,
    mul_left_comm (b.c s).r,mul_left_comm (b.c s).m,mul_lt_mul_iff_of_pos_left hp]

theorem sheet (h : (b.c s).Wide a) : Nonempty (Sheet Ω (splice a l.γ) s) := by
  let c := b.c s
  let η (w) := c.back a (b.center s w) + (s:ℂ)
  obtain ⟨_,hl⟩ := splice_lip l a
  obtain ⟨_,hc⟩ := b.center_lip s
  obtain ⟨_,hb⟩ := c.back_lip a
  have hη := (hb.comp hc).add (LipschitzWith.const (s:ℂ))
  have ht : Tendsto η (𝓝 (l.γ s)) (𝓝 (s:ℂ)) := by
    have h' : Continuous η := hη.continuous
    simpa [η,center] using h'.tendsto (l.γ s)
  have hs : Tendsto (splice a l.γ) (𝓝 (s:ℂ)) (𝓝 (l.γ s)) := by
    simpa using hl.continuous.tendsto (s:ℂ)
  have hd := (pow_pos l.pos 2).ne'
  refine ⟨⟨η,⟨_,univ,univ_mem,hl.lipschitzOnWith⟩,⟨_,univ,univ_mem,hη.lipschitzOnWith⟩,?_,?_⟩⟩
  · filter_upwards [b.model a s,hs.eventually (b.center_inside s)] with z he hi
    intro hz
    have hm : b.center s (splice a l.γ z) = splice a c.line (z-s) := by
      rw [he,center,add_sub_cancel_left,mul_smul_comm,mul_inv_cancel_left₀ (unit_ne (b.c s).norm),
        inv_smul_smul₀ hd]
    have hu := h.undo (z := z-s) (by simpa using hz)
    constructor
    · unfold η; rw [hm,hu.1,sub_add_cancel]
    · intro h'; rw [hi,hm]; exact hu.2 (by simpa using h')
  · rw [splice_base]
    filter_upwards [ht.eventually (b.model a s),b.center_inside s] with w he hi
    intro hw
    have hu := h.onto (hi.mp hw)
    refine ⟨?_,by simpa only [η,add_im,ofReal_im,add_zero] using hu.2⟩
    rw [he,show η w - ↑s = c.back a (b.center s w) from add_sub_cancel_right _ _,hu.1,
      center,mul_smul_comm,inv_mul_cancel_left₀ (unit_ne (b.c s).norm),smul_inv_smul₀ hd,add_sub_cancel]

end Corners

end Steklov.Plane
