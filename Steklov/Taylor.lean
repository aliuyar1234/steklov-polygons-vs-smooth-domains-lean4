module

public import Steklov.Assembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The fifth jet frame really is integrable: differentiate the truncated
imaginary Taylor polynomial in the two real coordinate directions. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Real Collar Pole Complex
open scoped Topology ContDiff

variable {Ω : Set ℂ} (l : Loop Ω) {γ : ℝ → ℂ}

def taylor (γ : ℝ → ℂ) (z : ℂ) :=
  l.d^2 • ∑ i ∈ Finset.range 6, (I * z.im)^i / i.factorial * iteratedDeriv i γ z.re

lemma taylor_base (s : ℝ) : taylor l γ s = (l.d^2) • γ s := by
  rw [taylor,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi; simp [hi]

lemma taylor_period (hp : Function.Periodic γ (2*π)) :
    Function.Periodic (taylor l γ) ((2*π:ℝ):ℂ) := by
  have h (i : ℕ) (x : ℝ) : iteratedDeriv i γ (x + 2*π) = iteratedDeriv i γ x := by
    have he : (fun t => γ (t + 2*π)) = γ := funext hp
    simpa only [he] using (congrFun (iteratedDeriv_comp_add_const i γ (2*π)) x).symm
  intro z
  simp only [taylor,add_im,ofReal_im,add_zero,add_re,ofReal_re,h]

variable (hg : ContDiff ℝ ∞ γ)

include hg in
lemma taylor_diff : ContDiff ℝ 1 (taylor l γ) := by
  have h (i : ℕ) : ContDiff ℝ 1 (iteratedDeriv i γ) :=
    (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hg.of_le (by simp))).2
  unfold taylor
  apply ContDiff.fun_smul contDiff_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul
  · exact ((contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).pow i).div_const _
  · exact (h i).comp reCLM.contDiff

include hg in
private lemma along (s t : ℝ) : HasDerivAt (fun x : ℝ => taylor l γ ⟨x,t⟩)
    (l.d^2 • (jet γ s t).1) s := by
  have hd (i : ℕ) : HasDerivAt (iteratedDeriv i γ) (iteratedDeriv (i+1) γ s) s := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv i (by simp) s).hasDerivAt
  have hf := HasDerivAt.fun_sum (u := Finset.range 6) (fun i _ =>
    (hd i).const_mul ((I * t)^i / i.factorial))
  have he : (jet γ s t).1 = ∑ i ∈ Finset.range 6,
      (I * t)^i / i.factorial * iteratedDeriv (i+1) γ s := by
    rw [show 6 = 5+1 from rfl,Finset.sum_range_succ,jet,core,last]
    rw [mul_pow]; norm_num [Nat.factorial]; ring
  rw [he]; exact hf.const_smul (l.d^2)

private lemma across (s t : ℝ) : HasDerivAt (fun x : ℝ => taylor l γ ⟨s,x⟩)
    (l.d^2 • (jet γ s t).2) t := by
  have hd (i : ℕ) := ((((hasDerivAt_id' t).ofReal_comp.const_mul I).fun_pow i).div_const
    (i.factorial:ℂ)).mul_const (iteratedDeriv i γ s)
  have hf := HasDerivAt.fun_sum (u := Finset.range 6) fun i _ => hd i
  convert hf.const_smul (l.d^2) using 1
  · rfl
  apply congrArg (fun x : ℂ => l.d^2 • x)
  change I * core γ s t = _
  rw [show 6 = 5+1 from rfl,Finset.sum_range_succ',core,Finset.mul_sum]
  simp only [ofReal_one,mul_one,Nat.add_sub_cancel,Nat.cast_zero,zero_mul,zero_div,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.factorial_succ,Nat.cast_mul]
  have hi : ((i+1:ℕ):ℂ) ≠ 0 := by positivity
  field_simp

include hg in
lemma taylor_fit {z : ℂ} (hj : 0 < jac (jet γ z.re z.im)) : Fits l (taylor l γ) (jet γ) z := by
  have hd := (taylor_diff l hg).contDiffAt (x := z)
  have hf := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have h₁ : HasDerivAt (fun s : ℝ => (⟨s,z.im⟩ : ℂ)) 1 z.re := by
    rw [show (fun s : ℝ => (⟨s,z.im⟩ : ℂ)) = fun s : ℝ => ↑s + z.im*I by
      funext s; apply Complex.ext <;> simp]
    simpa only [ofReal_one] using (((hasDerivAt_id' z.re).ofReal_comp).add_const (z.im*I))
  have h₂ : HasDerivAt (fun t : ℝ => (⟨z.re,t⟩ : ℂ)) I z.im := by
    rw [show (fun t : ℝ => (⟨z.re,t⟩ : ℂ)) = fun t : ℝ => ↑z.re + ↑t*I by
      funext t; apply Complex.ext <;> simp]
    simpa only [ofReal_one,one_mul] using
      ((((hasDerivAt_id' z.im).ofReal_comp).mul_const I).const_add (z.re:ℂ))
  exact ⟨hd,(hf.comp_hasDerivAt (l := taylor l γ) _ h₁).unique (along l hg z.re z.im),
    (hf.comp_hasDerivAt (l := taylor l γ) _ h₂).unique (across l z.re z.im),hj⟩

include hg in
lemma taylor_near (hu : ∀ s, ‖deriv γ s‖ = 1) (s : ℝ) :
    ∀ᶠ z in 𝓝 (s:ℂ), Fits l (taylor l γ) (jet γ) z := by
  have hj : Continuous jac := by unfold jac; fun_prop
  have hc : Continuous (fun z : ℂ => jac (jet γ z.re z.im)) := by
    simpa only [Function.comp_def] using (hj.comp (jet_continuous hg)).comp
      (continuous_re.prodMk continuous_im)
  have he : 0 < jac (jet γ (s:ℂ).re (s:ℂ).im) := by
    rw [ofReal_im,ofReal_re,jet_base (hu s)]; exact one_pos
  filter_upwards [(hc.tendsto (s:ℂ)).eventually (lt_mem_nhds he)] with w hw
  exact taylor_fit l hg hw

end Steklov.Plane
