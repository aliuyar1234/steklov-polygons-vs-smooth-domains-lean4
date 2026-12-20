module

public import Steklov.Inward
import Mathlib.Tactic.Linarith

/-! Regular defining functions and the orientation test. Work with a
neighborhood of smooth points; infinite differentiability at a single
point would not suffice for the same conclusion throughout a chart. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology ContDiff

theorem smooth_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hi : (fderiv ℝ f x).IsInvertible) : ∃ g, g (f x) = x ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧
      ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ g y := by
  have hd := hf.self_of_nhds
  have hv := (hd.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  obtain ⟨T,hT⟩ := hi
  have hh : HasFDerivAt f (T : E →L[ℝ] E) x := by rw [hT]; exact (hd.differentiableAt (by simp)).hasFDerivAt
  let p := hd.toOpenPartialHomeomorph f hh (by simp)
  have hx : x ∈ p.source := hd.mem_toOpenPartialHomeomorph_source hh (by simp)
  have hp := p.map_source hx
  refine ⟨p.symm,p.left_inv hx,p.eventually_left_inverse hx,p.eventually_right_inverse hp,?_⟩
  have ht : Tendsto p.symm (𝓝 (f x)) (𝓝 x) := by
    have h := (p.symm.continuousAt hp).tendsto
    rw [p.left_inv hx] at h; exact h
  filter_upwards [ht.eventually (hf.and hv),p.open_target.mem_nhds hp] with y hy hy'
  obtain ⟨A,hA⟩ := hy.2
  apply p.contDiffAt_symm (f₀' := A) hy' _ hy.1
  rw [hA]; exact (hy.1.differentiableAt (by simp)).hasFDerivAt

variable {Ω : Set ℂ} {x v : ℂ} {f : ℂ → ℝ}

lemma forward_lt (hf : DifferentiableAt ℝ f x) (hv : fderiv ℝ f x v < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f (x + t • v) < f x := by
  have ha : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have h : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by simpa using hf.hasFDerivAt
    exact h.comp_hasDerivAt (f := fun t : ℝ => x + t • v) 0 ha
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hv),self_mem_nhdsWithin]
    with t ht ht'
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (inv_nonneg.mpr (show (0:ℝ) < t from ht').le))

lemma LeftHand.test (a : LeftHand Ω x v) (hx : x ∈ frontier Ω) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • (I*v) ∈ Ω ∧ x + t • (I*(-v)) ∉ Ω := by
  obtain ⟨f,hf,hv,hh⟩ := a
  have hn : fderiv ℝ (-f) x (I*(-v)) < 0 := by simpa [fderiv_neg] using hv
  have ht (w : ℂ) : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • w) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [forward_lt hf.differentiableAt_one hv,forward_lt hf.differentiableAt_one.neg hn,
    (ht (I*v)).eventually hh,(ht (I*(-v))).eventually hh] with t ha hb hc hd
  have hz := hh.self_of_nhds.2.mp hx
  simp only [Pi.neg_apply,neg_lt_neg_iff] at hb
  exact ⟨hc.1.mpr (ha.trans_eq hz),fun h => (hb.trans (hd.1.mp h)).ne hz⟩

lemma LeftHand.opposite (a : LeftHand Ω x v) (hx : x ∈ frontier Ω) : ¬ LeftHand Ω x (-v) := by
  intro b
  obtain ⟨_,ha,hb⟩ := ((a.test hx).and (b.test hx)).exists
  exact ha.2 hb.1

lemma defining_zero (ho : IsOpen Ω) (hf : DifferentiableAt ℝ f x)
    (hd : fderiv ℝ f x ≠ 0) (hh : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ f y < 0) :
    x ∈ frontier Ω ↔ f x = 0 := by
  rw [ho.frontier_eq]
  constructor
  · intro hx
    refine le_antisymm (le_of_not_gt fun h => ?_) (not_lt.mp (mt hh.self_of_nhds.mpr hx.2))
    obtain ⟨_,hy,hz,hm⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
      (hh.and (hf.continuousAt.eventually (lt_mem_nhds h)))).exists
    exact (hz.mp hy).not_ge hm.le
  · intro hx
    obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ f x v < 0 := by
      by_contra! hn
      apply hd; ext v
      exact le_antisymm (by simpa using hn (-v)) (hn v)
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    refine ⟨mem_closure_of_tendsto ht ?_,fun h => (hh.self_of_nhds.mp h).ne hx⟩
    exact ((forward_lt hf hv).and (ht.eventually hh)).mono fun _ h => h.2.mpr (h.1.trans_eq hx)

lemma Smooth.defining (a : Smooth Ω) (hx : x ∈ frontier Ω) :
    ∃ f : ℂ → ℝ, f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ f y ∧ (y ∈ Ω ↔ f y < 0) ∧ (y ∈ frontier Ω ↔ f y = 0) := by
  obtain ⟨f,hf,hd,hh⟩ := a.2.2.2 _ hx
  refine ⟨f,hf,hd,?_⟩
  filter_upwards [hh.eventually_nhds,(hh.self_of_nhds.1.continuousAt_fderiv (by simp)).eventually_ne hd]
    with y hy hy'
  exact ⟨hy.self_of_nhds.1,hy.self_of_nhds.2,defining_zero a.1
    (hy.self_of_nhds.1.differentiableAt (by simp)) hy' (hy.mono fun _ h => h.2)⟩

end Steklov.Plane
