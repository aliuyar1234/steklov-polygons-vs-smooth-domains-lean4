module

public import Steklov.SmoothAtlas
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Tactic.FieldSimp

/-! If an oriented boundary orbit misses a boundary point, it has
a periodic logarithm about that point. Move just inside to apply
simple connectivity, and then use local constancy in the pole. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology ContDiff

variable {Ω : Set ℂ} {f : Walk} {L : ℝ}

def Unwinds (L : ℝ) (p : Walk) := ∃ g : Walk, Continuous g ∧ Function.Periodic g L ∧
  ∀ s, exp (g s) = p s

lemma Unwinds.near {A : Type*} [TopologicalSpace A] {a : A} {p : A → Walk}
    (hL : 0 < L) (hp : ∀ x, Function.Periodic (p x) L)
    (hc : Continuous (fun z : A × ℝ => p z.1 z.2)) (hn : ∀ t, p a t ≠ 0) :
    ∀ᶠ x in 𝓝 a, Unwinds L (p a) ↔ Unwinds L (p x) := by
  let q (x : A) (t : ℝ) := p x t / p a t
  have hq : Continuous (fun z : A × ℝ => q z.1 z.2) :=
    hc.div (hc.comp (continuous_const.prodMk continuous_snd)) fun z => hn z.2
  have h (x) : Function.Periodic (q x) L := fun t => by simp only [q,hp x t,hp a t]
  have he : ∀ᶠ x in 𝓝 a, ∀ t ∈ Icc 0 (0+L), 0 < (q x t).re := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact ((continuous_re.comp hq).tendsto (a,t)).eventually
      (lt_mem_nhds (show 0 < (q a t).re by simp [q,hn]))
  filter_upwards [he] with x hx
  have hh (t) : q x t ∈ slitPlane := by
    obtain ⟨s,hs,he⟩ := ((h x).image_Icc hL 0).ge (mem_range_self t)
    rw [← he]; exact Or.inl (hx s hs)
  have hlog : Continuous (fun t => log (q x t)) :=
    (hq.comp (continuous_const.prodMk continuous_id')).clog hh
  have hr : Function.Periodic (fun t => log (q x t)) L := fun _ => congrArg log (h x _)
  have heq (t) : exp (log (q x t)) = q x t := exp_log (slitPlane_ne_zero (hh t))
  constructor
  · rintro ⟨g,hg,h₁,h₂⟩
    refine ⟨_,hg.add hlog,h₁.add hr,fun t => ?_⟩
    rw [Pi.add_apply,exp_add,h₂,heq]; exact mul_div_cancel₀ _ (hn _)
  · rintro ⟨g,hg,h₁,h₂⟩
    refine ⟨_,hg.sub hlog,h₁.sub hr,fun t => ?_⟩
    rw [Pi.sub_apply,exp_sub,h₂,heq,div_eq_iff (slitPlane_ne_zero (hh t))]
    exact (mul_div_cancel₀ _ (hn _)).symm

lemma Unwinds.move (hf : Continuous f) (hp : Function.Periodic f L) (hL : 0 < L)
    {x : ℂ} (hx : x ∉ range f) : ∀ᶠ y in 𝓝 x,
    Unwinds L (fun s => f s-x) ↔ Unwinds L (fun s => f s-y) :=
  near (p := fun y s => f s-y) hL (fun y s => congrArg (· - y) (hp s))
    ((hf.comp continuous_snd).sub continuous_fst) fun s => sub_ne_zero.mpr fun he => hx ⟨s,he⟩

private def push (f : Walk) (u t : ℝ) := f t + u • (I * deriv f t)

private lemma push_period (hp : Function.Periodic f L) (u) : Function.Periodic (push f u) L := by
  intro s
  have hd := congrFun (iteratedDeriv_comp_add_const 1 f L) s
  have he : deriv f (s+L) = deriv f s := by
    simpa only [show (fun t => f (t+L)) = f from funext hp,iteratedDeriv_one] using hd.symm
  rw [push,push,hp,he]

private lemma pushed_in (a : ∀ s, SmoothPoint Ω f s) (hp : Function.Periodic f L) (hL : 0 < L) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ s, push f u s ∈ Ω := by
  let φ := fun z : ℂ => push f z.im z.re
  have h (s : ℝ) : ∀ᶠ z in 𝓝 (s:ℂ), φ z ∈ Ω ↔ 0 < z.im := by
    have hs : ContDiffAt ℝ 1 φ s := by
      have hd := (a s).1.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
      have hv := (smooth_velocity (a s).1).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
      exact (hd.comp (s:ℂ) reCLM.contDiff.contDiffAt).add (imCLM.contDiff.contDiffAt.fun_smul
        (contDiffAt_const.mul (hv.comp (s:ℂ) reCLM.contDiff.contDiffAt)))
    have hb (t : ℝ) : φ t = f t := by simp [φ,push]
    refine sends_in (v := deriv f s) hs (.of_forall fun t => (hb t).symm ▸ (a t).2.1)
      (by rw [hb]; exact (a s).2.2.2) ?_
    have hv : HasDerivAt (fun t : ℝ => (s:ℂ) + t • I) I 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const I).const_add (s:ℂ)
    have hf : HasFDerivAt φ (fderiv ℝ φ s) ((s:ℂ) + (0:ℝ) • I) := by
      simpa using hs.differentiableAt_one.hasFDerivAt
    apply (hf.comp_hasDerivAt (f := fun t : ℝ => (s:ℂ) + t • I) 0 hv).unique
    simp only [Function.comp_def,φ,push,add_im,add_re,ofReal_re,ofReal_im,smul_re,smul_im,
      I_re,I_im,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (I * deriv f s)).const_add (f s)
  have he : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (0+L), 0 < u → push f u t ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have ht : Tendsto (fun q : ℝ × ℝ => (⟨q.2,q.1⟩:ℂ)) (𝓝 (0,s)) (𝓝 (s:ℂ)) :=
      (equivRealProdCLM.symm.continuous.comp continuous_swap).tendsto (0,s)
    exact (ht.eventually (h s)).mono fun _ h => h.mpr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hp'
  intro s
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hL s 0
  have ht := hu _ (Ico_subset_Icc_self hn) hp'
  rwa [(push_period hp u).sub_zsmul_eq] at ht

theorem Smooth.missed (a : Smooth Ω) (h : ∀ s, SmoothPoint Ω f s)
    (hp : Function.Periodic f L) (hL : 0 < L) {x} (hx : x ∈ frontier Ω) (hn : x ∉ range f)
    {y} (hy : y ∈ Ω) : Unwinds L (fun t => f t-y) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have hv : Continuous (deriv f) := continuous_iff_continuousAt.mpr fun t =>
    (smooth_velocity (h t).1).continuousAt
  have hpp : Continuous (fun z : ℝ × ℝ => push f z.1 z.2) :=
    (hf.comp continuous_snd).add (continuous_fst.smul (continuous_const.mul (hv.comp continuous_snd)))
  have hw : Unwinds L (fun t => f t-x) := by
    have hc := Unwinds.near (p := fun u s => push f u s - x) (a := 0) hL
      (fun u s => congrArg (· - x) (push_period hp u s)) (hpp.sub continuous_const) (fun t => by
        simp only [push,zero_smul,add_zero]; exact sub_ne_zero.mpr fun he => hn ⟨t,he⟩)
    obtain ⟨u,hu,he⟩ := ((pushed_in h hp hL).and (hc.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨g,hg,hh⟩ := exists_continuousOn_eqOn_exp_comp a.2.2.1 a.1
      (g := fun z => z-x) (by fun_prop) (by
        rintro ⟨z,hz,hz'⟩
        rw [a.1.frontier_eq] at hx; exact hx.2 ((sub_eq_zero.mp hz') ▸ hz))
    have h' : Continuous (push f u) := hpp.comp (continuous_const.prodMk continuous_id')
    have hz : Unwinds L (fun s => push f u s - x) :=
      ⟨g ∘ push f u,hg.comp_continuous h' hu,fun s => congrArg g (push_period hp u s),fun s => hh (hu s)⟩
    simpa only [push,zero_smul,add_zero] using he.mpr hz
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp (frontier_subset_closure hx)).and_eventually
    (Unwinds.move hf hp hL hn)).exists
  refine ((a.2.2.1.isPathConnected.isConnected.isPreconnected.induction₂
    (fun s t => Unwinds L (fun u => f u-s) ↔ Unwinds L (fun u => f u-t)) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hz hy).mp (hz'.mp hw))
  intro w hw
  apply Eventually.filter_mono nhdsWithin_le_nhds
  apply Unwinds.move hf hp hL
  rintro ⟨s,rfl⟩
  exact (a.1.frontier_eq ▸ (h s).2.1 : f s ∈ closure Ω \ Ω).2 hw

end Steklov.Plane
