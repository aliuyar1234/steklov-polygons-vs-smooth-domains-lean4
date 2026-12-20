module

public import Steklov.Lifting
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rightmost boundary orbit cannot have a periodic logarithm about
a point immediately inside. The positive real ray crosses it exactly
once. This proves exhaustivity without a Jordan curve theorem. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology Real

variable {Ω : Set ℂ} {f : Walk} {L : ℝ}

private lemma transverse (hd : HasDerivAt f I 0) : ∀ᶠ t in 𝓝 (0:ℝ),
    (0 < t → (f 0).im < (f t).im) ∧ (t < 0 → (f t).im < (f 0).im) := by
  have hi : HasDerivAt (fun t => (f t).im) 1 0 := imCLM.hasFDerivAt.comp_hasDerivAt _ hd
  have h := eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope_zero.mp hi).eventually
    (lt_mem_nhds one_pos))
  filter_upwards [h] with t ht
  simp only [zero_add,smul_eq_mul] at ht
  constructor
  · intro hp
    exact sub_pos.mp (pos_of_mul_pos_right (ht hp.ne') (inv_nonneg.mpr hp.le))
  · intro hn
    exact sub_neg.mp (neg_of_mul_pos_right (ht hn.ne) (inv_nonpos.mpr hn.le))

private lemma unique_crossing (hf : Continuous f) (hp : Function.Periodic f L)
    (hd : HasDerivAt f I 0) (hi : ∀ t ∈ Ioo 0 L, f t ≠ f 0)
    (hm : ∀ t, (f t).re ≤ (f 0).re) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 L,
      t ∈ Ioo 0 L → (f t).im = (f 0).im → (f t).re < (f 0).re-ε := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  rcases hs.1.eq_or_lt with h|h
  · subst s
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),(0:ℝ))).eventually (transverse hd)] with z hz
    exact fun ht he => ((hz.1 ht.1).ne' he).elim
  rcases hs.2.eq_or_lt with h'|h'
  · subst s
    have ht : Tendsto (fun z : ℝ × ℝ => z.2-L) (𝓝 (0,L)) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℝ × ℝ => z.2-L) by fun_prop).tendsto (0,L)
    filter_upwards [ht.eventually (transverse hd)] with z hz
    intro hk he
    have hn := hz.2 (sub_neg.mpr hk.2)
    rw [hp.sub_eq,he] at hn; exact (lt_irrefl _ hn).elim
  by_cases he : (f s).im = (f 0).im
  · have hl : (f s).re < (f 0).re - 0 := by
      rw [sub_zero]
      exact lt_of_le_of_ne (hm s) fun h₀ => hi s ⟨h,h'⟩ (Complex.ext h₀ he)
    have hc : Continuous (fun z : ℝ × ℝ => (f z.2).re) := continuous_re.comp (hf.comp continuous_snd)
    have hc' : Continuous (fun z : ℝ × ℝ => (f 0).re - z.1) := by fun_prop
    exact ((hc.continuousAt (x := (0,s))).eventually_lt hc'.continuousAt hl).mono fun _ h _ _ => h
  · have ht := (continuous_im.comp (hf.comp continuous_snd)).tendsto ((0:ℝ),s)
    exact (ht.eventually_ne he).mono fun _ hn _ he => (hn he).elim

private lemma recross (hd : HasDerivAt f I 0) {ε : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (h : Unwinds L (fun s => f s-(f 0-ε))) :
    ∃ t ∈ Ioo 0 L, (f t).im = (f 0).im ∧ (f 0).re-ε < (f t).re := by
  obtain ⟨g,hg,hp,he⟩ := h
  let u (s) := g s - g 0
  let v (s) := (u s).im
  have hc : Continuous v := continuous_im.comp (hg.sub continuous_const)
  have hz : v 0 = 0 := by simp [v,u]
  have hh (t : ℝ) : exp (u t) * ↑ε = f t-(f 0-ε) := by
    have h₀ : exp (g 0) = ε := by rw [he]; ring
    unfold u
    rw [exp_sub,h₀,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hε.ne'),he]
  have him (t) : Real.exp (u t).re * Real.sin (v t) * ε = (f t).im - (f 0).im := by
    simpa [exp_im,v] using congrArg im (hh t)
  have hu : ∀ᶠ t in 𝓝 0, (0 < t → 0 < v t) ∧ (t < 0 → v t < 0) := by
    have hv : v 0 ∈ Ioo (-π) π := by rw [hz]; exact ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩
    filter_upwards [transverse hd,(hc.tendsto 0).eventually (isOpen_Ioo.eventually_mem hv)] with t ht hv
    constructor
    · intro h
      by_contra! hn
      have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn hv.1.le
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos (u t).re).le hs) hε.le
      rw [him] at this; exact (sub_pos.mpr (ht.1 h)).not_ge this
    · intro h
      by_contra! hn
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn hv.2.le
      have := mul_nonneg (mul_nonneg (Real.exp_pos (u t).re).le hs) hε.le
      rw [him] at this; exact (sub_neg.mpr (ht.2 h)).not_ge this
  obtain ⟨a,ha,ha'⟩ := (hu.filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hL)).exists
  obtain ⟨b,hb,hb'⟩ := (hu.filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT (neg_neg_of_pos hL))).exists
  have hv : v (b+L) < 0 := by simpa only [v,u,hp b] using hb.2 hb'.2
  have hm : b+L ∈ Ioo 0 L := ⟨by linarith [hb'.1],by linarith [hb'.2]⟩
  obtain ⟨t,ht,hv⟩ := isPreconnected_Ioo.intermediate_value hm ha' hc.continuousOn
    (show (0:ℝ) ∈ Icc (v (b+L)) (v a) from ⟨hv.le,(ha.1 ha'.1).le⟩)
  have hi := him t
  simp only [hv,Real.sin_zero,mul_zero,zero_mul] at hi
  refine ⟨t,ht,sub_eq_zero.mp hi.symm,?_⟩
  have hr := congrArg re (hh t)
  change (u t).im = 0 at hv
  simp [exp_re,hv] at hr
  linarith [mul_pos (Real.exp_pos (u t).re) hε]

private lemma top_direction (a : ∀ s, SmoothPoint Ω f s) (hm : IsMaxOn re (closure Ω) (f 0)) :
    HasDerivAt f I 0 := by
  have h := (a 0).1.differentiableAt (by simp) |>.hasDerivAt
  have hmax : IsLocalMax (fun t => (f t).re) 0 :=
    .of_forall fun t => hm (frontier_subset_closure (a t).2.1)
  have hr : (deriv f 0).re = 0 := hmax.hasDerivAt_eq_zero (reCLM.hasFDerivAt.comp_hasDerivAt _ h)
  have hs := congrArg (· ^ 2) (a 0).2.2.1
  simp only [Complex.sq_norm,normSq_apply,hr,zero_mul,zero_add,one_pow] at hs
  rw [← sq] at hs
  rcases sq_eq_one_iff.mp hs with hi|hi
  · rwa [← (show deriv f 0 = I from Complex.ext hr hi)]
  · have hd : deriv f 0 = -I := Complex.ext (by simpa using hr) hi
    obtain ⟨t,⟨h₁,_⟩,h₂⟩ := (((a 0).2.2.2.test (a 0).2.1).and self_mem_nhdsWithin).exists
    have := hm (subset_closure h₁)
    change (f 0 + t • (I * deriv f 0)).re ≤ (f 0).re at this
    simp [hd] at this
    exact ((show 0 < t from h₂).not_ge this).elim

theorem smooth_charts : SmoothCharts := by
  intro Ω a
  obtain ⟨x,hx,hm⟩ := a.2.1.isCompact_closure.exists_isMaxOn
    (a.2.2.1.isPathConnected.nonempty.mono subset_closure) continuous_re.continuousOn
  have hb : x ∈ frontier Ω := by
    rw [a.1.frontier_eq]; refine ⟨hx,fun h => ?_⟩
    have ht : Tendsto (fun t : ℝ => x+t) (𝓝[>] 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x+t) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    obtain ⟨t,ht,ht'⟩ := ((ht.eventually (a.1.mem_nhds h)).and self_mem_nhdsWithin).exists
    have := hm (subset_closure ht)
    exact (show 0 < t from ht').not_ge (by simpa using (show (x+t).re ≤ x.re from this))
  suffices he : ∀ f, f 0 = x → (∀ s, SmoothArc Ω (slide f s)) → range f = frontier Ω by
    obtain ⟨l,_⟩ := a.atlas.tour hb he
    obtain ⟨_,h⟩ := l.oval
    exact h.collar a.1
  intro f he hg
  subst x
  have ha := of_smooth_arcs hg
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (ha t).1.continuousAt
  have hd := top_direction ha hm
  obtain ⟨L,hL,hp,hi⟩ := a.atlas.first_return hg
  have hu := unique_crossing hc hp hd (fun _ h => (hi 0 _ h.1 (by simpa using h.2)).symm)
    (fun t => hm (frontier_subset_closure (ha t).2.1))
  refine Subset.antisymm (range_subset_iff.mpr fun s => (ha s).2.1) fun y hy => ?_
  by_contra h
  have hl := (ha 0).2.2.2
  rw [hd.deriv] at hl
  obtain ⟨ε,⟨hε,_⟩,hu,hε'⟩ := ((hl.test (ha 0).2.1).and
    ((hu.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hy' : f 0 - ε ∈ Ω := by simpa [sub_eq_add_neg,real_smul] using hε
  obtain ⟨t,ht,he,ht'⟩ := recross hd hε' hL (a.missed ha hp hL hy h hy')
  exact ht'.asymm (hu t (Ioo_subset_Icc_self ht) ht he)

end Steklov.Plane
