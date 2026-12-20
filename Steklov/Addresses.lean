module

public import Steklov.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite collar has an inverse into the cylinder, even with vertices
and without any preassigned global injectivity radius. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Real Collar Pole Metric
open scoped Topology NNReal

variable {Ω : Set ℂ} {l : Loop Ω} {φ : ℂ → ℂ}

lemma wrap (z : ℂ) : ∃ n : ℤ, (z - n • ((2*π:ℝ):ℂ)).re ∈ Ico (-π) π := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) z.re (-π)
  rw [show -π + 2*π = π by ring] at hn
  exact ⟨n,by rwa [← Complex.ofReal_zsmul,Complex.sub_re,Complex.ofReal_re]⟩

lemma Loop.same (a : Loop Ω) {s t : ℝ} (hs : s ∈ period) (ht : t ∈ period)
    (he : a.γ s = a.γ t) : ∃ n : ℤ, t - n • (2*π) = s := by
  rcases hs.2.eq_or_lt with rfl|h
  · rcases ht.2.eq_or_lt with rfl|h'
    · exact ⟨0,by simp⟩
    have := a.simple ⟨le_rfl,neg_lt_self pi_pos⟩ ⟨ht.1,h'⟩ (a.ends.trans he)
    exact ⟨-1,by simp [← this]; ring⟩
  · rcases ht.2.eq_or_lt with rfl|h'
    · have := a.simple ⟨hs.1,h⟩ ⟨le_rfl,neg_lt_self pi_pos⟩ (he.trans a.ends.symm)
      exact ⟨1,by simp [this]; ring⟩
    · exact ⟨0,by simp [a.simple ⟨hs.1,h⟩ ⟨ht.1,h'⟩ he]⟩

namespace Sheets

variable (a : Sheets l φ)

private def bound (φ : ℂ → ℂ) (K : ℝ≥0) (x : ℂ × ℂ) : Prop :=
  0 ≤ x.1.im → 0 ≤ x.2.im → dist (tag x.1) (tag x.2) ≤ K * dist (φ x.1) (φ x.2)

include a in
private lemma local_bound {s t : ℝ} (hs : s ∈ period) (ht : t ∈ period) :
    ∃ K, ∀ᶠ x in 𝓝 ((s:ℂ),(t:ℂ)), bound φ K x := by
  obtain ⟨c⟩ := a.chart s hs
  obtain ⟨d⟩ := a.chart t ht
  by_cases he : φ s = φ t
  · obtain ⟨n,hn⟩ := l.same hs ht (((a.base s hs).symm.trans he).trans (a.base t ht))
    let T (z : ℂ) := z - n • ((2*π:ℝ):ℂ)
    have hm : Tendsto T (𝓝 (t:ℂ)) (𝓝 (s:ℂ)) := by
      have h : T t = s := by unfold T; rw [← Complex.ofReal_zsmul,← Complex.ofReal_sub,hn]
      exact h ▸ (show Continuous T by unfold T; fun_prop).tendsto (t:ℂ)
    have hu : LipAt tag (c.η (φ s)) := tag_diff.contDiffAt.exists_lipschitzOnWith
    obtain ⟨K,V,hV,hL⟩ := hu.comp c.back
    have hv := c.left.and (show ∀ᶠ z in 𝓝 (s:ℂ), φ z ∈ V from c.lip.cont hV)
    refine ⟨K,?_⟩
    filter_upwards [hv.prodMk_nhds (hm.eventually hv)] with x hx
    intro h₁ h₂
    have him : 0 ≤ (T x.2).im := by simpa [T,← Complex.ofReal_zsmul] using h₂
    have h := hL.dist_le_mul _ hx.1.2 _ hx.2.2
    rw [Function.comp_apply,Function.comp_apply,(hx.1.1 h₁).1,(hx.2.1 him).1,
      show T x.2 = _ from rfl,tag_period.sub_zsmul_eq,a.periodic.sub_zsmul_eq] at h
    exact h
  · have h₀ := dist_pos.mpr he
    obtain ⟨C,hC⟩ := exists_gt (dist (tag s) (tag t) / dist (φ s) (φ t))
    let K := C.toNNReal
    have hh := (div_lt_iff₀ h₀).mp (hC.trans_le (Real.le_coe_toNNReal C))
    have hu : ContinuousAt (fun p : ℂ × ℂ => dist (φ p.1) (φ p.2)) ((s:ℂ),(t:ℂ)) :=
      continuous_dist.continuousAt.comp (c.lip.cont.prodMap d.lip.cont)
    have hv : Continuous (fun p : ℂ × ℂ => dist (tag p.1) (tag p.2)) :=
      (tag_diff.continuous.comp continuous_fst).dist (tag_diff.continuous.comp continuous_snd)
    exact ⟨K,(hv.continuousAt.eventually_lt (continuousAt_const.mul hu) hh).mono
      fun _ h _ _ => h.le⟩

include a in
lemma bound_slab : ∃ K, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ slab h, ∀ w ∈ slab h,
    dist (tag z) (tag w) ≤ (K : ℝ≥0) * dist (φ z) (φ w) := by
  obtain ⟨K,hK⟩ := uniform_bound (compact_base.prod compact_base) (P := bound φ)
    (fun h _ hh ha hb => (hh ha hb).trans (mul_le_mul_of_nonneg_right h dist_nonneg)) (by
      rintro ⟨_,_⟩ ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩⟩; exact a.local_bound hs ht)
  rw [compact_base.nhdsSet_prod_eq compact_base] at hK
  obtain ⟨s,hs,t,ht,hh⟩ := mem_prod_iff.mp hK
  refine ⟨K,?_⟩
  filter_upwards [thin_slab (P := fun z => z ∈ s ∩ t) (fun _ h =>
    mem_nhdsSet_iff_forall.mp (inter_mem hs ht) _ (mem_image_of_mem _ h))] with h he
  intro z hz w hw
  exact hh (show (z,w) ∈ s ×ˢ t from ⟨(he z hz).1,(he w hw).2⟩) hz.2.1 hw.2.1

include a in
lemma covers {H : ℝ} (hH : 0 < H) (ho : IsOpen Ω) :
    ∃ δ > 0, ∀ x ∈ Ω, infDist x Ωᶜ < δ → x ∈ φ '' slab H := by
  have hn : {x | x ∈ Ω → x ∈ φ '' slab H} ∈ 𝓝ˢ (frontier Ω) := by
    rw [← l.image,mem_nhdsSet_iff_forall]
    rintro _ ⟨s,hs,rfl⟩
    rw [← a.base s hs]
    obtain ⟨c⟩ := a.chart s hs
    have he := (c.left.self_of_nhds le_rfl).1
    have ht : (c.η (φ s)).im < H := by rw [he]; exact hH
    have hc := (Complex.continuous_im.continuousAt.comp c.back.cont).eventually (gt_mem_nhds ht)
    filter_upwards [c.right,hc] with x hx hh
    intro h
    obtain ⟨n,hn⟩ := wrap (c.η x)
    refine ⟨_,⟨Ico_subset_Icc_self hn,?_⟩,(a.periodic.sub_zsmul_eq n).trans (hx h).1⟩
    rw [← Complex.ofReal_zsmul,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact ⟨(hx h).2.le,le_of_lt hh⟩
  have hk : IsCompact (frontier Ω) := by rw [← l.image]; exact isCompact_Icc.image l.lip.continuous
  obtain ⟨δ,hδ,hh⟩ := (hasBasis_nhdsSet_thickening hk).mem_iff.mp hn
  have hne : Ω ≠ univ := by
    have hx := l.on_edge (left_mem_Icc.mpr (neg_le_self pi_pos.le))
    intro h; rw [ho.frontier_eq] at hx
    apply hx.2
    exact h.ge (mem_univ _)
  refine ⟨δ,hδ,fun x hx he => ?_⟩
  obtain ⟨y,hy,hr⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  exact hh (mem_thickening_iff.mpr ⟨y,hy,hr ▸ he⟩) hx

end Sheets

lemma factor_tag {h : ℝ} {K : ℝ≥0} (hK : ∀ z ∈ slab h, ∀ w ∈ slab h,
    dist (tag z) (tag w) ≤ K * dist (φ z) (φ w)) :
    ∃ (g : ℂ → ℂ × ℝ) (C : ℝ≥0), LipschitzWith C g ∧ ∀ z ∈ slab h, g (φ z) = tag z := by
  let u := Function.invFunOn φ (slab h)
  have he (z) (hz : z ∈ slab h) : tag (u (φ z)) = tag z := by
    have hh := hK _ (Function.invFunOn_apply_mem (f := φ) hz) _ hz
    rw [Function.invFunOn_apply_eq (f := φ) hz,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  have hl : LipschitzOnWith K (tag ∘ u) (φ '' slab h) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    simpa only [Function.comp_apply,he z hz,he w hw] using hK z hz w hw
  obtain ⟨g,hg,heq⟩ := hl.extend_finite_dimension
  exact ⟨g,_,hg,fun z hz => (heq (mem_image_of_mem _ hz)).symm.trans (he _ hz)⟩

end Steklov.Plane
