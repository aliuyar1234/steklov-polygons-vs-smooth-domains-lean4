module

public import Steklov.Clock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Connected.HausdorffMeasure
import Mathlib.Tactic.Linarith

/-! Identify the physical Hausdorff measure with the parameter measure.
The cumulative length dominates chords, hence its derivative dominates speed.
The reverse bound holds for images of arbitrary sets by Lipschitz continuity. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Filter Real Pole
open scoped Topology ENNReal NNReal

structure Loop (Ω : Set ℂ) where
  d : ℝ
  pos : 0 < d
  γ : ℝ → ℂ
  lip : LipschitzWith ⟨d^2,sq_nonneg _⟩ γ
  speed : ∀ᵐ s ∂volume.restrict period, HasDerivAt γ (deriv γ s) s ∧ ‖deriv γ s‖ = d^2
  periodic : Function.Periodic γ (2*π)
  simple : InjOn γ (Ico (-π) π)
  image : γ '' period = frontier Ω

namespace Loop

variable {Ω : Set ℂ} (l : Loop Ω)

lemma ends : l.γ (-π) = l.γ π := by
  simpa only [show -π+2*π = π by ring] using (l.periodic (-π)).symm

lemma on_edge : MapsTo l.γ period (frontier Ω) := image_subset_iff.mp l.image.le

private lemma upper (s : Set ℝ) : μH[1] (l.γ '' s) ≤ ENNReal.ofReal (l.d^2) * volume s := by
  have h := l.lip.hausdorffMeasure_image_le zero_le_one s
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at h
  exact h.trans_eq (congrArg (· * volume s) (ENNReal.coe_nnreal_eq ⟨l.d^2,sq_nonneg _⟩))

private lemma finite_arc (a b : ℝ) : μH[1] (l.γ '' Icc a b) ≠ ∞ :=
  ((l.upper _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    isCompact_Icc.measure_lt_top)).ne

private def cum (s : ℝ) := (μH[1]).real (l.γ '' Icc (-π) s)

private lemma increments {s t : ℝ} (hs : -π ≤ s) (hst : s ≤ t) (ht : t ≤ π) :
    dist (l.γ t) (l.γ s) ≤ l.cum t-l.cum s ∧ l.cum t-l.cum s ≤ l.d^2*(t-s) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have hi : l.γ '' Icc (-π) s ∩ l.γ '' Icc s t ⊆ {l.γ s,l.γ π} := by
    rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
    rcases (hy.2.trans ht).eq_or_lt with h|h
    · exact Or.inr (he.symm.trans (congrArg l.γ h))
    have hxy : x = y := l.simple ⟨hx.1,(hx.2.trans hy.1).trans_lt h⟩ ⟨hs.trans hy.1,h⟩ he.symm
    exact Or.inl (congrArg l.γ (le_antisymm hx.2 (hxy.symm ▸ hy.1)))
  have hz := measure_mono_null hi (((finite_singleton _).insert _).countable.measure_zero μH[1])
  have hu := measureReal_union_add_inter (isCompact_Icc.image l.lip.continuous).measurableSet
    (l.finite_arc (-π) s) (l.finite_arc s t)
  rw [← image_union,Icc_union_Icc_eq_Icc hs hst,measureReal_def _ (_ ∩ _), hz,
    ENNReal.toReal_zero,add_zero] at hu
  have he : l.cum t-l.cum s = (μH[1]).real (l.γ '' Icc s t) := sub_eq_iff_eq_add'.mpr hu
  rw [he]
  constructor
  · have hh := (isPreconnected_Icc.image l.γ l.lip.continuous.continuousOn).edist_le_hausdorffMeasure
      (mem_image_of_mem _ (right_mem_Icc.mpr hst)) (mem_image_of_mem _ (left_mem_Icc.mpr hst))
    simpa [edist_dist,measureReal_def] using ENNReal.toReal_mono (l.finite_arc s t) hh
  · have hm := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      isCompact_Icc.measure_lt_top).ne (l.upper (Icc s t))
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),← measureReal_def volume,
      volume_real_Icc,max_eq_left (sub_nonneg.mpr hst)] at hm

private lemma ac : AbsolutelyContinuousOnInterval l.cum (-π) π := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨l.d^2,sq_nonneg _⟩)
  rw [uIcc_of_le (neg_le_self pi_pos.le)]
  have h {s t} (hs : -π ≤ s) (hst : s ≤ t) (ht : t ≤ π) :
      dist (l.cum t) (l.cum s) ≤ l.d^2 * dist t s := by
    obtain ⟨h₁,h₂⟩ := l.increments hs hst ht
    rwa [Real.dist_eq,Real.dist_eq,abs_of_nonneg (dist_nonneg.trans h₁),
      abs_of_nonneg (sub_nonneg.mpr hst)]
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rcases le_total t s with ht'|ht'
  · exact h ht.1 ht' hs.2
  · rw [dist_comm,dist_comm s t]; exact h hs.1 ht' ht.2

private lemma lower : l.d^2 * (π- -π) ≤ l.cum π := by
  have hπ := neg_le_self pi_pos.le
  have hd := l.ac.ae_differentiableAt
  rw [uIcc_of_le hπ] at hd
  have h : (fun _ : ℝ => l.d^2) ≤ᵐ[volume.restrict period] deriv l.cum := by
    have ho : ∀ᵐ s ∂volume.restrict period, s ∈ Ioo (-π) π := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [l.speed,(ae_restrict_iff' measurableSet_Icc).mpr hd,ho] with s hs hh ho
    rw [← hs.2]
    refine le_of_tendsto_of_tendsto hs.1.tendsto_slope_zero_right.norm
      hh.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ho.2)] with t ht
    have hi := (l.increments ho.1.le (le_add_of_nonneg_right ht.1.le) (by linarith [ht.2])).1
    rw [dist_eq_norm] at hi
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ht.1.le)
  have hh := intervalIntegral.integral_mono_ae_restrict hπ intervalIntegrable_const
    l.ac.intervalIntegrable_deriv h
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have he : l.cum (-π) = 0 := by simp [cum,measureReal_def]
  rwa [intervalIntegral.integral_const, l.ac.integral_deriv_eq_sub,he,sub_zero,smul_eq_mul,mul_comm] at hh

include l in
theorem finite : IsFiniteMeasure (edge Ω) := by
  rw [edge,isFiniteMeasure_iff,Measure.restrict_apply_univ,← l.image]
  exact lt_top_iff_ne_top.mpr (l.finite_arc _ _)

theorem length : edge Ω = ENNReal.ofReal (l.d^2) • (volume.restrict period).map l.γ := by
  let : IsFiniteMeasure (edge Ω) := l.finite
  have hu : edge Ω ≤ ENNReal.ofReal (l.d^2) • (volume.restrict period).map l.γ := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [edge,Measure.restrict_apply hs,← l.image,← image_preimage_inter,smul_apply,smul_eq_mul,
      Measure.map_apply l.lip.continuous.measurable hs,
      Measure.restrict_apply (l.lip.continuous.measurable hs)]
    exact l.upper _
  apply Measure.eq_of_le_of_measure_univ_eq hu
  refine le_antisymm (hu univ) ?_
  rw [edge,Measure.restrict_apply_univ,← l.image,smul_apply,smul_eq_mul,
    Measure.map_apply l.lip.continuous.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,volume_Icc,← ENNReal.ofReal_mul (sq_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal l.lower).trans_eq (ENNReal.ofReal_toReal (l.finite_arc _ _))

end Loop
end Steklov.Plane
