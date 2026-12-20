module

public import Steklov.Trials
import Mathlib.Tactic.Ring

/-! A cutoff at depth ε transfers a directional derivative in the domain
to the mean of line integrals over the first ε of the collar. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Real Collar Pole
open scoped RealInnerProductSpace Topology NNReal

variable {Ω : Set ℂ} {h : ℝ} {F : ℝ → ℝ → Frame} {l : Loop Ω} {K : ℝ≥0} {f : ℂ → ℝ}

lemma lip_closure (hb : Bornology.IsBounded Ω) (hf : ∀ z ∈ closure Ω, ContDiffAt ℝ 1 f z) :
    ∃ K, LipschitzOnWith K f (closure Ω) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hb.isCompact_closure
  intro z hz
  obtain ⟨K,s,hs,hL⟩ := (hf z hz).exists_lipschitzOnWith
  exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,hL⟩

lemma measurable_D (f : ℂ → ℝ) (v : ℂ) : Measurable (fun z => fderiv ℝ f z v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ f)

namespace Tube

variable (c : Tube l h F) {ε : ℝ}

def cut (ε : ℝ) (z : ℂ) := min (c.r z) ε

lemma cut_out (hε : 0 < ε) {z} (hz : z ∉ Ω) : c.cut ε z = 0 := by
  have hr := le_antisymm (not_lt.mp (mt (c.inside z).mpr hz)) (c.depth z).1
  simp [cut,hr,hε.le]

lemma parts (hb : Bornology.IsBounded Ω) (hf : LipschitzWith K f) (v : ℂ) (hε : 0 < ε) :
    (∫ z in Ω, fderiv ℝ f z v * c.cut ε z) = ∫ z in Ω, fderiv ℝ (c.cut ε) z (-v) * f z := by
  have hc : LipschitzWith c.K (c.cut ε) := c.radius.min_const _
  have hs : HasCompactSupport (c.cut ε) := HasCompactSupport.intro hb.isCompact_closure
    fun _ hz => c.cut_out hε (mt (@subset_closure _ _ Ω _) hz)
  have hz (z) (h : z ∉ Ω) : IsLocalMin (c.cut ε) z := by
    apply IsMinOn.isLocalMin (s := univ) _ univ_mem
    exact fun w _ => (c.cut_out hε h).trans_le (le_min (c.depth w).1 hε.le)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => by rw [c.cut_out hε h,mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => by simp [(hz z h).fderiv_eq_zero])]
  refine Eq.trans ?_ ((hf.integral_lineDeriv_mul_eq hc hs v (μ := volume)).trans ?_)
  · exact integral_congr_ae (hf.ae_differentiableAt.mono fun z hz => by simp only [hz.lineDeriv_eq_fderiv])
  · exact integral_congr_ae (hc.ae_differentiableAt.mono fun z hz => by simp only [hz.lineDeriv_eq_fderiv])

private lemma normal (v : ℂ) {z : ℂ} (hz : z ∈ c.good) :
    l.d^4 * jac (F z.re z.im) * fderiv ℝ c.r (c.φ z) (-v) =
      ⟪Complex.I*v,fderiv ℝ c.φ z 1⟫ := by
  have he : c.r ∘ c.φ =ᶠ[𝓝 z] Complex.im := by
    filter_upwards [c.regular.mem_nhds hz] with y hy; exact (c.at_point hy).1
  have hd := (Complex.imCLM.hasFDerivAt (x := z)).congr_of_eventuallyEq he
  have eq := ((((c.inverse z hz).1.hasFDerivAt).comp z (c.diff z hz).hasFDerivAt).fderiv.symm.trans
    hd.fderiv)
  let D := fderiv ℝ c.φ z
  have ht (w) : fderiv ℝ c.r (c.φ z) (D w) = w.im := congrArg (fun T : ℂ →L[ℝ] ℝ => T w) eq
  have hv : (l.d^4 * jac (F z.re z.im)) • (-v) =
      ⟪Complex.I*v,D 1⟫ • D Complex.I - ⟪Complex.I*v,D Complex.I⟫ • D 1 := by
    unfold D
    rw [c.first z hz,c.second z hz]
    apply Complex.ext <;> simp [Complex.inner,jac,-Complex.ofReal_pow] <;> ring
  have h := congrArg (fderiv ℝ c.r (c.φ z)) hv
  simpa only [map_sub,map_smul,ht,Complex.I_im,Complex.one_im,smul_eq_mul,mul_one,mul_zero,sub_zero]
    using h

def flux (f : ℂ → ℝ) (v : ℂ) (s t : ℝ) :=
  ⟪Complex.I*v,fderiv ℝ c.φ ⟨s,t⟩ 1⟫ * f (c.φ ⟨s,t⟩)

/-- The flux through the inner curves, with outward sign. The field can vary
along a curve, in particular it can be the gradient of a harmonic lift. -/
theorem layer (ho : IsOpen Ω) (he : ε ∈ Ioo 0 h) (X : ℂ → ℂ)
    (hg : IntegrableOn (fun z => fderiv ℝ (c.cut ε) z (-X z) * f z) Ω) :
    (∫ z in Ω, fderiv ℝ (c.cut ε) z (-X z) * f z) =
      ∫ t in Ioo 0 ε, ∫ s in circle, c.flux f (X (c.φ ⟨s,t⟩)) s t := by
  have h0 (z) (hz : ε ≤ c.r z) : fderiv ℝ (c.cut ε) z = 0 := by
    have hm : IsLocalMax (c.cut ε) z := by
      apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
      exact fun y _ => (min_le_right _ _).trans_eq (min_eq_right hz).symm
    exact hm.fderiv_eq_zero
  let G (s t : ℝ) := (Iio ε).indicator (fun t => c.flux f (X (c.φ ⟨s,t⟩)) s t) t
  rw [c.change ho hg (fun z hz => by simp [h0 z (he.2.le.trans_eq hz.eq_of_nhds.symm)]) G]
  · have heq (t) : (∫ s in circle, G s t) =
        (Iio ε).indicator (fun t => ∫ s in circle, c.flux f (X (c.φ ⟨s,t⟩)) s t) t := by
      by_cases ht : t ∈ Iio ε <;> simp [G,ht]
    simp_rw [heq]
    rw [setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_eq_right he.2.le]
  · intro z hz
    rcases lt_or_ge z.im ε with ht|ht
    · have hr : c.r (c.φ z) < ε := (c.at_point hz).1.trans_lt ht
      have hh : c.cut ε =ᶠ[𝓝 (c.φ z)] c.r := by
        filter_upwards [c.radius.continuous.continuousAt.eventually (gt_mem_nhds hr)] with w hw
        exact min_eq_left (le_of_lt hw)
      unfold G
      rw [indicator_of_mem (show z.im ∈ Iio ε from ht),hh.fderiv_eq,← mul_assoc,c.normal _ hz]
      rfl
    · simp [G,h0 _ (ht.trans_eq (c.at_point hz).1.symm),not_lt.mpr ht]

theorem transfer (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hf : LipschitzWith K f)
    (v : ℂ) (he : ε ∈ Ioo 0 h) :
    (∫ z in Ω, fderiv ℝ f z v * c.cut ε z) = ∫ t in Ioo 0 ε, ∫ s in circle, c.flux f v s t := by
  have hc : LipschitzWith c.K (c.cut ε) := c.radius.min_const _
  have hi : IntegrableOn f Ω := (hf.continuous.continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure
  have hg := hi.bdd_mul (measurable_D (c.cut ε) (-v)).aestronglyMeasurable
    (Eventually.of_forall fun z => (fderiv ℝ (c.cut ε) z).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ hc) (-v))
  exact (c.parts hb hf _ he.1).trans (c.layer ho he (fun _ => v) hg)

end Tube
end Steklov.Plane
