module

public import Steklov.Taylor
import Mathlib.Tactic.Linarith

/-! Orient a regular curve by the sign of a local defining function.
The vertical derivative decides which side of the curve the whole
one-sided chart, not just a single normal ray, parametrizes. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Real Collar Pole Complex
open scoped Topology ContDiff

variable {Ω : Set ℂ} {x v : ℂ}

def LeftHand (Ω : Set ℂ) (x v : ℂ) := ∃ f : ℂ → ℝ,
  ContDiffAt ℝ 1 f x ∧ fderiv ℝ f x (I*v) < 0 ∧ ∀ᶠ y in 𝓝 x,
    (y ∈ Ω ↔ f y < 0) ∧ (y ∈ frontier Ω ↔ f y = 0)

lemma LeftHand.smul (a : LeftHand Ω x v) {c : ℝ} (hc : 0 < c) : LeftHand Ω x (c • v) := by
  obtain ⟨f,hf,hg,ha⟩ := a
  refine ⟨f,hf,?_,ha⟩
  rw [mul_smul_comm,map_smul,smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hg

lemma vertical_sign {s : ℝ} {f : ℂ → ℝ} (hd : ContDiffAt ℝ 1 f s)
    (hm : fderiv ℝ f s I < 0) (hz : ∀ᶠ (t : ℝ) in 𝓝 s, f t = 0) :
    ∀ᶠ z in 𝓝 (s:ℂ), f z < 0 ↔ 0 < z.im := by
  let c := fderiv ℝ f s I
  have hh := (hd.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound
    (show 0 < -c/2 from half_pos (neg_pos.mpr hm))
  have ht : Tendsto (fun z : ℂ => (z,(z.re:ℂ))) (𝓝 (s:ℂ)) (𝓝 ((s:ℂ),(s:ℂ))) :=
    (continuous_id.prodMk (continuous_ofReal.comp continuous_re)).tendsto _
  filter_upwards [ht.eventually hh,(continuous_re.tendsto (s:ℂ)).eventually hz] with z h he
  change ‖f z - f z.re - fderiv ℝ f s (z-z.re)‖ ≤ -c/2 * ‖z-z.re‖ at h
  rw [he,sub_zero,show z - z.re = z.im • I by apply Complex.ext <;> simp,
    map_smul,smul_eq_mul,norm_smul,norm_I,mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at h
  change |f z - z.im * c| ≤ -c/2 * |z.im| at h
  change c < 0 at hm
  rcases le_or_gt z.im 0 with hn|hp
  · rw [abs_of_nonpos hn,abs_le] at h
    exact iff_of_false (not_lt.mpr (by nlinarith [mul_nonneg_of_nonpos_of_nonpos hn hm.le]))
      (not_lt.mpr hn)
  · rw [abs_of_pos hp,abs_le] at h
    exact iff_of_true (by nlinarith [mul_neg_of_pos_of_neg hp hm]) hp

lemma sends_in {s : ℝ} {φ : ℂ → ℂ} (hd : ContDiffAt ℝ 1 φ s)
    (hb : ∀ᶠ (t : ℝ) in 𝓝 s, φ t ∈ frontier Ω) (a : LeftHand Ω (φ s) v)
    (hv : fderiv ℝ φ s I = I*v) : ∀ᶠ z in 𝓝 (s:ℂ), φ z ∈ Ω ↔ 0 < z.im := by
  obtain ⟨f,hf,hm,ha⟩ := a
  have he : fderiv ℝ (f ∘ φ) s I < 0 := by
    rw [fderiv_comp _ hf.differentiableAt_one hd.differentiableAt_one,
      ContinuousLinearMap.comp_apply,hv]; exact hm
  have hh := hd.continuousAt.eventually ha
  have hz : ∀ᶠ (t : ℝ) in 𝓝 s, (f ∘ φ) t = 0 := by
    filter_upwards [hb,(continuous_ofReal.tendsto s).eventually hh] with t ht ht'
    exact ht'.2.mp ht
  exact (hh.and (vertical_sign (hf.comp _ hd) he hz)).mono fun _ h => h.1.1.trans h.2

lemma sheet_of_regular {s : ℝ} {φ : ℂ → ℂ} (hd : ContDiffAt ℝ 1 φ s)
    (hne : (fderiv ℝ φ s).det ≠ 0) (ha : ∀ᶠ z in 𝓝 (s:ℂ), φ z ∈ Ω ↔ 0 < z.im) :
    Nonempty (Sheet Ω φ s) := by
  obtain ⟨g,he,hg,hl,hr⟩ := inverse_at hd one_ne_zero hne
  have ht : Tendsto g (𝓝 (φ s)) (𝓝 (s:ℂ)) := by simpa only [ContinuousAt,he] using hg.continuousAt
  refine ⟨⟨g,hd.exists_lipschitzOnWith,hg.exists_lipschitzOnWith,
    (hl.and ha).mono fun _ h _ => ⟨h.1,h.2.mpr⟩,?_⟩⟩
  filter_upwards [hr,ht.eventually ha] with y hy hy'
  exact fun hm => ⟨hy,hy'.mp (hy.symm ▸ hm)⟩

structure Oval (l : Loop Ω) : Prop where
  smooth : ContDiff ℝ ∞ l.γ
  periodic : Function.Periodic l.γ (2*π)
  speed : ∀ s, ‖deriv l.γ s‖ = l.d^2
  side : ∀ s, LeftHand Ω (l.γ s) (deriv l.γ s)

lemma Loop.edge_of_periodic (l : Loop Ω) (hp : Function.Periodic l.γ (2*π)) (s : ℝ) :
    l.γ s ∈ frontier Ω := by
  obtain ⟨n,hn⟩ := wrap s
  rw [← ofReal_zsmul,← ofReal_sub,ofReal_re] at hn
  rw [← hp.sub_zsmul_eq n]; exact l.on_edge (Ico_subset_Icc_self hn)

theorem Oval.collar {l : Loop Ω} (a : Oval l) (ho : IsOpen Ω) : SmoothCollar Ω := by
  let γ := (l.d^2)⁻¹ • l.γ
  have hd := pow_pos l.pos 2
  have he (s) : l.γ s = (l.d^2) • γ s := (smul_inv_smul₀ hd.ne' _).symm
  have hp : Function.Periodic γ (2*π) := fun s => congrArg ((l.d^2)⁻¹ • ·) (a.periodic s)
  have hg : ContDiff ℝ ∞ γ := a.smooth.const_smul (l.d^2)⁻¹
  have hv (s) : deriv γ s = (l.d^2)⁻¹ • deriv l.γ s :=
    (((a.smooth.differentiable (by simp) s).hasDerivAt).const_smul (l.d^2)⁻¹).deriv
  have hu (s) : ‖deriv γ s‖ = 1 := by
    rw [hv,norm_smul,a.speed,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),inv_mul_cancel₀ hd.ne']
  refine ⟨l,γ,he,hg,hu,?_⟩
  have hb (s : ℝ) : taylor l γ s = l.γ s := (taylor_base l s).trans (he s).symm
  have ht := taylor_near l hg hu
  have ha : Sheets l (taylor l γ) := by
    refine ⟨fun s _ => hb s,taylor_period l hp,?_,.of_forall fun _ => (taylor_diff l hg).contDiffAt⟩
    intro s _
    have hf := (ht s).self_of_nhds
    refine sheet_of_regular hf.1 hf.det (sends_in (v := deriv l.γ s) hf.1
      (.of_forall fun t => (hb t).symm ▸ l.edge_of_periodic a.periodic t) ?_ ?_)
    · rw [hb]; exact a.side s
    · have hc : core γ s 0 = deriv γ s := by
        rw [core,Finset.sum_eq_single_of_mem 0 (by simp)]
        · simp [iteratedDeriv_succ]
        · intro i _ hi; simp [hi]
      rw [hf.2.2.1,jet,ofReal_im,ofReal_re,hc,hv,← mul_smul_comm,smul_inv_smul₀ hd.ne']
  filter_upwards [ha.belts ho,thin_slab (P := fun z => ∀ᶠ w in 𝓝 z, Fits l (taylor l γ) (jet γ) w)
    (fun s _ => (ht s).eventually_nhds)] with h hc hf
  exact hc.elim fun b => b.tube ha ho (.of_forall fun z hz => hf z (sub_slab hz))

end Steklov.Plane
