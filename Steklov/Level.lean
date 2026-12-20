module

public import Steklov.Defining
public import Steklov.Tour
import Mathlib.Tactic.Linarith

/-! Straighten a regular level by adjoining the tangent coordinate
`w ↦ -dfₓ(i(w-x))`. This choice fixes the orientation canonically. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology ContDiff

variable {Ω : Set ℂ} {x : ℂ}

lemma smooth_velocity {p : Walk} {t} (h : ContDiffAt ℝ ∞ p t) : ContDiffAt ℝ ∞ (deriv p) t :=
  (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const

private def axis (p : ℂ →L[ℝ] ℝ) := -p.comp (ContinuousLinearMap.lsmul ℝ ℂ I (E := ℂ))

private def chart (x : ℂ) (f : ℂ → ℝ) := fun z =>
  equivRealProdCLM.symm (axis (fderiv ℝ f x) (z-x), f z)

private lemma chart_diff {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f x) (hp : fderiv ℝ f x ≠ 0) :
    (fderiv ℝ (chart x f) x).IsInvertible := by
  let p := fderiv ℝ f x
  have hu : p 1 ≠ 0 ∨ p I ≠ 0 := by
    by_contra! h
    apply hp; ext z
    change p z = 0
    rw [show z = z.re • (1:ℂ) + z.im • I by apply Complex.ext <;> simp,
      map_add,map_smul,map_smul,h.1,h.2]; simp
  have hd : HasFDerivAt (chart x f) (equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((axis p).prod p)) x := by
    have ha : HasFDerivAt (fun z => axis p (z-x)) (axis p) x := by
      simp only [map_sub]
      exact (axis p).hasFDerivAt.sub_const _
    exact equivRealProdCLM.symm.hasFDerivAt.comp x (ha.prodMk hf.hasFDerivAt)
  have he : (fderiv ℝ (chart x f) x).det = -(p I)^2 - (p 1)^2 := by
    rw [hd.fderiv,ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,
      Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.coe_coe]
    simp [axis]; ring
  have hn : (fderiv ℝ (chart x f) x).det ≠ 0 := by
    rw [he]; rcases hu with h|h <;> nlinarith [sq_pos_of_ne_zero h]
  exact ⟨_,ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hn⟩

structure Level (Ω : Set ℂ) (x : ℂ) where
  p : Walk
  u : ℂ → ℝ
  base : p 0 = x
  origin : u x = 0
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y
  normal : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ p t ∧ p t ∈ frontier Ω ∧
    LeftHand Ω (p t) (deriv p t) ∧ u (p t) = t
  match_edge : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → p (u y) = y

lemma Smooth.level (a : Smooth Ω) (hx : x ∈ frontier Ω) : Nonempty (Level Ω x) := by
  obtain ⟨f,hf,hn,hh⟩ := a.defining hx
  let A := axis (fderiv ℝ f x)
  let u (z : ℂ) := A (z-x)
  have hu : ContDiff ℝ ∞ u := A.contDiff.comp (contDiff_id.sub contDiff_const)
  have h₀ : u x = 0 := by simp [u]
  have he : chart x f x = 0 := by simp [chart,hf]
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (chart x f) y := hh.mono fun _ h =>
    equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hu.contDiffAt.prodMk h.1)
  obtain ⟨g,hg,hl,hr,hc⟩ := smooth_inverse hd
    (chart_diff (hh.self_of_nhds.1.differentiableAt (by simp)) hn)
  rw [he] at hg hr hc
  let p := g ∘ ofReal
  have hp : p 0 = x := by simp [p,hg]
  have ht : Tendsto ofReal (𝓝 0) (𝓝 0) := by simpa using continuous_ofReal.tendsto 0
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ p t :=
    (ht.eventually hc).mono fun _ h => h.comp _ ofRealCLM.contDiff.contDiffAt
  have htp : Tendsto p (𝓝 0) (𝓝 x) := by simpa only [ContinuousAt,hp] using hs.self_of_nhds.continuousAt
  have hpair : ∀ᶠ t in 𝓝 (0:ℝ), u (p t) = t ∧ f (p t) = 0 := by
    filter_upwards [ht.eventually hr] with t h
    exact ⟨congrArg re h,congrArg im h⟩
  have hb : fderiv ℝ f x (I * deriv p 0) < 0 := by
    have hder := (hs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have h' := (A.hasFDerivAt.comp_hasDerivAt 0 (hder.sub_const x)).unique
      ((hasDerivAt_id' 0).congr_of_eventuallyEq (hpair.mono fun _ h => h.1))
    change -(fderiv ℝ f x (I * deriv p 0)) = 1 at h'; linarith
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), fderiv ℝ f (p t) (I * deriv p t) < 0 := by
    have h₁ : ContinuousAt (fderiv ℝ f) (p 0) := by
      rw [hp]; exact hh.self_of_nhds.1.continuousAt_fderiv (by simp)
    have h := (h₁.comp hs.self_of_nhds.continuousAt).clm_apply
      ((continuousAt_const (y := I)).mul (smooth_velocity hs.self_of_nhds).continuousAt)
    rw [← hp] at hb
    exact h.eventually (gt_mem_nhds hb)
  refine ⟨⟨p,u,hp,h₀,.of_forall fun _ => hu.contDiffAt,?_,?_⟩⟩
  · filter_upwards [hs,hpair,hm,htp.eventually hh.eventually_nhds] with t ht he h hh'
    exact ⟨ht,hh'.self_of_nhds.2.2.mpr he.2,⟨f,hh'.self_of_nhds.1.of_le (by simp),h,
      hh'.mono fun _ h => h.2⟩,he.1⟩
  · filter_upwards [hl,hh] with y hy hy'
    intro h
    have h' : chart x f y = ↑(u y) := Complex.ext rfl (hy'.2.2.mp h)
    exact (congrArg g h'.symm).trans hy

end Steklov.Plane
