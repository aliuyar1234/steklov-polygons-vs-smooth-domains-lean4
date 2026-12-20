module

public import Steklov.Clock
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual harmonic gradients with a pole outside the domain. The area
integral of the squared gradient is bounded independently of the scale. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set MeasureTheory Filter Real Pole
open scoped RealInnerProductSpace ComplexConjugate ContDiff Topology

variable {Ω : Set ℂ}

private lemma gradients {f : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt f d z) :
    gradient (fun w => (f w).re) z = conj d ∧
    gradient (fun w => -(f w).im) z = -Complex.I * conj d := by
  have hr := h.hasFDerivAt.restrictScalars ℝ
  constructor
  · apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (Complex.reCLM.hasFDerivAt.comp z hr).congr_fderiv ?_
    ext u
    rw [InnerProductSpace.toDual_apply_apply,Complex.inner,starRingEnd_self_apply]
    rfl
  · apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (Complex.imCLM.hasFDerivAt.comp z hr).neg.congr_fderiv ?_
    ext u
    rw [InnerProductSpace.toDual_apply_apply,Complex.inner]
    change -(u*d).im = _
    simp; ring

/-- `v` is the vertex, `b` is a unit complex number rotating the inward
bisector to the positive real axis. -/
structure Wedge (Ω : Set ℂ) (γ : ℝ → ℂ) where
  b : ℂ
  v : ℂ
  unit : ‖b‖ = 1
  support : ∀ z ∈ closure Ω, 0 ≤ (b*(z-v)).re
  rays : Rays (fun s => b*(γ s-v))

namespace Wedge

section

variable {γ : ℝ → ℂ} (w : Wedge Ω γ)

def F (n : ℕ) (z : ℂ) := value (n*(w.b*(z-w.v)))

def diff (n : ℕ) (z : ℂ) := -3*n*w.b / (1+n*(w.b*(z-w.v)))^4

private lemma right (n : ℕ) {z : ℂ} (hz : z ∈ closure Ω) : 0 ≤ (n*(w.b*(z-w.v))).re := by
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (w.support z hz)

private lemma nonzero (n : ℕ) {z : ℂ} (hz : z ∈ closure Ω) : 1+n*(w.b*(z-w.v)) ≠ 0 := by
  have hh := w.right n hz
  intro h
  rw [eq_neg_of_add_eq_zero_right h] at hh
  norm_num at hh

lemma derivative (n : ℕ) {z : ℂ} (hz : z ∈ closure Ω) : HasDerivAt (w.F n) (w.diff n z) z := by
  have hd := ((((hasDerivAt_id' z).sub_const w.v).const_mul w.b).const_mul (n:ℂ)).const_add 1
  convert (hd.inv (w.nonzero n hz)).pow 3 using 1
  · rfl
  norm_num [diff]
  field_simp [w.nonzero n hz]

lemma regular (n : ℕ) {z : ℂ} (hz : z ∈ closure Ω) : ContDiffAt ℝ ∞ (w.F n) z := by
  have h : ContDiffAt ℝ ∞ (fun y => 1+n*(w.b*(y-w.v))) z := by fun_prop
  exact (h.inv (w.nonzero n hz)).pow 3

private def major (z : ℂ) := ((1+‖z‖)^8)⁻¹

private lemma integrable_major : Integrable major := by
  have h : Integrable fun z : ℂ => (1+‖z‖)^(-(↑(8:ℕ):ℝ)) :=
    integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])
  have ht (z : ℂ) := rpow_neg (by positivity : 0 ≤ 1+‖z‖) (↑(8:ℕ))
  simp_rw [ht,rpow_natCast] at h
  exact h

private lemma estimate (n : ℕ) {z : ℂ} (hz : z ∈ closure Ω) :
    ‖conj (w.diff n z)‖^2 ≤ (9*2^8*(n:ℝ)^2) * major ((n:ℝ) • (z-w.v)) := by
  let u : ℂ := n*(w.b*(z-w.v))
  have h₀ : 0 ≤ u.re := w.right n hz
  have h₁ : 1 ≤ ‖1+u‖ := le_trans (by simp [h₀]) (Complex.re_le_norm _)
  have h₂ : ‖u‖ ≤ ‖1+u‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,Complex.inner]
    simp; linarith
  have he : ‖u‖ = ‖(n:ℝ) • (z-w.v)‖ := by
    simp [u,w.unit]
  have hh : 1+‖(n:ℝ) • (z-w.v)‖ ≤ 2*‖1+u‖ := by linarith
  simp only [Complex.norm_conj,diff,norm_div,norm_mul,norm_neg,Complex.norm_ofNat, Complex.norm_natCast,
    w.unit,mul_one,norm_pow]
  change (3 * (n:ℝ) / ‖1+u‖^4)^2 ≤ _
  refine le_trans (b := (9*2^8*(n:ℝ)^2) * ((2*‖1+u‖)^8)⁻¹) ?_ ?_
  · exact le_of_eq (by ring)
  · unfold major; gcongr

private lemma energy_bound {n : ℕ} (hn : 0 < n) (ho : IsOpen Ω) (x : Field Ω)
    (he : (x : ℂ → ℂ) =ᵐ[area Ω] fun z => conj (w.diff n z)) :
    ‖x‖ ≤ √(9*2^8*∫ z, major z) := by
  have hp : 0 < (n:ℝ) := by positivity
  let g := fun z => (9*2^8*(n:ℝ)^2) * major ((n:ℝ) • (z-w.v))
  have hi : Integrable g := ((integrable_major.comp_smul hp.ne').comp_sub_right _).const_mul _
  apply le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine le_trans (b := ∫ z in Ω, g z) ?_ ((setIntegral_le_integral hi
    (Eventually.of_forall fun z => by dsimp [g,major]; positivity)).trans_eq ?_)
  · refine integral_mono_of_nonneg (Eventually.of_forall fun z => real_inner_self_nonneg)
      hi.integrableOn ?_
    filter_upwards [he,ae_restrict_mem (μ := volume) ho.measurableSet] with z hx hz
    rw [real_inner_self_eq_norm_sq,hx]
    exact w.estimate _ (subset_closure hz)
  · unfold g
    rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℂ => major ((n:ℝ) • z)),
      Measure.integral_comp_smul_of_nonneg _ major _ (hR := hp.le),Complex.finrank_real_complex,
      smul_eq_mul]
    field_simp

end

variable {a : Clock Ω} (w : Wedge Ω a.γ)

private lemma component {x : a.G.energy} {b : Data Ω} {f : ℂ → ℝ}
    (hx : ((x : Field Ω),b) ∈ pairs Ω) (he : (b : ℂ → ℝ) =ᵐ[edge Ω] f) (i : Mode) :
    ⟪a.boundary.modes.tr (a.boundary.modes.v i), a.boundary.modes.tr x⟫ =
    (∫ s in period, trig i s * f (a.γ s)) / √π := by
  change ⟪a.G.tr (a.boundary.lift i),a.G.tr x⟫ = _
  rw [a.boundary.value]
  change ⟪a.basis i,a.G.tr x⟫ = _
  rw [a.basis_eq]
  have hc : b-a.d • (a.G.tr x : Data Ω) ∈ a.G.C := by
    change (0,b-a.d • (a.G.tr x : Data Ω)) ∈ pairs Ω
    simpa [show a.G.d = a.d from rfl] using (pairs Ω).sub_mem hx (a.G.pair x)
  have h := (a.G.C.mem_orthogonal' _).mp (a.axis_mem i) _ hc
  rw [inner_sub_right,real_inner_smul_right,sub_eq_zero] at h
  change ⟪a.axis i,(a.G.tr x : Data Ω)⟫ = _
  apply mul_left_cancel₀ a.pos.ne'
  have hi : (∫ s in period, trig i s * b (a.γ s)) = ∫ s in period, trig i s * f (a.γ s) :=
    integral_congr_ae ((a.pull (P := fun z => b z = f z) he).mono fun s hs => by dsimp; rw [hs])
  rw [← h,a.coordinate,hi,mul_div_assoc',div_mul_eq_mul_div]

private lemma lift (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (n : ℕ) :
    ∃ x : a.G.energy, ((x : Field Ω) : ℂ → ℂ) =ᵐ[area Ω] (fun z => conj (w.diff n z)) ∧
    ∀ i, a.boundary.modes.z x i = coeff (fun s => w.b*(a.γ s-w.v)) n i := by
  let : IsFiniteMeasure (edge Ω) := a.finite
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ha : ∀ᵐ z ∂area Ω, z ∈ closure Ω :=
    ae_restrict_of_forall_mem ho.measurableSet fun _ hz => subset_closure hz
  have he : ∀ᵐ z ∂edge Ω, z ∈ closure Ω :=
    ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun _ hz => frontier_subset_closure hz
  have hf : ContinuousOn (w.F n) (closure Ω) := fun z hz =>
    (w.regular n hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z => conj (w.diff n z)) (closure Ω) := by
    refine ContinuousOn.conj (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun _ hz => pow_ne_zero _ (w.nonzero n hz)
  have hx := memLp_compact hb.isCompact_closure hd ha
  have hr := memLp_compact hb.isCompact_closure hf.re he
  have hi := memLp_compact hb.isCompact_closure hf.im.neg he
  let x := hx.toLp _
  let b := hr.toLp _
  let c := hi.toLp _
  have h₁ : (x,b) ∈ pairs Ω := by
    refine in_pairs ⟨fun z => (w.F n z).re,fun z hz =>
      Complex.reCLM.contDiff.contDiffAt.comp z (w.regular _ hz),?_,hr.coeFn_toLp⟩
    exact hx.coeFn_toLp.trans (ha.mono fun _ hz => (gradients (w.derivative n hz)).1.symm)
  have h₂ : (turn Ω x,c) ∈ pairs Ω := by
    refine in_pairs ⟨fun z => -(w.F n z).im,fun z hz =>
      (Complex.imCLM.contDiff.contDiffAt.comp z (w.regular _ hz)).neg,?_,hi.coeFn_toLp⟩
    refine (Lp.coeFn_smul (-Complex.I) x).trans ?_
    filter_upwards [ha,hx.coeFn_toLp] with z hz hx'
    rw [(gradients (w.derivative n hz)).2, Pi.smul_apply,smul_eq_mul]
    exact congrArg (-Complex.I * ·) hx'
  let y : a.G.energy := ⟨x, analytic_mem a.exactness h₁ h₂⟩
  refine ⟨y,hx.coeFn_toLp,fun i => ?_⟩
  let g := fun s => (trig i s : ℂ) * w.F n (a.γ s)
  have hg : IntegrableOn g period := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ContinuousOn.mul (by unfold trig; split <;> fun_prop)
      (hf.comp a.continuous.continuousOn fun s hs => frontier_subset_closure (a.on_edge hs))
  have hr' : (∫ s in period, trig i s * (w.F n (a.γ s)).re) = (∫ s in period, g s).re := by
    simpa only [RCLike.re_to_complex,g,Complex.re_ofReal_mul] using integral_re hg
  have hi' : (∫ s in period, trig i s * -(w.F n (a.γ s)).im) = -(∫ s in period, g s).im := by
    simp_rw [mul_neg,integral_neg]
    simpa only [RCLike.im_to_complex,g,Complex.im_ofReal_mul] using congrArg Neg.neg (integral_im hg)
  rw [Modes.z, component (x := y) (f := fun z => (w.F n z).re) h₁ hr.coeFn_toLp,
    component (x := a.boundary.modes.J y) (f := fun z => -(w.F n z).im) h₂ hi.coeFn_toLp,hr',hi']
  change _ = (∫ s in period, g s) / ↑(√π)
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_neg, mul_div_assoc',mul_neg,
    neg_div,sub_neg_eq_add,← add_div,mul_comm Complex.I,Complex.re_add_im]

include w in
theorem obstruction {σ : ℕ → ℝ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (S : TraceSystem a.boundary.modes σ) : ¬ Tendsto (ratio σ) atTop (𝓝 1) := by
  choose x hx hz using w.lift ho hb
  exact Pole.obstruction w.rays S x (fun n hn => w.energy_bound hn ho _ (hx n)) hz

end Wedge
end Steklov.Plane
