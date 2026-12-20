module

public import Steklov.Poisson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From Green's formula for a transported Poisson extension to the exact
kernel in arclength. The observation point on the line is `-b` with `b>0`.
The derivative is in height, so the outward normal has the opposite sign. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

def halfPlane (f : ℝ → ℝ) (b y : ℝ) :=
  y / π * ∫ x in Ioi 0, f x / ((x+b)^2 + y^2)

theorem normal {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (halfPlane f b) ((∫ x in Ioi 0, f x / (x+b)^2) / π) 0 := by
  let g (y x : ℝ) := f x / ((x+b)^2 + y^2)
  have hc : Tendsto (fun y => ∫ x in Ioi 0, g y x) (𝓝[≠] 0)
      (𝓝 (∫ x in Ioi 0, f x / (x+b)^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖/b^2)
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      (hi.norm.restrict.div_const _) ?_
    · have h : ContinuousOn (g y) (Ioi 0) := hf.continuousOn.div
        (show ContinuousOn (fun x => (x+b)^2 + y^2) _ by fun_prop)
        (fun x hx => by have : 0 < x := hx; positivity)
      exact h.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      have : 0 < x := hx
      dsimp only [g]
      rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (x+b)^2 + y^2)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      have : 0 < x := hx
      have h : ContinuousAt (fun y => g y x) 0 := continuousAt_const.div
        (show ContinuousAt (fun y : ℝ => (x+b)^2 + y^2) 0 by fun_prop) (by positivity)
      simpa only [g, zero_pow (by decide : 2 ≠ 0), add_zero] using
        (h.continuousWithinAt (s := {0}ᶜ)).tendsto
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.div_const π).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ 0 := hy
  simp only [halfPlane, zero_add, zero_div, zero_mul, sub_zero, smul_eq_mul, g]
  field_simp

def Chart.X (c : Chart) (p r : ℝ) := c.h (r^p)
def Chart.Y (c : Chart) (p t : ℝ) := -c.h (-(t^p))

variable {c : Chart} {p R : ℝ}

/-- On an open side, the chart carries the trace `f` to `F`, in the
positive distance from the origin on the real line. -/
structure Transfer (R : ℝ) (X f F : ℝ → ℝ) : Prop where
  agree : ∀ x ∈ Ioo 0 R, F (X x) = f x
  zero : ∀ x ∉ X '' Ioo 0 R, F x = 0

private lemma Transfer.change {X f F : ℝ → ℝ} (a : Transfer R X f F)
    (hd : ContDiff ℝ 1 X) (hm : MonotoneOn X (Ioo 0 R))
    (hp : ∀ x ∈ Ioo 0 R, 0 < X x) (g : ℝ → ℝ) :
    (∫ x in Ioi 0, F x * g x) = ∫ r in Ioo 0 R, deriv X r * (f r * g (X r)) := by
  have hs : X '' Ioo 0 R ⊆ Ioi 0 := image_subset_iff.mpr hp
  have hz : ∀ x ∉ X '' Ioo 0 R, F x * g x = 0 := fun x h => by rw [a.zero x h, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x h => hz x (mt (@hs x) h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt) hm]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [smul_eq_mul, a.agree r hr]

private lemma integral_kernel {X Y f g : ℝ → ℝ} (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y)
    (hp : ∀ x ∈ Ioo 0 R, 0 < X x) (hq : ∀ y ∈ Ioo 0 R, 0 < Y y)
    (hf : Continuous f) (hg : Continuous g) (hs : tsupport f ⊆ Ioo 0 R)
    (ht : tsupport g ⊆ Ioo 0 R) :
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * (deriv X z.1 * deriv Y z.2 / (X z.1 + Y z.2)^2)) =
      ∫ t in Ioo 0 R, ∫ r in Ioo 0 R, f r * g t * (deriv X r * deriv Y t / (X r + Y t)^2) := by
  let K (z : ℝ × ℝ) := f z.1 * g z.2 * (deriv X z.1 * deriv Y z.2 / (X z.1 + Y z.2)^2)
  have hsupp : Function.support K ⊆ tsupport f ×ˢ tsupport g := by
    intro z hz
    have h : f z.1 * g z.2 ≠ 0 := left_ne_zero_of_mul hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  have hcmp (f : ℝ → ℝ) (h : tsupport f ⊆ Ioo 0 R) : IsCompact (tsupport f) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.trans Ioo_subset_Icc_self)
  have hcon : ContinuousOn K (tsupport f ×ˢ tsupport g) := by
    refine ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).continuousOn.mul ?_
    refine (((hx.continuous_deriv le_rfl).comp continuous_fst).mul
      ((hy.continuous_deriv le_rfl).comp continuous_snd)).continuousOn.div
      (((hx.continuous.comp continuous_fst).add (hy.continuous.comp continuous_snd)).pow 2).continuousOn
      (fun z hz => (pow_ne_zero 2 (add_pos (hp _ (hs hz.1)) (hq _ (ht hz.2))).ne'))
  have hi : Integrable K (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hcon.integrableOn_compact ((hcmp _ hs).prod (hcmp _ ht)))
  rw [Measure.volume_eq_prod, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo 0 R ×ˢ Ioo 0 R) (fun z h => not_ne_iff.mp (fun hn => h ((prod_mono hs ht) (hsupp hn)))),
    ← Measure.prod_restrict]
  exact integral_prod_symm K (by rw [Measure.prod_restrict]; exact hi.restrict)

theorem Chart.transport {f g F G : ℝ → ℝ} (hp : 1 < p)
    (hf : Continuous f) (hg : Continuous g) (hs : tsupport f ⊆ Ioo 0 R)
    (ht : tsupport g ⊆ Ioo 0 R) (hF : Continuous F) (hi : Integrable F)
    (ha : Transfer R (c.X p) f F) (hb : Transfer R (c.Y p) g G) :
    -π * (∫ b in Ioi 0, G b * -deriv (halfPlane F b) 0) =
      ∫ z : ℝ × ℝ, f z.1 * g z.2 * c.pullback p z.1 z.2 := by
  have hr : ContDiff ℝ 1 (fun r : ℝ => r^p) :=
    Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hp.le)
  have hx : ContDiff ℝ 1 (c.X p) := c.regular.comp hr
  have hy : ContDiff ℝ 1 (c.Y p) := (c.regular.comp hr.neg).neg
  have hp' : 0 < p := by linarith
  have mx : MonotoneOn (c.X p) (Ioo 0 R) := fun _ hu _ _ huv =>
    c.mono.monotone (rpow_le_rpow hu.1.le huv hp'.le)
  have my : MonotoneOn (c.Y p) (Ioo 0 R) := fun _ hu _ _ huv =>
    neg_le_neg (c.mono.monotone (neg_le_neg (rpow_le_rpow hu.1.le huv hp'.le)))
  have px : ∀ r ∈ Ioo 0 R, 0 < c.X p r := fun r hr =>
    c.base ▸ c.mono (rpow_pos_of_pos hr.1 p)
  have py : ∀ r ∈ Ioo 0 R, 0 < c.Y p r := by
    intro r hr
    exact neg_pos.mpr ((c.mono (neg_neg_of_pos (rpow_pos_of_pos hr.1 p))).trans_eq c.base)
  refine Eq.trans ?_ (integral_kernel hx hy px py hf hg hs ht).symm
  rw [hb.change hy my py (fun b => -deriv (halfPlane F b) 0), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he := ha.change hx mx px (fun x => ((x+c.Y p t)^2)⁻¹)
  simp only [← div_eq_mul_inv] at he
  rw [(normal hF hi (py t ht)).deriv, he, ← integral_div, ← integral_neg,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  field_simp

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {D : Modes H B}

/-- Geometric input: straighten the two arcs by a conformal chart. The flux
is written as a height derivative of the Poisson extension, not a kernel. -/
structure Green (D : Modes H B) (p : ℝ) extends Arcs D where
  chart : Chart
  radius : ℝ
  radius_pos : 0 < radius
  formula : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    tsupport f ⊆ Ioo 0 radius → tsupport g ⊆ Ioo 0 radius →
    ∃ F G, Transfer radius (chart.X p) f F ∧ Transfer radius (chart.Y p) g G ∧
      Continuous F ∧ Integrable F ∧
      ⟪put f, put (fun s => g (-s))⟫ = ∫ b in Ioi 0, G b * -deriv (halfPlane F b) 0

def Green.corner (a : Green D p) (hp : 1 < p) : Corner D p where
  toArcs := a.toArcs
  chart := a.chart
  radius := a.radius
  radius_pos := a.radius_pos
  poisson f g hf hg hs ht := by
    obtain ⟨F,G,ha,hb,hF,hi,h⟩ := a.formula f g hf hg hs ht
    rw [h]
    exact Chart.transport hp hf.continuous hg.continuous hs ht hF hi ha hb

end Steklov
