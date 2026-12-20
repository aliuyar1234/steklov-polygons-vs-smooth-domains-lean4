module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cross-side Poisson kernel. `p` is π divided by the opening angle. -/

@[expose] public section

noncomputable section

namespace Steklov

open Filter MeasureTheory Real Set
open scoped Topology

abbrev Square := unitInterval × unitInterval

/-- Real restriction of the straightened conformal chart, continued by its
tangent lines beyond a small closed interval. Only its germ at zero matters. -/
structure Chart where
  h : ℝ → ℝ
  regular : ContDiff ℝ 1 h
  mono : StrictMono h
  base : h 0 = 0
  slope : deriv h 0 = 1

def sector (p x y : ℝ) := p ^ 2 * x ^ (p - 1) * y ^ (p - 1) / (x ^ p + y ^ p) ^ 2

def Chart.A (c : Chart) := dslope c.h 0

def Chart.kernel (c : Chart) (p t x y : ℝ) : ℝ :=
  p ^ 2 * x ^ (p - 1) * y ^ (p - 1) * deriv c.h (t * x ^ p) * deriv c.h (-(t * y ^ p)) /
    (x ^ p * c.A (t * x ^ p) + y ^ p * c.A (-(t * y ^ p))) ^ 2

variable {p a b : ℝ} (c : Chart)

lemma Chart.secant : c.A 0 = 1 := (dslope_same _ _).trans c.slope

lemma Chart.mul_A (x : ℝ) : x * c.A x = c.h x := by
  simpa only [sub_zero, c.base, smul_eq_mul, A] using sub_smul_dslope c.h 0 x

lemma Chart.pos (x : ℝ) : 0 < c.A x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have ht := c.mono h
    rw [c.base, ← c.mul_A] at ht
    by_contra! he
    exact ht.not_ge (mul_nonneg_of_nonpos_of_nonpos h.le he)
  · rw [c.secant]; norm_num
  · have ht := c.mono h
    rw [c.base, ← c.mul_A] at ht
    exact pos_of_mul_pos_right ht h.le

lemma Chart.contA : Continuous c.A :=
  continuousOn_univ.mp ((continuousOn_dslope (univ_mem (α := ℝ))).mpr
    ⟨c.regular.continuous.continuousOn, c.regular.differentiable one_ne_zero 0⟩)

/-- The two real coordinates on the line are `X(r)` and `-Y(t)` with
outward distances `r,t` from the vertex. -/
def Chart.pullback (p r t : ℝ) :=
  let X := fun u : ℝ => c.h (u ^ p)
  let Y := fun u : ℝ => -c.h (-(u ^ p))
  deriv X r * deriv Y t / (X r + Y t) ^ 2

lemma Chart.pullback_eq (hp : 1 < p) (r t : ℝ) : c.pullback p r t = c.kernel p 1 r t := by
  have hd := c.regular.differentiable one_ne_zero
  have hx := (hd (r ^ p)).hasDerivAt.comp r (Real.hasDerivAt_rpow_const (.inr hp.le))
  have hy := ((hd (-(t ^ p))).hasDerivAt.comp t
    (Real.hasDerivAt_rpow_const (.inr hp.le)).fun_neg).fun_neg
  have hneg : -c.h (-(t ^ p)) = t ^ p * c.A (-(t ^ p)) := by
    rw [← c.mul_A, neg_mul, neg_neg]
  unfold pullback kernel
  dsimp only [Function.comp_def] at hx hy ⊢
  rw [hx.deriv, hy.deriv, one_mul, one_mul, c.mul_A, hneg]
  ring

lemma Chart.rescale {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℝ) :
    s ^ 2 * c.kernel p 1 (s * x) (s * y) = c.kernel p (s ^ p) x y := by
  simp only [kernel, mul_rpow hs.le hx, mul_rpow hs.le hy, one_mul, rpow_sub_one hs.ne' p]
  rw [mul_assoc (s ^ p) (x ^ p), mul_assoc (s ^ p) (y ^ p), ← mul_add, mul_pow]
  have hsp := rpow_pos_of_pos hs p
  field_simp

private lemma kernel_limit (hp : 1 < p) {X : Type*} {l : Filter X}
    {t x y : X → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) (hx : Tendsto x l (𝓝 a))
    (hy : Tendsto y l (𝓝 b)) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun i => c.kernel p (t i) (x i) (y i)) l (𝓝 (c.kernel p t₀ a b)) := by
  have hp' : 0 ≤ p := by linarith
  have hq : 0 ≤ p - 1 := by linarith
  have Xp := hx.rpow_const (.inr hp')
  have Yp := hy.rpow_const (.inr hp')
  have u := ht.mul Xp
  have v := (ht.mul Yp).neg
  have hd := c.regular.continuous_deriv le_rfl
  have num := ((((hx.rpow_const (.inr hq)).const_mul (p ^ 2)).mul (hy.rpow_const (.inr hq))).mul
    (hd.continuousAt.tendsto.comp u)).mul (hd.continuousAt.tendsto.comp v)
  have den := ((Xp.mul (c.contA.continuousAt.tendsto.comp u)).add
    (Yp.mul (c.contA.continuousAt.tendsto.comp v))).pow 2
  exact num.div den (pow_ne_zero _ (add_pos_of_pos_of_nonneg
    (mul_pos (rpow_pos_of_pos ha _) (c.pos _))
    (mul_nonneg (rpow_nonneg hb _) (c.pos _).le)).ne')

private lemma average_limit (μ : Measure Square) [IsProbabilityMeasure μ]
    (f : ℕ → Square → ℝ) {z : ℝ} (hc : ∀ n, Continuous (f n))
    (h : ∀ w : ℕ → Square, Tendsto (fun n => f n (w n)) atTop (𝓝 z)) :
    Tendsto (fun n => ∫ w, f n w ∂μ) atTop (𝓝 z) := by
  choose x _ hx using fun n => isCompact_univ.exists_isMinOn univ_nonempty (hc n).continuousOn
  choose y _ hy using fun n => isCompact_univ.exists_isMaxOn univ_nonempty (hc n).continuousOn
  have hi (n) : Integrable (f n) μ := (hc n).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (h x).squeeze (h y)
  · intro n
    simpa using integral_mono (integrable_const (f n (x n))) (hi n) (fun _ => hx n (mem_univ _))
  · intro n
    simpa using integral_mono (hi n) (integrable_const (f n (y n))) (fun _ => hy n (mem_univ _))

def offset (a : ℝ) (l : ℕ) (w : unitInterval) : ℝ := a + (w : ℝ) / (l + 1 : ℝ)

lemma offset_le (a : ℝ) (l : ℕ) (w : unitInterval) : a ≤ offset a l w :=
  le_add_of_nonneg_right (div_nonneg w.2.1 (by positivity))

private lemma offset_limit (a : ℝ) (w : ℕ → unitInterval) :
    Tendsto (fun l => offset a l (w l)) atTop (𝓝 a) := by
  have h := squeeze_zero (fun l => div_nonneg (w l).2.1 (by positivity : (0 : ℝ) ≤ l + 1))
    (fun l => div_le_div_of_nonneg_right (w l).2.2 (by positivity))
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [offset, add_zero] using h.const_add a

lemma Chart.offset_continuous (hp : 1 < p) (ha : 0 < a) (hb : 0 ≤ b) (l : ℕ) (t : ℝ) :
    Continuous (fun w : Square => c.kernel p t (offset a l w.1) (offset b l w.2)) := by
  refine continuous_iff_continuousAt.mpr fun w => kernel_limit c hp tendsto_const_nhds
    (x := fun z : Square => offset a l z.1) (y := fun z : Square => offset b l z.2)
    ?_ ?_ (ha.trans_le (offset_le a l w.1)) (hb.trans (offset_le b l w.2))
  · exact (show Continuous fun z : Square => offset a l z.1 by unfold offset; fun_prop).continuousAt
  · exact (show Continuous fun z : Square => offset b l z.2 by unfold offset; fun_prop).continuousAt

/-- Poisson interaction of bumps after changing variables and rescaling.
`μ` is their normalized mass on the unit square. -/
def interaction (μ : Measure Square) (c : Chart) (p a b : ℝ) (l N : ℕ) :=
  ∫ w, c.kernel p ((N : ℝ)⁻¹ ^ p) (offset a l w.1) (offset b l w.2) ∂μ

/-- Both scales may tend to infinity at arbitrary relative speeds. This includes
the offset `b = 0`; the bumps themselves stay on their respective open rays. -/
theorem blowup (μ : Measure Square) [IsProbabilityMeasure μ] (hp : 1 < p)
    (ha : 0 < a) (hb : 0 ≤ b) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun l => interaction μ c p a b l (N l)) atTop (𝓝 (sector p a b)) := by
  let t (l : ℕ) := ((N l : ℝ)⁻¹) ^ p
  let f (l : ℕ) (w : Square) := c.kernel p (t l) (offset a l w.1) (offset b l w.2)
  have hc (l) : Continuous (f l) := c.offset_continuous hp ha hb l (t l)
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat.comp hN).rpow_const_nhds_zero (by linarith)
  have hw (w : ℕ → Square) : Tendsto (fun l => f l (w l)) atTop (𝓝 (sector p a b)) := by
    have h := kernel_limit c hp ht (offset_limit a fun l => (w l).1)
      (offset_limit b fun l => (w l).2) ha hb
    simpa only [f, Chart.kernel, sector, zero_mul, neg_zero, c.secant, c.slope, mul_one] using h
  exact average_limit μ f hc hw

theorem sector_mismatch (hp : 1 < p) :
    sector p 2 2 + sector p 2 0 < sector p 3 1 + sector p 1 1 := by
  have hd (x : ℝ) (hx : 0 < x) : sector p x x = p ^ 2 / (4 * x ^ 2) := by
    rw [sector, rpow_sub_one hx.ne', ← two_mul]
    have h := rpow_pos_of_pos hx p
    field_simp
    ring
  have h0 : sector p 2 0 = 0 := by simp [sector, zero_rpow (sub_pos.mpr hp).ne']
  have h3 : 0 ≤ sector p 3 1 := by unfold sector; positivity
  rw [h0, hd 2 (by norm_num), hd 1 (by norm_num)]
  nlinarith

end Steklov
