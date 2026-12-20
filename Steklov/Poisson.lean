module

public import Steklov.Probes
public import Steklov.Sector
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the local Poisson identity for arbitrary smooth traces on opposite
open sides to the rescaled interaction of the two translated profiles. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- `poisson` uses the unscaled cross kernel `X'(r)Y'(t)/(X(r)+Y(t))²` in
the chart with coordinates `X(r), -Y(t)`. Both distances are positive. -/
structure Corner (D : Modes H B) (p : ℝ) extends Arcs D where
  chart : Chart
  radius : ℝ
  radius_pos : 0 < radius
  poisson : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    tsupport f ⊆ Ioo 0 radius → tsupport g ⊆ Ioo 0 radius →
    -π * ⟪put f, put (fun s => g (-s))⟫ =
      ∫ z : ℝ × ℝ, f z.1 * g z.2 * chart.pullback p z.1 z.2

def clip (w : ℝ × ℝ) : Square :=
  (projIcc 0 1 zero_le_one w.1, projIcc 0 1 zero_le_one w.2)

/-- Probability density `ρ(w₁)ρ(w₂)` on the square. The clipping map only
affects points where this density is zero. -/
def mass : Measure Square := Measure.map clip <|
  volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1 * ρ z.2))

private lemma integral_mass (f : Square → ℝ) (hf : Continuous f) :
    (∫ w, f w ∂mass) = ∫ z : ℝ × ℝ, ρ z.1 * ρ z.2 * f (clip z) := by
  have hc : Continuous clip := by unfold clip; fun_prop
  have hd : Continuous (fun z : ℝ × ℝ => ρ z.1 * ρ z.2) :=
    (smooth_ρ.continuous.comp continuous_fst).mul (smooth_ρ.continuous.comp continuous_snd)
  rw [mass, integral_map hc.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (ρ_nonneg _) (ρ_nonneg _)), smul_eq_mul]

instance : IsProbabilityMeasure mass := by
  have hm := integral_mass (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one] at hm
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_ρ, mul_one] at hm
  exact isProbabilityMeasure_iff_real.mpr hm

private lemma recenter (f : ℝ × ℝ → ℝ) (d : ℝ × ℝ) {m : ℝ} (hm : 0 < m) :
    (∫ z, f z) = ∫ w, (m ^ 2)⁻¹ * f (m⁻¹ • (w + d)) := by
  rw [Measure.volume_eq_prod, integral_const_mul, integral_add_right_eq_self (fun w => f (m⁻¹ • w)),
    Measure.integral_comp_inv_smul_of_nonneg (volume.prod volume) f hm.le, smul_eq_mul,
    Module.finrank_prod, Module.finrank_self, one_add_one_eq_two,
    inv_mul_cancel_left₀ (by positivity)]

private lemma substitute (c : Chart) {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 ≤ b)
    (l : ℕ) {N : ℕ} (hN : 0 < N) :
    (∫ z : ℝ × ℝ, probe l N a z.1 * probe l N b z.2 * c.pullback p z.1 z.2) =
      interaction mass c p a b l N := by
  let L := (l : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hn : 0 < (N : ℝ) := by positivity
  have hd : 0 < L * (N : ℝ) := by positivity
  have he (u v : ℝ) : probe l N v ((L * N)⁻¹ * (u + L * v)) = L * ρ u := by
    unfold probe
    dsimp only
    rw [mul_inv_cancel_left₀ hd.ne', add_sub_cancel_right]
  have hs (u v : ℝ) (hu : ρ u ≠ 0) : (L * N)⁻¹ * (u + L * v) =
      (N : ℝ)⁻¹ * offset v l (projIcc 0 1 zero_le_one u) := by
    have hmem := Ioo_subset_Icc_self (support_ρ (subset_tsupport ρ hu))
    rw [offset, projIcc_of_mem _ hmem]
    change _ = (N : ℝ)⁻¹ * (v + u / L)
    field_simp
    ring
  rw [recenter _ (L * a, L * b) hd, interaction,
    integral_mass _ (c.offset_continuous hp ha hb _ _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [he, he, c.pullback_eq hp]
  by_cases hx : ρ w.1 = 0
  · simp [hx]
  by_cases hy : ρ w.2 = 0
  · simp [hy]
  rw [hs _ _ hx, hs _ _ hy,
    ← c.rescale (inv_pos.mpr hn) (ha.le.trans (offset_le a l (clip w).1))
      (hb.trans (offset_le b l (clip w).2)) p]
  dsimp only [clip]
  field_simp

variable {D : Modes H B} {p : ℝ}

theorem Corner.local_energy (c : Corner D p) (hp : 1 < p) (l : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, 0 < a → a ≤ 3 → 0 ≤ b → b ≤ 2 →
      -π * ⟪c.F l N a, c.G l N b⟫ = interaction mass c.chart p a b l N := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 / c.radius))] with N hN hr
  have hn : 0 < (N : ℝ) := by positivity
  have hs (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 3) : tsupport (probe l N a) ⊆ Ioo 0 c.radius := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := probe_support hx
    exact ⟨pos_of_mul_pos_right (ha.trans_lt h₁) hn.le,
      lt_of_mul_lt_mul_left (by linarith [(div_lt_iff₀ c.radius_pos).mp hr]) hn.le⟩
  intro a b ha ha' hb hb'
  have he : probe l (-(N : ℝ)) b = fun s => probe l N b (-s) := by
    ext; unfold probe; ring_nf
  rw [Arcs.F, Arcs.G, he, c.poisson _ _ (smooth_probe _ _ _) (smooth_probe _ _ _)
    (hs a ha.le ha') (hs b hb (by linarith))]
  exact substitute c.chart hp ha hb l hN

end Steklov
