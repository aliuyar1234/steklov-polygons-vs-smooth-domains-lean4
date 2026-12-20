module

public import Steklov.Gagliardo
public import Steklov.Addresses
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take arclength differences across the cut as well as within each arc.
The Lipschitz inverse of the collar compares the physical chord with the
chord of the phase circle, even at the vertices. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Half

open MeasureTheory Filter Real Function Set Pole
open scoped ENNReal

variable {Ω : Set ℂ} {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Collar.Frame}
  {f : ℝ → ℝ}

lemma shift_integral (hp : Periodic f (2*π)) (u : ℝ) :
    (∫ s in period, f (s+u)) = ∫ s in period, f s := by
  simp only [period,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),intervalIntegral.integral_comp_add_right]
  simpa only [show -π+u+2*π = π+u by ring,show -π+2*π = π by ring] using
    hp.intervalIntegral_add_eq (-π+u) (-π)

private lemma shift_one (hp : Periodic f (2*π)) (hi : IntegrableOn f period) (u : ℝ) :
    IntegrableOn (fun s => f (s+u)) period := by
  have h := intervalIntegrable_iff_integrableOn_Icc_of_le (f := f) (μ := volume)
    (neg_le_self pi_pos.le)
  have hh := hp.intervalIntegrable (t := -π) (by positivity)
    (by rw [show -π+2*π = π by ring]; exact h.mpr hi) (-π+u) (π+u)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self pi_pos.le)).mp
  simpa only [add_sub_cancel_right] using hh.comp_add_right u

private lemma shift_iff (hp : Periodic f (2*π)) (u : ℝ) :
    IntegrableOn f period ↔ IntegrableOn (fun s => f (s+u)) period := by
  refine ⟨fun h => shift_one hp h u,fun h => ?_⟩
  have hp' : Periodic (fun s => f (s+u)) (2*π) := fun s => by dsimp; rw [add_right_comm,hp]
  simpa using shift_one hp' h (-u)

lemma shift_lp (hp : Periodic f (2*π)) (hm : Measurable f)
    (hi : MemLp f 2 (volume.restrict period)) (u : ℝ) :
    MemLp (fun s => f (s+u)) 2 (volume.restrict period) :=
  (memLp_two_iff_integrable_sq (hm.comp (measurable_id.add measurable_const)).aestronglyMeasurable).mpr
    (shift_one (f := fun s => f s^2) (fun s => congrArg (· ^ 2) (hp s)) hi.integrable_sq u)

def chord (x : ℝ) := 2 - 2 * cos x

lemma chord_nonneg (x : ℝ) : 0 ≤ chord x := by unfold chord; linarith [cos_le_one x]

private lemma arc_bound {x : ℝ} (hx : x ∈ period) : x^2 ≤ π^2 * chord x := by
  have ha : |(2:ℝ)| = 2 := abs_of_pos zero_lt_two
  have ht := mul_abs_le_abs_sin (x := x/2) (by
    rw [abs_div,ha]; exact div_le_div_of_nonneg_right (abs_le.mpr hx) zero_le_two)
  rw [abs_div,ha,show 2/π*(|x|/2) = |x|/π by ring,div_le_iff₀ pi_pos] at ht
  have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [mul_pow,sq_abs,sq_abs,sin_sq_eq_half_sub,show 2*(x/2) = x by ring] at he
  unfold chord
  nlinarith only [he,mul_nonneg (sq_nonneg π) (sub_nonneg.mpr (cos_le_one x))]

lemma chord_pos {x : ℝ} (hx : x ∈ period) (hn : x ≠ 0) : 0 < chord x :=
  pos_of_mul_pos_right ((sq_pos_of_ne_zero hn).trans_le (arc_bound hx)) (sq_nonneg _)

private lemma phase (c : Tube l h F) (s : ℝ) : c.e (l.γ s) = Complex.exp (s*Complex.I) := by
  obtain ⟨n,hn⟩ := wrap s
  rw [← Complex.ofReal_zsmul,← Complex.ofReal_sub,Complex.ofReal_re] at hn
  have hp : Periodic (fun t : ℝ => Complex.exp (t*Complex.I)) (2*π) := fun t => by
    push_cast; exact Complex.exp_mul_I_periodic t
  rw [← l.periodic.sub_zsmul_eq n,← hp.sub_zsmul_eq n]
  have hs := Ico_subset_Icc_self hn
  rw [← c.base _ hs]
  exact (c.address _ hs 0 (left_mem_Icc.mpr c.pos.le)).2

private lemma chords (c : Tube l h F) (s : ℝ) {u : ℝ} (hu : u ∈ period) :
    chord u ≤ (c.K : ℝ)^2 * dist (l.γ (s+u)) (l.γ s)^2 ∧
    dist (l.γ (s+u)) (l.γ s)^2 ≤ (l.d^2*π)^2 * chord u := by
  constructor
  · have h := pow_le_pow_left₀ dist_nonneg (c.phase.dist_le_mul (l.γ (s+u)) (l.γ s)) 2
    rw [mul_pow,phase,phase,dist_eq_norm,Complex.ofReal_add,add_mul,Complex.exp_add,
      ← mul_sub_one,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_sub_sq_real,
      Complex.norm_exp_ofReal_mul_I,norm_one] at h
    simp [Complex.inner] at h
    unfold chord; linarith only [h]
  · have ht : dist (l.γ (s+u)) (l.γ s) ≤ l.d^2*|u| := by
      simpa only [Real.dist_eq,add_sub_cancel_left] using! l.lip.dist_le_mul (s+u) s
    refine (pow_le_pow_left₀ dist_nonneg ht 2).trans ?_
    rw [mul_pow,sq_abs,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (arc_bound hu) (sq_nonneg _)

abbrev μ := (volume : Measure ℝ).restrict period

private lemma translate (l : Loop Ω) {g : ℂ × ℂ → ℝ} (hg : Measurable g) :
    Integrable g ((edge Ω).prod (edge Ω)) ↔
      Integrable (fun p : ℝ × ℝ => g (l.γ (p.2+p.1),l.γ p.2)) (μ.prod μ) := by
  have hm := l.lip.continuous.measurable
  have ha := hg.comp (hm.prodMap hm)
  have hb : Measurable (fun p : ℝ × ℝ => g (l.γ (p.2+p.1),l.γ p.2)) := by fun_prop
  have hn := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos l.pos 2)
  rw [l.length,Measure.prod_smul_right,Measure.prod_smul_left,Measure.map_prod_map _ _ hm hm,
    integrable_smul_measure hn ENNReal.ofReal_ne_top,integrable_smul_measure hn ENNReal.ofReal_ne_top,
    integrable_map_measure hg.aestronglyMeasurable (hm.prodMap hm).aemeasurable,
    integrable_prod_iff' ha.aestronglyMeasurable,integrable_prod_iff' hb.aestronglyMeasurable]
  have hp (s) : Periodic (fun t => g (l.γ t,l.γ s)) (2*π) := fun _ => by dsimp; rw [l.periodic]
  refine and_congr (eventually_congr (.of_forall fun s => ?_)) ?_
  · simpa only [add_comm _ s] using! shift_iff (hp s) s
  · refine iff_of_eq (congrArg (fun f => Integrable f μ) (funext fun s => ?_))
    simpa only [add_comm _ s] using! (shift_integral (f := fun t => ‖g (l.γ t,l.γ s)‖)
      (fun t => congrArg norm (hp s t)) s).symm

def increment (f : ℝ → ℝ) (u s : ℝ) := (f (s+u) - f s)^2 / chord u

private lemma compare {a b x C : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ C*a) :
    ‖x^2 / a‖ ≤ C*(x^2/b) := by
  rw [norm_of_nonneg (by positivity),← mul_div_assoc,div_le_div_iff₀ ha hb]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg x)).trans_eq (by ring)

theorem increments (c : Tube l h F) (b : Data Ω) (hL : MemLp (b ∘ l.γ) 2 μ) :
    (∃ f : Half Ω, value Ω f = b) ↔
      IntegrableOn (fun u => ∫ s in period, increment (b ∘ l.γ) u s) period := by
  let f := b ∘ l.γ
  have hm := (Lp.stronglyMeasurable b).measurable
  have hf : Measurable f := hm.comp l.lip.continuous.measurable
  have hp : Periodic f (2*π) := fun _ => congrArg b (l.periodic _)
  let G (p : ℝ × ℝ) := increment f p.1 p.2
  have hg : Measurable G := by unfold G increment chord; fun_prop
  have hd : Measurable (differenceQuotient b) := by unfold differenceQuotient; fun_prop
  rw [range,memLp_two_iff_integrable_sq hd.aestronglyMeasurable,translate l (hd.pow_const 2)]
  refine Iff.trans (b := Integrable G (μ.prod μ)) ?_ ?_
  · have hi : ∀ᵐ p ∂μ.prod μ, p.1 ∈ period ∧ p.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Icc).and (μ.ae_ne 0))
    have hu (s u : ℝ) (hx : u ∈ period ∧ u ≠ 0) : 0 < dist (l.γ (s+u)) (l.γ s)^2 :=
      pos_of_mul_pos_right ((chord_pos hx.1 hx.2).trans_le (chords c s hx.1).1) (sq_nonneg _)
    constructor
    · intro h
      refine (h.const_mul ((l.d^2*π)^2)).mono' hg.aestronglyMeasurable ?_
      filter_upwards [hi] with p hp
      unfold differenceQuotient; rw [div_pow]
      exact compare (chord_pos hp.1 hp.2) (hu _ _ hp) (chords c p.2 hp.1).2
    · intro h
      have hm := l.lip.continuous.measurable
      refine (h.const_mul ((c.K:ℝ)^2)).mono' ((hd.pow_const 2).comp
        ((hm.comp (measurable_snd.add measurable_fst)).prodMk (hm.comp measurable_snd))).aestronglyMeasurable ?_
      filter_upwards [hi] with p hp
      unfold differenceQuotient; rw [div_pow]
      exact compare (hu _ _ hp) (chord_pos hp.1 hp.2) (chords c p.2 hp.1).1
  · have hi (u : ℝ) : Integrable (fun s => G (u,s)) μ :=
      ((shift_lp hp hf hL u).sub hL).integrable_sq.div_const (chord u)
    rw [integrable_prod_iff hg.aestronglyMeasurable,and_iff_right (.of_forall hi)]
    simp only [G,increment,norm_of_nonneg (div_nonneg (sq_nonneg _) (chord_nonneg _))]; rfl

end Steklov.Plane.Half
