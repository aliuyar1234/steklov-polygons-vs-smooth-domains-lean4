module

public import Steklov.StripEnergy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An upper bound on the Dirichlet energy of arbitrary finite combinations
of the collar lifts. The constants may depend on the particular collar. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Tube

open MeasureTheory Set Real Filter Pole Collar
open scoped RealInnerProductSpace Topology

variable {Ω : Set ℂ} {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Frame} (c : Tube l h F)

private lemma frame_bound {d M A B : ℝ} {w : Frame} {x : ℂ}
    (hj : 1/2 ≤ jac w) (h₁ : ‖w.1‖ ≤ M) (h₂ : ‖w.2‖ ≤ M)
    (ha : √π * d^2 * ⟪x,w.1⟫ = A) (hb : √π * d^2 * ⟪x,w.2⟫ = B) :
    d^4 * jac w * (π * ‖x‖^2) ≤ 4*M^2 * (A^2+B^2) := by
  have hg := gram (√π * d^2) x w
  rw [ha,hb,mul_pow,sq_sqrt pi_pos.le] at hg
  have hs := sq_nonneg ‖B • w.1 + A • w.2‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at hs
  have hj' : 0 ≤ jac w := le_trans (by norm_num) hj
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg B)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (sq_nonneg A)
  linear_combination 2*hg + 4*hu + 4*hv + 2*hs + 2*d^4*π*jac w*‖x‖^2*hj

private def horiz (h : ℝ) (b : Mode → ℝ) (t : ℝ) (i : Mode) :=
  b i * (freq i * profile h (freq i) t)

private def vert (h : ℝ) (b : Mode → ℝ) (t : ℝ) (i : Mode) := b i * -speed h (freq i) t

private def flat (h : ℝ) (b : Mode → ℝ) (S : Finset Mode) (s t : ℝ) :=
  (∑ i ∈ S, horiz h b t i * rate i s)^2 + (∑ i ∈ S, vert h b t i * trig i s)^2

private lemma flat_nonneg (h : ℝ) (b : Mode → ℝ) (S : Finset Mode) (s t : ℝ) :
    0 ≤ flat h b S s t := add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma flat_integral (h : ℝ) (b : Mode → ℝ) (S : Finset Mode) (t : ℝ) :
    IntegrableOn (fun s => flat h b S s t) circle ∧
    (∫ s in circle, flat h b S s t) = π * ∑ i ∈ S, (b i)^2 * radial h (freq i) t := by
  have hi (a : Mode → ℝ) (w : Mode → ℝ → ℝ) (hw : ∀ i, Continuous (w i)) :
      IntegrableOn (fun s => (∑ i ∈ S, a i * w i s)^2) circle :=
    ((continuous_finsetSum S (fun i _ => continuous_const.mul (hw i))).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have h₁ := hi (horiz h b t) rate rate_cont
  have h₂ := hi (vert h b t) trig trig_cont
  refine ⟨h₁.add h₂,?_⟩
  unfold flat
  rw [integral_add h₁ h₂,modes_sq _ _ rate rate_cont rate_product,
    modes_sq _ _ trig trig_cont trig_product,← mul_add,← Finset.sum_add_distrib]
  exact congrArg (π * ·) (Finset.sum_congr rfl fun i _ => by unfold horiz vert radial; ring)

private lemma domination (ho : IsOpen Ω) {f : ℂ → ℝ} (hi : IntegrableOn f Ω)
    (hn : ∀ z, 0 ≤ f z) (hz : ∀ z, (c.r =ᶠ[𝓝 z] fun _ => h) → f z = 0)
    (S : Finset Mode) (b : Mode → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ z ∈ c.good, l.d^4 * jac (F z.re z.im) * f (c.φ z) ≤ C * flat h b S z.re z.im) :
    (∫ z in Ω, f z) ≤ C * (π * ((1 + (1+6/h)^2) * ∑ i ∈ S, freq i * (b i)^2)) := by
  classical
  let G (s t : ℝ) := if (⟨s,t⟩ : ℂ) ∈ c.good then
    l.d^4 * jac (F s t) * f (c.φ ⟨s,t⟩) else 0
  have hp (s t) : 0 ≤ G s t ∧ G s t ≤ C * flat h b S s t := by
    unfold G
    split
    · rename_i hg
      exact ⟨mul_nonneg (mul_nonneg (by positivity) (c.orientation _ hg).le) (hn _),he _ hg⟩
    · exact ⟨le_rfl,mul_nonneg hC (flat_nonneg ..)⟩
  rw [c.change ho hi hz G (fun z h => by simp [G,h])]
  refine le_trans (b := ∫ t in Ioo 0 h, C * (π * ∑ i ∈ S, (b i)^2 * radial h (freq i) t)) ?_ ?_
  · have hc : Continuous (fun t => C * (π * ∑ i ∈ S, (b i)^2 * radial h (freq i) t)) :=
      continuous_const.mul (continuous_const.mul (continuous_finsetSum S
        fun i _ => continuous_const.mul (radial_cont _ _)))
    refine integral_mono_of_nonneg (.of_forall fun t => integral_nonneg fun s => (hp s t).1)
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (.of_forall fun t => ?_)
    have hf := flat_integral h b S t
    dsimp only
    rw [← hf.2,← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun s => (hp s t).1) (hf.1.const_mul _)
      (.of_forall fun s => (hp s t).2)
  · rw [integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (strip_bound S b c.pos) pi_pos.le) hC

private def fieldSum (S : Finset Mode) (b : Mode → ℝ) (z : ℂ) :=
  ∑ i ∈ S, b i • gradient (c.wave i (profile h (freq i))) z

private lemma cost_bound (hj : ∀ t ∈ Ioo 0 h, ∀ s ∈ circle, 1/2 ≤ jac (F s t))
    (S : Finset Mode) (b : Mode → ℝ) {z : ℂ} (hz : z ∈ c.good) :
    l.d^4 * jac (F z.re z.im) * (π * ‖c.fieldSum S b (c.φ z)‖^2) ≤
      4*((c.K:ℝ)/l.d^2)^2 * flat h b S z.re z.im := by
  have hw {v w : ℂ} (hv : ‖v‖ = 1) (he : fderiv ℝ c.φ z v = l.d^2 • w) :
      ‖w‖ ≤ (c.K:ℝ)/l.d^2 := by
    have hn := (fderiv ℝ c.φ z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ c.lip) v
    rw [hv,mul_one,he,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at hn
    exact (le_div_iff₀ (pow_pos l.pos 2)).mpr hn
  have he (i : Mode) := c.components i (by unfold speed profile; fun_prop)
    (profile_deriv h (freq i)) hz
  refine frame_bound (hj _ (c.coords hz).2 _ (c.coords hz).1)
    (hw (norm_one) (c.first _ hz)) (hw Complex.norm_I (c.second _ hz)) ?_ ?_
  · simp only [fieldSum,sum_inner,real_inner_smul_left,Finset.mul_sum,horiz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm _ (b i),(he i).1,mul_assoc (b i)]
  · simp only [fieldSum,sum_inner,real_inner_smul_left,Finset.mul_sum,vert]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm _ (b i),(he i).2,mul_assoc]

include c in
theorem bounded_lifts (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (a : Dial Ω) (ha : a.γ = l.γ) (hj : ∀ t ∈ Ioo 0 h, ∀ s ∈ circle, 1/2 ≤ jac (F s t)) :
    ∃ (x : Mode → Field Ω) (C : ℝ), 0 ≤ C ∧ (∀ i, (x i,a.d • a.axis i) ∈ pairs Ω) ∧
      ∀ (S : Finset Mode) (b : Mode → ℝ),
        ‖∑ i ∈ S, b i • x i‖^2 ≤ C * ∑ i ∈ S, freq i * (b i)^2 := by
  have hx (i : Mode) := c.wave_pair ho hb a ha (by unfold speed profile; fun_prop)
    (profile_deriv h (freq i)) (by simp [profile]) i
  choose x hp he using hx
  let C := 4*((c.K:ℝ)/l.d^2)^2
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨x,C*(1+(1+6/h)^2),by positivity,hp,fun S b => ?_⟩
  let y := ∑ i ∈ S, b i • x i
  let f (z) := π * ‖c.fieldSum S b z‖^2
  have hy : (y : ℂ → ℂ) =ᵐ[area Ω] c.fieldSum S b := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr (fun i => Lp.coeFn_smul (b i) (x i))] with z h₁ h₂
    simp only [fieldSum,Finset.sum_apply,h₂,Pi.smul_apply,h₁]
  have hf : (fun z => π * ‖y z‖^2) =ᵐ[area Ω] f := hy.mono fun z hz => by simp only [f,hz]
  have hi : IntegrableOn f Ω := ((Lp.memLp y).norm.integrable_sq.const_mul π).congr hf
  have hz (z) (hh : c.r =ᶠ[𝓝 z] fun _ => h) : f z = 0 := by
    have hw (i) : c.wave i (profile h (freq i)) =ᶠ[𝓝 z] Function.const ℂ 0 := by
      filter_upwards [hh] with w he; simp [wave,model,he,profile,c.pos.ne']
    simp only [f,fieldSum,(hw _).gradient_eq,gradient_const]; simp
  have H := c.domination ho hi (fun z => mul_nonneg pi_pos.le (sq_nonneg _)) hz S b hc
    (fun _ h => c.cost_bound hj S b h)
  have eq : (∫ z in Ω, f z) = π * ‖y‖^2 := by
    change (∫ z, f z ∂area Ω) = _
    rw [← integral_congr_ae hf,integral_const_mul,← real_inner_self_eq_norm_sq y,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [eq] at H
  exact le_of_mul_le_mul_left (H.trans_eq (by ring)) pi_pos

end Steklov.Plane.Tube
