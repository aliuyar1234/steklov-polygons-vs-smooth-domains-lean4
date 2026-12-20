module

public import Steklov.Stokes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The physical boundary axes and all their Stokes tests from one collar.
The auxiliary extensions used here need not minimize Dirichlet energy. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Filter MeasureTheory Set Real Collar Pole
open scoped RealInnerProductSpace ContDiff Topology

variable {Ω : Set ℂ} {h : ℝ} {F : ℝ → ℝ → Frame} {l : Loop Ω}

private lemma by_parts (i : Mode) {g : ℝ → ℝ} (hc : AbsolutelyContinuousOnInterval g (-π) π)
    (he : g (-π) = g π) :
    (∫ s in period, trig i s * deriv g s) = -(∫ s in period, freq i * rate i s * g s) := by
  have ht : ContDiff ℝ 1 (trig i) := by unfold trig; split <;> fun_prop
  have hd : deriv (trig i) = fun s => freq i * rate i s := funext fun s => (trig_deriv i s).deriv
  have hp : trig i (-π) = trig i π := by
    have hs : sin (freq i * π) = 0 := by simpa [freq] using sin_nat_mul_pi (i.2+1)
    simp [trig,mul_neg,hs]
  have h := ht.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hc
  rw [hd,hp,he,sub_self,zero_sub,intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at h
  rwa [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]

namespace Tube

variable (c : Tube l h F)

include c in
private lemma on_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Mode)
    {x : Field Ω} {y : Data Ω} (hp : (x,y) ∈ pairs Ω)
    (hy : ∀ᵐ s ∂volume.restrict period, y (l.γ s) = trig i s / √π)
    (z) (hz : z ∈ tests Ω) :
    ⟪turn Ω ((freq i)⁻¹ • x),z.1⟫ = ∫ s in period, rate i s * z.2 (l.γ s) / √π := by
  obtain ⟨g,hg,hx,hu⟩ := hz
  have hh : (∫ s in period, deriv (g ∘ l.γ) s * y (l.γ s)) =
      (∫ s in period, trig i s * deriv (g ∘ l.γ) s) / √π := by
    rw [← integral_div]
    exact integral_congr_ae (hy.mono fun _ hs => by simp only [hs]; ring)
  have ht := by_parts i (l.along hb hg).1 (congrArg g l.ends)
  rw [map_smul,real_inner_smul_left,turn_inner,c.stokes_pair ho hb hg hx hp,hh,ht]
  simp_rw [mul_assoc,integral_const_mul]
  have hf := freq_pos i
  rw [neg_div,neg_neg,← mul_div_assoc,inv_mul_cancel_left₀ hf.ne',← integral_div]
  exact integral_congr_ae ((l.pull (P := fun t => z.2 t = g t) hu).mono
    fun _ h => by simp only [Function.comp_apply,h])

include c in
theorem dial (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ a : Dial Ω, a.γ = l.γ ∧ a.d = l.d := by
  have H (i) := c.pair ho hb i (b := fun _ => 0) (u := fun _ => 1) continuous_const
    (fun _ => by simpa using hasDerivAt_const _ (1:ℝ)) rfl
  choose x y hp _ hy using H
  let a (i : Mode) := l.d⁻¹ • y i
  have ha (i : Mode) : ∀ᵐ s ∂volume.restrict period, a i (l.γ s) = trig i s / (l.d*√π) := by
    filter_upwards [hy i,l.pull (P := fun z => a i z = _) (Lp.coeFn_smul l.d⁻¹ (y i))] with s hh hs
    simp only [hs,Pi.smul_apply,smul_eq_mul,hh]; ring
  have hv (i : Mode) : ∀ᵐ s ∂volume.restrict period, velocity a i (l.γ s) = rate i s / (l.d*√π) := by
    obtain ⟨j,k⟩ := i
    fin_cases j
    · filter_upwards [ha (1,k),l.pull (P := fun z => (-a (1,k)) z = _)
        (Lp.coeFn_neg _)] with s ht hn
      change (-a (1,k)) (l.γ s) = _
      rw [hn,Pi.neg_apply,ht]; simp [rate,trig,freq,neg_div]
    · simpa [velocity,Fin.rev,rate,trig,freq] using ha (0,k)
  have he (i : Mode) : ∃ u : Field Ω, (u,l.d • a i) ∈ pairs Ω ∧
      ∀ z ∈ tests Ω, ⟪turn Ω ((freq i)⁻¹ • u),z.1⟫ = l.d⁻¹ * ⟪velocity a i,z.2⟫ := by
    refine ⟨x i,by simpa [a,l.pos.ne'] using hp i,fun z hz => ?_⟩
    rw [c.on_test ho hb i (hp i) (hy i) z hz,l.integral,← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae ((hv i).mono fun s hs => ?_)
    have := l.pos; simp only [hs]; field_simp
  exact ⟨⟨l.d,l.pos,l.γ,l.lip.continuous,l.on_edge,l.length,a,ha,he⟩,rfl,rfl⟩

end Tube
end Steklov.Plane
