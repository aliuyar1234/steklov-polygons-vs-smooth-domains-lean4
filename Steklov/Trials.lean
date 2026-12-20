module

public import Steklov.Tube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Construct the two Euclidean extensions and calculate their joint
Dirichlet integral. No orthogonality of the two collar directions is needed. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Set Filter Real Collar Pole
open scoped RealInnerProductSpace ContDiff Topology NNReal

variable {Ω : Set ℂ} {h : ℝ} {F : ℝ → ℝ → Frame} {l : Loop Ω}

def rate (i : Mode) (s : ℝ) := if i.1 = 0 then -sin (freq i*s) else cos (freq i*s)

lemma trig_deriv (i : Mode) (s : ℝ) : HasDerivAt (trig i) (freq i * rate i s) s := by
  have h := (hasDerivAt_id' s).const_mul (freq i)
  unfold trig
  by_cases hi : i.1 = 0
  · simpa [rate,hi,mul_comm] using h.cos
  · simpa [rate,hi,mul_comm] using h.sin

lemma Loop.pull (a : Loop Ω) {P : ℂ → Prop} (hp : ∀ᵐ z ∂edge Ω, P z) :
    ∀ᵐ s ∂volume.restrict period, P (a.γ s) := by
  have hn := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos a.pos 2)
  rw [a.length,Measure.ae_ennreal_smul_measure_eq hn] at hp
  exact ae_of_ae_map a.lip.continuous.aemeasurable hp

namespace Tube

variable (c : Tube l h F) {u b : ℝ → ℝ}

def model (i : Mode) (u : ℝ → ℝ) (y : ℂ × ℝ) : ℝ :=
  (if i.1 = 0 then (y.1^(i.2+1)).re else (y.1^(i.2+1)).im) * u y.2 * (√π)⁻¹

private lemma regular_model (i : Mode) (hc : Continuous b) (hu : ∀ t, HasDerivAt u (-b t) t) :
    ContDiff ℝ 1 (model i u) := by
  have hd : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr ⟨fun x => (hu x).differentiableAt,by
    rw [show deriv u = fun t => -b t from funext fun t => (hu t).deriv]; exact hc.neg⟩
  have hp : ContDiff ℝ 1 (fun y : ℂ × ℝ => y.1^(i.2+1)) := by fun_prop
  unfold model
  by_cases hi : i.1 = 0 <;> simp only [hi,ite_true,ite_false]
  · exact ((Complex.reCLM.contDiff.comp hp).mul (hd.comp contDiff_snd)).mul contDiff_const
  · exact ((Complex.imCLM.contDiff.comp hp).mul (hd.comp contDiff_snd)).mul contDiff_const

def wave (i : Mode) (u : ℝ → ℝ) (z : ℂ) := model i u (c.e z,c.r z)

lemma wave_lip (i : Mode) (hc : Continuous b) (hu : ∀ t, HasDerivAt u (-b t) t) :
    ∃ K, LipschitzWith K (c.wave i u) := by
  obtain ⟨K,hK⟩ := (regular_model i hc hu).contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall (0:ℂ) c.K).prod (convex_Icc 0 h))
    ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hp (z : ℂ) : c.e z ∈ Metric.closedBall 0 (c.K:ℝ) := by simpa using c.bound z
  exact ⟨_,lipschitzOnWith_univ.mp (hK.comp (c.phase.prodMk c.radius).lipschitzOnWith
    fun z _ => ⟨hp z,c.depth z⟩)⟩

lemma value (i : Mode) (u : ℝ → ℝ) {s t : ℝ} (hs : s ∈ period) (ht : t ∈ Icc 0 h) :
    c.wave i u (c.φ ⟨s,t⟩) = trig i s * u t * (√π)⁻¹ := by
  have he : ↑(i.2+1:ℕ) * ((s:ℂ) * Complex.I) = ↑(freq i*s) * Complex.I := by
    simp [freq,mul_assoc]
  simp only [wave,model,(c.address s hs t ht).1,(c.address s hs t ht).2,
    ← Complex.exp_natCast_mul,he,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,trig]

lemma base_value (i : Mode) (hu : u 0 = 1) {s} (hs : s ∈ period) :
    c.wave i u (l.γ s) = trig i s / √π := by
  rw [← c.base s hs,c.value i u hs (left_mem_Icc.mpr c.pos.le),hu,mul_one,div_eq_mul_inv]

lemma components (i : Mode) (hc : Continuous b) (hu : ∀ t, HasDerivAt u (-b t) t)
    {z : ℂ} (hz : z ∈ c.good) :
    let X := gradient (c.wave i u) (c.φ z)
    let W := F z.re z.im
    √π * l.d^2 * ⟪X,W.1⟫ = (freq i*u z.im) * rate i z.re ∧
    √π * l.d^2 * ⟪X,W.2⟫ = -b z.im * trig i z.re := by
  have hd : DifferentiableAt ℝ (c.wave i u) (c.φ z) :=
    (regular_model i hc hu).differentiable one_ne_zero _ |>.comp (c.φ z)
      ((c.inverse z hz).2.prodMk (c.inverse z hz).1)
  have he : c.wave i u ∘ c.φ =ᶠ[𝓝 z] fun y => trig i y.re * u y.im * (√π)⁻¹ := by
    filter_upwards [c.regular.mem_nhds hz] with y hy
    exact c.value i u (Ioo_subset_Icc_self (c.coords hy).1) (Ioo_subset_Icc_self (c.coords hy).2)
  have ha := (trig_deriv i z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have ht := (hu z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hd' := ((ha.fun_mul ht).mul_const (√π)⁻¹).congr_of_eventuallyEq he
  have eq := ((hd.hasFDerivAt.comp z (c.diff z hz).hasFDerivAt).fderiv.symm.trans hd'.fderiv)
  have hs := congrArg (fun T : ℂ →L[ℝ] ℝ => T 1) eq
  have hn := congrArg (fun T : ℂ →L[ℝ] ℝ => T Complex.I) eq
  simp [c.first z hz,c.second z hz,-Complex.real_smul,map_smul] at hs hn
  dsimp only
  rw [inner_gradient_left,inner_gradient_left,mul_assoc,mul_assoc (√π)]
  constructor
  · rw [hs]; field_simp
  · rw [hn]; field_simp

lemma gram (R : ℝ) (x : ℂ) (w : Frame) :
    R^2 * jac w ^ 2 * ‖x‖^2 = (R*⟪x,w.1⟫)^2*‖w.2‖^2 + (R*⟪x,w.2⟫)^2*‖w.1‖^2 -
      2*(R*⟪x,w.1⟫)*(R*⟪x,w.2⟫)*⟪w.1,w.2⟫ := by
  simp only [Complex.inner,Complex.sq_norm,Complex.normSq_apply,jac]
  simp; ring

def cost (j : ℕ) (u : ℝ → ℝ) (z : ℂ) :=
  π * (‖gradient (c.wave (0,j) u) z‖^2 + ‖gradient (c.wave (1,j) u) z‖^2)

private lemma density_eq (j : ℕ) (hc : Continuous b) (hu : ∀ t, HasDerivAt u (-b t) t)
    {z : ℂ} (hz : z ∈ c.good) :
    l.d^4 * jac (F z.re z.im) * c.cost j u (c.φ z) =
      density (F z.re z.im) (((j:ℝ)+1)*u z.im) (b z.im) := by
  let W := F z.re z.im
  have ha (i : Mode) := gram (√π * l.d^2) (gradient (c.wave i u) (c.φ z)) W
  have he (i : Mode) := c.components i hc hu hz
  have hh := congrArg₂ (· + ·) (ha (0,j)) (ha (1,j))
  simp only [W,(he _).1,(he _).2,rate,trig,freq,ite_true,one_ne_zero,ite_false,
    mul_pow (√π),sq_sqrt pi_pos.le] at hh
  rw [density,eq_div_iff (c.orientation z hz).ne']
  unfold cost
  linear_combination hh + (((j:ℝ)+1)^2 * (u z.im)^2 * ‖(F z.re z.im).2‖^2 +
    (b z.im)^2 * ‖(F z.re z.im).1‖^2) * sin_sq_add_cos_sq (((j:ℝ)+1)*z.re)

lemma pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Mode) (hc : Continuous b)
    (hu : ∀ t, HasDerivAt u (-b t) t) (h₀ : u 0 = 1) :
    ∃ x : Field Ω, ∃ y : Data Ω, (x,y) ∈ pairs Ω ∧
    ⇑x =ᵐ[area Ω] gradient (c.wave i u) ∧
    ∀ᵐ s ∂volume.restrict period, y (l.γ s) = trig i s / √π := by
  let : IsFiniteMeasure (edge Ω) := l.finite
  obtain ⟨_,hl⟩ := c.wave_lip i hc hu
  obtain ⟨x,y,hp,hx,hy⟩ := lip_pair ho hb hl
  refine ⟨x,y,hp,hx,?_⟩
  have h := l.pull (P := fun z => y z = c.wave i u z) hy
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s hs hm
  rw [hs,c.base_value i h₀ hm]

lemma wave_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (a : Dial Ω)
    (hg : a.γ = l.γ) (hc : Continuous b) (hu : ∀ t, HasDerivAt u (-b t) t)
    (h₀ : u 0 = 1) (i : Mode) : ∃ x : Field Ω, (x,a.d • a.axis i) ∈ pairs Ω ∧
      ⇑x =ᵐ[area Ω] gradient (c.wave i u) := by
    obtain ⟨x,y,hp,hx,hy⟩ := c.pair ho hb i hc hu h₀
    suffices he : y = a.d • a.axis i from ⟨x,he ▸ hp,hx⟩
    have hz : (∫ s in period, (y-a.d • a.axis i) (a.γ s)*(y-a.d • a.axis i) (a.γ s)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [a.pull (P := fun z => (y-a.d • a.axis i) z = _)
        (Lp.coeFn_sub _ _),a.pull (P := fun z => (a.d • a.axis i) z = _) (Lp.coeFn_smul _ _),
        a.values i,hy] with s hs ht hv hw
      rw [← hg] at hw
      simp only [hs,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul,hv,hw,Pi.zero_apply]
      have := a.pos; field_simp; ring
    apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [a.integral,hz,mul_zero]

include c in
lemma extensions (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (a : Dial Ω)
    (hg : a.γ = l.γ) : Extensions a h F := by
  intro j u b h₀ h₁ hc hu
  have hwave := c.wave_pair ho hb a hg hc hu h₀
  obtain ⟨x,hx,he⟩ := hwave (0,j)
  obtain ⟨y,hy,hf⟩ := hwave (1,j)
  refine ⟨x,y,hx,hy,?_⟩
  have hg : (fun z => π * (‖x z‖^2 + ‖y z‖^2)) =ᵐ[area Ω] c.cost j u := by
    filter_upwards [he,hf] with z hz hw; simp only [cost,hz,hw]
  have hi := ((Lp.memLp x).norm.integrable_sq.add (Lp.memLp y).norm.integrable_sq).const_mul π
  have hz (z) (hh : c.r =ᶠ[𝓝 z] fun _ => h) : c.cost j u z = 0 := by
    have hw (i) : c.wave i u =ᶠ[𝓝 z] Function.const ℂ 0 := by
      filter_upwards [hh] with w he; simp [wave,model,he,h₁]
    simp only [cost,(hw _).gradient_eq,gradient_const,norm_zero]; ring
  refine Eq.trans ?_ (c.change ho (hi.congr hg) hz _ (fun z h => c.density_eq j hc hu h))
  change _ = ∫ z, c.cost j u z ∂area Ω
  rw [← integral_congr_ae hg,integral_const_mul,integral_add (Lp.memLp x).norm.integrable_sq
    (Lp.memLp y).norm.integrable_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq y,
    L2.inner_def,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end Tube
end Steklov.Plane
