module

public import Steklov.Crossing
public import Steklov.Seams
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the norm used in `pairs` with the ordinary H¹ norm on the
common smooth core. First bound the bulk value by testing Gauss with
`Re z * f²`. Applying this also after centering recovers the missing mean
in the Fourier trace inequality. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Real Collar Pole
open scoped RealInnerProductSpace ContDiff Topology

variable {Ω : Set ℂ} {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Frame}

/-- The bulk and boundary L² norms control each other after adding the
gradient norm. The representatives are provided, not assumed to exist. -/
def H1Bounds (Ω : Set ℂ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ f : ℂ → ℝ, (∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) →
  ∃ (u : Lp ℝ 2 (area Ω)) (x : Field Ω) (b : Data Ω),
    (u : ℂ → ℝ) =ᵐ[area Ω] f ∧ (x : ℂ → ℂ) =ᵐ[area Ω] gradient f ∧
    (b : ℂ → ℝ) =ᵐ[edge Ω] f ∧
    ‖u‖ ≤ C * (‖x‖ + ‖b‖) ∧ ‖b‖ ≤ C * (‖x‖ + ‖u‖)

private lemma pointwise {z : ℂ} {f : ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f z)
    {R : ℝ} (hR : |z.re| ≤ R) :
    f z ^ 2 / 2 - 2 * R^2 * ‖gradient f z‖^2 ≤
      fderiv ℝ (fun w : ℂ => w.re * f w ^ 2) z 1 := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have h : fderiv ℝ (fun w : ℂ => w.re * f w ^ 2) z 1 =
      z.re * (2 * f z * fderiv ℝ f z 1) + f z ^ 2 := by
    change fderiv ℝ (Complex.reCLM * (fun w => f w ^ 2) : ℂ → ℝ) z 1 = _
    rw [(Complex.reCLM.hasFDerivAt.mul (hd.pow 2)).fderiv]
    simp
  have ht : |z.re * fderiv ℝ f z 1| ≤ R * ‖gradient f z‖ := by
    rw [abs_mul,← inner_gradient_left]
    exact mul_le_mul hR ((abs_real_inner_le_norm _ _).trans_eq (by simp)) (abs_nonneg _)
      ((abs_nonneg _).trans hR)
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow] at hs
  rw [h]
  nlinarith only [hs,sq_nonneg (f z + 2 * (z.re * fderiv ℝ f z 1))]

private lemma Tube.bulk (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {R : ℝ} (hr : 1 ≤ R) (hR : ∀ z ∈ closure Ω, |z.re| ≤ R)
    {f : ℂ → ℝ} (hf : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z)
    {u : Lp ℝ 2 (area Ω)} {x : Field Ω} {b : Data Ω} (hu : (u : ℂ → ℝ) =ᵐ[area Ω] f)
    (hx : (x : ℂ → ℂ) =ᵐ[area Ω] gradient f) (hb' : (b : ℂ → ℝ) =ᵐ[edge Ω] f) :
    ‖u‖ ≤ 2 * R * (‖x‖ + ‖b‖) := by
  let g (z : ℂ) := z.re * f z ^ 2
  have hg (z) (hz : z ∈ closure Ω) : ContDiffAt ℝ 1 g z :=
    Complex.reCLM.contDiff.contDiffAt.mul (((hf z hz).of_le (by simp)).pow 2)
  have hi : IntegrableOn (fun z => fderiv ℝ g z 1) Ω := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact hb.isCompact_closure ?_)
      subset_closure
    exact fun z hz => (((hg z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hl : ‖u‖^2 / 2 - 2 * R^2 * ‖x‖^2 ≤ ∫ z in Ω, fderiv ℝ g z 1 := by
    have hi₁ := (Lp.memLp u).norm.integrable_sq.div_const (2:ℝ)
    have hi₂ := (Lp.memLp x).norm.integrable_sq.const_mul (2 * R^2)
    rw [← real_inner_self_eq_norm_sq u,← real_inner_self_eq_norm_sq x,L2.inner_def,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    rw [← integral_div,← integral_const_mul,← integral_sub hi₁ hi₂]
    refine integral_mono_ae (hi₁.sub hi₂) hi ?_
    filter_upwards [hu,hx,ae_restrict_mem (μ := volume) ho.measurableSet] with z hv hw hz
    rw [hv,hw,Real.norm_eq_abs,sq_abs]
    exact pointwise (hf z (subset_closure hz)) (hR z (subset_closure hz))
  have hu' : (∫ z in Ω, fderiv ℝ g z 1) ≤ R * ‖b‖^2 := by
    rw [c.gauss ho hb hg 1,← real_inner_self_eq_norm_sq b,l.integral,← mul_assoc,
      ← integral_const_mul]
    have hh := l.pull (P := fun z => b z = f z) hb'
    have hi' : IntegrableOn (fun s => b (l.γ s) * b (l.γ s)) period := by
      have hc : ContinuousOn f (frontier Ω) := fun z hz =>
        (hf z (frontier_subset_closure hz)).continuousAt.continuousWithinAt
      have ht := hc.comp l.lip.continuous.continuousOn l.on_edge
      exact ((ht.mul ht).integrableOn_compact isCompact_Icc).congr
        (hh.mono fun _ h => by simp only [Pi.mul_apply,Function.comp_apply,h])
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (hi'.const_mul _) ?_)
    filter_upwards [hh,l.speed,ae_restrict_mem measurableSet_Icc] with s he hd hs
    have hn : ‖⟪Complex.I*1,deriv l.γ s⟫‖ ≤ l.d^2 :=
      (norm_inner_le_norm _ _).trans_eq (by simp [hd.2])
    simp only [g,he,norm_mul,Real.norm_eq_abs,← sq,← mul_assoc]
    rw [abs_of_nonneg (sq_nonneg (f (l.γ s))),mul_comm R]
    rw [Real.norm_eq_abs] at hn
    exact mul_le_mul_of_nonneg_right (mul_le_mul hn (hR _ (frontier_subset_closure (l.on_edge hs)))
      (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hp : 0 < R := zero_lt_one.trans_le hr
  apply le_of_sq_le_sq _ (by positivity)
  have ht : 2 * R * ‖b‖^2 ≤ 4 * R^2 * ‖b‖^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith only [hl.trans hu',ht,show 0 ≤ R^2 * ‖x‖ * ‖b‖ by positivity]

private lemma sub_mean {μ : Measure ℂ} {u e : Lp ℝ 2 μ} {f : ℂ → ℝ}
    (hu : (u : ℂ → ℝ) =ᵐ[μ] f) (he : ∀ᵐ z ∂μ, e z = 1) (m : ℝ) :
    ((u - m • e : Lp ℝ 2 μ) : ℂ → ℝ) =ᵐ[μ] fun z => f z - m := by
  filter_upwards [hu,he,Lp.coeFn_sub u (m • e),Lp.coeFn_smul m e] with z hv hw hs ht
  simp only [hs,Pi.sub_apply,ht,Pi.smul_apply,hv,hw,smul_eq_mul,mul_one]

private lemma Tube.bounds (c : Tube l h F) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : Ω.Nonempty) {a : Dial Ω} {q : ℕ} (hp : PairEstimate a.v q) : H1Bounds Ω := by
  let : IsFiniteMeasure (edge Ω) := a.finite
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨K,hK,hT⟩ := a.trace_bound (c.stokes ho hb) hp
  obtain ⟨e,he,_,_,hC⟩ := a.constants
  have h₀ := memLp_const (μ := area Ω) (p := 2) (1:ℝ)
  let e₀ := h₀.toLp (fun _ => 1)
  have he₀ : 0 < ‖e₀‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hh : ∀ᵐ _ ∂area Ω, (1:ℝ) = 0 := h₀.coeFn_toLp.symm.trans
      (show (e₀ : ℂ → ℝ) =ᵐ[area Ω] 0 by rw [hz]; exact Lp.coeFn_zero _ _ _)
    exact (ho.measure_pos volume hn).ne' (by simpa [ae_iff,area] using hh)
  obtain ⟨r,hr⟩ := hb.isCompact_closure.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
  let R := max 1 r
  have hR (z) (hz : z ∈ closure Ω) : |z.re| ≤ R := by
    simpa only [Real.norm_eq_abs] using (hr z hz).trans (le_max_right 1 r)
  let A := 2*R
  let B := a.d*K
  let E := ‖e‖ / ‖e₀‖
  let C := max A (max (B+E*A*(1+B)) E)
  have ha : 0 < A := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C,lt_of_lt_of_le ha (le_max_left _ _),fun f hf => ?_⟩
  have harea : ∀ᵐ z ∂area Ω, z ∈ closure Ω :=
    ae_restrict_of_forall_mem ho.measurableSet fun _ hz => subset_closure hz
  have hedge : ∀ᵐ z ∂edge Ω, z ∈ closure Ω :=
    ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun _ hz => frontier_subset_closure hz
  have hc : ContinuousOn f (closure Ω) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hg : ContinuousOn (gradient f) (closure Ω) := fun z hz =>
    (((InnerProductSpace.toDual ℝ ℂ).symm.continuous.continuousAt).comp
      ((hf z hz).continuousAt_fderiv (by simp))).continuousWithinAt
  have hu := memLp_compact hb.isCompact_closure hc harea
  have hx := memLp_compact hb.isCompact_closure hg harea
  have ht := memLp_compact hb.isCompact_closure hc hedge
  let u := hu.toLp _
  let x := hx.toLp _
  let b := ht.toLp _
  refine ⟨u,x,b,hu.coeFn_toLp,hx.coeFn_toLp,ht.coeFn_toLp,?_,?_⟩
  · exact (c.bulk ho hb (le_max_left _ _) hR hf hu.coeFn_toLp hx.coeFn_toLp ht.coeFn_toLp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hxb : (x,b) ∈ pairs Ω := in_pairs ⟨f,hf,hx.coeFn_toLp,ht.coeFn_toLp⟩
  obtain ⟨v,hv,hd⟩ := a.G.center hxb
  obtain ⟨m,hm⟩ := hC _ hd
  have h₁ : ‖b - m • e‖ ≤ B * ‖x‖ := by
    rw [← hm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg a.G.pos.le]
    exact (mul_le_mul_of_nonneg_left (hT x v hv) a.pos.le).trans_eq (mul_assoc _ _ _).symm
  have h₂ : ‖u - m • e₀‖ ≤ A * (1+B) * ‖x‖ := by
    have hf' (z) (hz : z ∈ closure Ω) : ContDiffAt ℝ ∞ (fun w => f w - m) z :=
      (hf z hz).sub contDiffAt_const
    have hx' : (x : ℂ → ℂ) =ᵐ[area Ω] gradient (fun w => f w - m) := by
      refine hx.coeFn_toLp.trans (Eventually.of_forall fun z => ?_)
      rw [gradient,gradient,fderiv_sub_const]
    refine (c.bulk ho hb (le_max_left _ _) hR hf' (sub_mean hu.coeFn_toLp h₀.coeFn_toLp m)
      hx' (sub_mean ht.coeFn_toLp he m)).trans ?_
    rw [mul_assoc A,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) ha.le
  have h₃ : ‖m • e‖ ≤ E * (‖u‖ + A * (1+B) * ‖x‖) := by
    have h₄ : ‖m • e₀‖ ≤ ‖u‖ + A * (1+B) * ‖x‖ := by
      have := norm_sub_norm_le (m • e₀) u
      rw [norm_sub_rev] at this
      linarith only [this,h₂]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ E by unfold E; positivity))
    rw [norm_smul,norm_smul]; unfold E; field_simp
  have h₄ : ‖b‖ ≤ B * ‖x‖ + E * (‖u‖ + A * (1+B) * ‖x‖) := by
    linarith only [norm_sub_norm_le b (m • e),h₁,h₃]
  refine h₄.trans ?_
  rw [show B * ‖x‖ + E * (‖u‖ + A * (1+B) * ‖x‖) = (B+E*A*(1+B))*‖x‖ + E*‖u‖ by ring,
    mul_add C]
  exact add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
    (norm_nonneg _)) (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (norm_nonneg _))

theorem Polygon.h1_bounds {q : ℕ} (p : Polygon q Ω) (hq : 3 ≤ q) : H1Bounds Ω := by
  have hc := polygon_charts _ hq Ω p
  obtain ⟨a,h⟩ := hc.clock p.domain.1 p.domain.2
  obtain ⟨_,_,_,_,_,_,_,⟨c⟩⟩ := hc
  exact c.bounds p.domain.1 p.domain.2 p.1 (a := a.toDial) h.estimate

theorem Smooth.h1_bounds (p : Smooth Ω) : H1Bounds Ω := by
  have hc := smooth_charts Ω p
  obtain ⟨a,h⟩ := hc.clock p.1 p.2.1
  obtain ⟨_,_,_,_,_,he⟩ := hc
  obtain ⟨_,⟨c⟩⟩ := he.exists
  exact c.bounds p.1 p.2.1 p.2.2.1.isPathConnected.nonempty (a := a.toDial) h.estimate

end Steklov.Plane
