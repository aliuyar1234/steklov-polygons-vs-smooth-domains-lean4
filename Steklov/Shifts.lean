module

public import Steklov.Bisector
public import Steklov.Defining
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local inward translation leaves room to mollify even at a corner.
The radius may depend on the translation. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Metric
open scoped ContDiff Topology

variable {Ω : Set ℂ} {x : ℂ}

def Inward (Ω : Set ℂ) (x : ℂ) := ∃ v : ℂ, ∀ᶠ z : ℝ × ℂ in 𝓝 (0,x),
  0 < z.1 → z.2 - z.1 • v ∈ closure Ω → z.2 ∈ Ω

lemma Polygon.inward {q} (p : Polygon q Ω) (hx : x ∈ frontier Ω) : Inward Ω x := by
  obtain ⟨_,hu⟩ := p.side hx (one_ne_zero)
  obtain ⟨_,hv⟩ := p.side hx (by norm_num : (-1:ℝ) ≠ 0)
  obtain ⟨c,_,_⟩ := hu.fan hv p
  refine ⟨c.b⁻¹,?_⟩
  filter_upwards [(continuous_snd.tendsto ((0:ℝ),x)).eventually c.inside] with z hz
  intro ht h
  have hs := c.support _ h
  have he : c.b * (z.2 - z.1 • c.b⁻¹ - x) = c.b * (z.2-x) - z.1 := by
    rw [Complex.real_smul]
    have hn : c.b ≠ 0 := unit_ne c.norm
    field_simp; ring
  rw [he,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hs
  exact hz.mpr (hs.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ ht) c.hm))

lemma Smooth.inward (p : Smooth Ω) (hx : x ∈ frontier Ω) : Inward Ω x := by
  obtain ⟨f,_,hn,hh⟩ := p.defining hx
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ f x v < 0 := by
    by_contra! h
    apply hn; ext v
    exact le_antisymm (by simpa using h (-v)) (h v)
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by simp [h] at hv)
  let ε := -(fderiv ℝ f x v) / 2 / ‖v‖
  have he : 0 < ε := div_pos (half_pos (neg_pos.mpr hv)) hp
  have hd := hh.self_of_nhds.1.hasStrictFDerivAt_fderiv (by simp)
  have ht : Tendsto (fun z : ℝ × ℂ => z.2 - z.1 • v) (𝓝 (0,x)) (𝓝 x) := by
    simpa using (show Continuous fun z : ℝ × ℂ => z.2 - z.1 • v by fun_prop).tendsto (0,x)
  have hu := continuous_snd.tendsto ((0:ℝ),x)
  refine ⟨v,?_⟩
  filter_upwards [hu.eventually hh,ht.eventually hh,
    (hu.prodMk_nhds ht).eventually (hd.isLittleO.bound he)] with z h₁ h₂ h₃
  intro hz hy
  have hl : f (z.2-z.1 • v) ≤ 0 := by
    by_cases h : z.2-z.1 • v ∈ Ω
    · exact (h₂.2.1.mp h).le
    exact (h₂.2.2.mp (p.1.frontier_eq.symm ▸ (show _ ∈ closure Ω \ Ω from ⟨hy,h⟩))).le
  simp only [sub_sub_cancel,map_smul,smul_eq_mul,Real.norm_eq_abs,norm_smul,abs_of_pos hz] at h₃
  have h₄ : ε * (z.1 * ‖v‖) = -(fderiv ℝ f x v)/2 * z.1 := by unfold ε; field_simp
  apply h₁.2.1.mpr
  linarith [(abs_le.mp h₃).2,mul_neg_of_pos_of_neg hz hv]

/-- One translation works in both directions. If the endpoint is in the
patch, the mollifier tests inside Ω. If the starting point is in the patch,
the translated support of the mollification stays inside Ω. -/
def Room (Ω S : Set ℂ) := ∃ (d : ℕ → ℂ) (φ : ℕ → ContDiffBump (0:ℂ)),
  Tendsto d atTop (𝓝 0) ∧ Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧
  (∀ n, (φ n).rOut ≤ 2*(φ n).rIn) ∧
  ∀ n z, z ∈ closure Ω → ∀ y, y ∈ S ∨ z ∈ S → ‖z + d n - y‖ ≤ (φ n).rOut → y ∈ Ω

lemma Inward.bump (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : Inward Ω x) :
    ∃ b : ContDiffBump x, Room Ω (tsupport b) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.eventually_iff.mp hv
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let t (n : ℕ) := min (r/4/(1+‖v‖)) (1/((n:ℝ)+1))
  have ht (n) : 0 < t n := lt_min (by positivity) (by positivity)
  have hsmall n : t n + t n * ‖v‖ ≤ r/4 := by
    simpa only [mul_add,mul_one] using
      (le_div_iff₀ (by positivity : 0 < 1 + ‖v‖)).mp (show t n ≤ _ from min_le_left _ _)
  have hl : Tendsto t atTop (𝓝 0) := squeeze_zero (fun n => (ht n).le)
    (fun _ => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  let d (n) := t n • v
  let A (n) := (fun z => z+d n) '' closure Ω
  have ha (n) : A n ⊆ Ω ∪ (closedBall x r)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    refine or_iff_not_imp_right.mpr fun hn => ?_
    have hm := not_not.mp hn
    have hw : (t n,z+d n) ∈ closedBall ((0:ℝ),x) r := by
      rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs,abs_of_pos (ht n)]
      exact ⟨by linarith [hsmall n,mul_nonneg (ht n).le (norm_nonneg v)],hm⟩
    exact hh hw (ht n) (by simp only [d,add_sub_cancel_right,hz])
  have hc (n) : IsCompact (A n) := hb.isCompact_closure.image (continuous_id.add continuous_const)
  choose R hR hsub using fun n => (hc n).exists_cthickening_subset_open
    (ho.union isClosed_closedBall.isOpen_compl) (ha n)
  let δ n := min (t n) (R n)
  have hp n : 0 < δ n := lt_min (ht n) (hR n)
  let φ n : ContDiffBump (0:ℂ) := ⟨δ n/2,δ n,half_pos (hp n),half_lt_self (hp n)⟩
  refine ⟨b,d,φ,by simpa only [zero_smul] using hl.smul_const v,
    squeeze_zero (fun n => (hp n).le) (fun _ => min_le_left _ _) hl,
    fun n => by dsimp [φ]; linarith,?_⟩
  intro n z hz y hy he
  have hm : z+d n ∈ A n := ⟨z,hz,rfl⟩
  have hd : dist y (z+d n) ≤ δ n := by rw [dist_comm,dist_eq_norm]; exact he
  have hw := mem_cthickening_of_dist_le y _ (R n) _ hm (hd.trans (min_le_right _ _))
  refine (hsub n hw).resolve_right fun hn => hn ?_
  rw [mem_closedBall]
  simp only [b.tsupport_eq,mem_closedBall,show b.rOut = r/2 from rfl] at hy
  rcases hy with h|h
  · linarith
  have he' : dist (z+d n) z = t n * ‖v‖ := by
    rw [add_comm,dist_add_self_left,norm_smul,Real.norm_of_nonneg (ht n).le]
  linarith [dist_triangle4 y (z+d n) z x,hsmall n,hd.trans (min_le_left _ _)]

end Steklov.Plane
