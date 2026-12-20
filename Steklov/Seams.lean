module

public import Steklov.Columns
import Mathlib.Tactic.Linarith

/-! Off finitely many oblique lines the collar is locally affine.
On the lines themselves the frame is immaterial to change of variables. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex Collar Pole MeasureTheory
open scoped Topology Real ComplexConjugate

variable {Ω : Set ℂ} {l : Loop Ω} {c : Bend} {a s : ℝ} {z : ℂ} {V : Finset ℝ}

def Clear (V : Finset ℝ) (a : ℝ) (z : ℂ) := ∀ v ∈ V, |z.re-v| ≠ a*z.im

lemma Clear.near (h : Clear V a z) : ∀ᶠ w in 𝓝 z, Clear V a w := by
  apply (eventually_all_finset V).mpr
  intro v hv
  exact (isOpen_ne_fun (show Continuous (fun w : ℂ => |w.re-v|) by fun_prop)
    (show Continuous (fun w : ℂ => a*w.im) by fun_prop)).eventually_mem (h v hv)

lemma clear_ae (V : Finset ℝ) (ha : 0 < a) : ∀ᵐ z ∂volume, Clear V a z := by
  apply (eventually_all_finset V).mpr
  intro v _
  apply volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae
    (p := fun z : ℝ × ℝ => |z.1-v| ≠ a*z.2)
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae (isOpen_ne_fun
    (show Continuous (fun z : ℝ × ℝ => |z.1-v|) by fun_prop)
    (show Continuous (fun z : ℝ × ℝ => a*z.2) by fun_prop)).measurableSet]
  refine .of_forall fun s => ae_iff.mpr (measure_mono_null ?_ (measure_singleton (|s-v|/a)))
  intro t ht
  exact ((div_eq_iff ha.ne').mpr ((not_not.mp ht).trans (mul_comm _ _))).symm

lemma Bend.Wide.piece (h : c.Wide a) (ht : 0 < z.im)
    (hs : c.r = 0 ∨ |z.re| ≠ a*z.im) :
    ∃ w, Controlled a w ∧ (c.r = 0 ∨ a*z.im < |z.re| → stretch w = 0) ∧
      splice a c.line =ᶠ[𝓝 z] columns w := by
  have hturn (u : ℂ) (hu : ‖u‖ = 1) (he : ∀ᶠ t in 𝓝 z, splice a c.line t = u*t) :
      Controlled a (turn_frame u) ∧ (c.r = 0 ∨ a*z.im < |z.re| → stretch (turn_frame u) = 0) ∧
      splice a c.line =ᶠ[𝓝 z] columns (turn_frame u) :=
    ⟨turn_control h.pos hu,fun _ => turn_stretch _,he.mono fun _ h => h.trans (turn_apply _ _).symm⟩
  by_cases hr : c.r = 0
  · exact ⟨_,hturn _ c.unit (.of_forall (h.flat hr))⟩
  have hc : Continuous (fun w : ℂ => a*w.im) := by fun_prop
  have hh := (continuous_im.tendsto z).eventually (lt_mem_nhds ht)
  rcases lt_or_gt_of_ne (hs.resolve_left hr) with hm|hm
  · refine ⟨_,h.control,fun he => (hm.asymm (he.resolve_left hr)).elim,?_⟩
    filter_upwards [(continuous_re.abs.continuousAt (x := z)).eventually_lt hc.continuousAt hm]
      with t h'
    exact (h.central h'.le).trans (c.core_apply _ _).symm
  rcases lt_abs.mp hm with hp|hp
  · refine ⟨_,hturn _ c.unit ?_⟩
    filter_upwards [hh,(hc.continuousAt (x := z)).eventually_lt continuous_re.continuousAt hp]
      with t ht h' using h.right ht.le h'.le
  · have hu : ‖-c.upper‖ = 1 := by
      have he : c.upper = conj c.lower := by apply Complex.ext <;> simp [upper,lower]
      rw [norm_neg,he,norm_conj,c.unit]
    refine ⟨_,hturn _ hu ?_⟩
    filter_upwards [hh,(hc.continuousAt (x := z)).eventually_lt continuous_re.neg.continuousAt hp]
      with t ht h'
    change a * t.im < -t.re at h'
    exact h.left ht.le (by linarith)

namespace Corners

variable (b : Corners l)

theorem sheets (h : ∀ s ∈ period, (b.c s).Wide a) : Sheets l (splice a l.γ) := by
  refine ⟨fun s _ => splice_base _ _ s,splice_period _ l.periodic,fun s hs => b.sheet _ _ (h s hs),?_⟩
  have hn : ∀ᵐ s ∂volume.restrict circle, s ∉ b.V :=
    ae_iff.mpr (by simpa using b.V.finite_toSet.measure_zero (volume.restrict circle))
  filter_upwards [hn,ae_restrict_mem measurableSet_Ioo] with s hn hs
  have hp := (show s ∈ period from Ioo_subset_Icc_self hs)
  have he : splice a l.γ =ᶠ[𝓝 (s:ℂ)] fun t => l.γ s + (l.d^2) •
      ((b.c s).b⁻¹ * ((b.c s).lower * (t-s))) := by
    filter_upwards [b.model a s] with t ht
    rw [ht,(h s hp).flat (b.flat s hp hn)]
  exact (show ContDiffAt ℝ 1 (fun t : ℂ => l.γ s + (l.d^2) •
    ((b.c s).b⁻¹ * ((b.c s).lower * (t-s)))) (s:ℂ) by fun_prop).congr_of_eventuallyEq he

def Valid (a : ℝ) (z : ℂ) := ContDiffAt ℝ 1 (splice a l.γ) z ∧
  Controlled a (actual l (splice a l.γ) z) ∧
  (z.re ∉ strips b.V a z.im → stretch (actual l (splice a l.γ) z) = 0)

lemma near (hs : s ∈ period) (h : (b.c s).Wide a) : ∀ᶠ z in 𝓝 (s:ℂ),
    0 < z.im → Clear b.V a z → b.Valid a z := by
  filter_upwards [(b.model a s).eventually_nhds] with z he
  intro ht hn
  have hz : (b.c s).r = 0 ∨ |(z-s).re| ≠ a*(z-s).im := by
    by_cases h' : s ∈ b.V
    · exact Or.inr (by simpa using hn s h')
    · exact Or.inl (b.flat s hs h')
  obtain ⟨w,hw,hc,hh⟩ := h.piece (by simpa using ht) hz
  have ht' := (show Continuous (fun t : ℂ => t-s) by fun_prop).tendsto z
  have hl : splice a l.γ =ᶠ[𝓝 z] fun t => l.γ s + (l.d^2) •
      columns (rotate (b.c s).b⁻¹ w) (t-s) := by
    filter_upwards [he,ht'.eventually hh] with t ht ha
    rw [ht,ha,columns_rotate]
  obtain ⟨hd,hm⟩ := actual_of_linear hl
  rw [Valid,hm,rotate_stretch]
  refine ⟨hd,rotate_control (by simp [(b.c s).norm]) hw,fun hn => ?_⟩
  suffices h' : (b.c s).r = 0 ∨ a*(z-s).im < |(z-s).re| by rw [hc h',mul_zero]
  by_cases h' : s ∈ b.V
  · right; simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
    by_contra! ha
    rw [abs_le] at ha
    exact hn (mem_iUnion₂.mpr ⟨s,h',by constructor <;> linarith⟩)
  · exact Or.inl (b.flat s hs h')

end Corners

theorem polygon_charts : PolygonCharts := by
  classical
  intro q hq Ω p
  obtain ⟨l,⟨b⟩⟩ := p.corners hq
  obtain ⟨a,h⟩ := b.width
  have ha := (h 0 ⟨(neg_neg_of_pos Real.pi_pos).le,Real.pi_pos.le⟩).pos
  have hc := b.sheets h
  have hv := thin_slab fun s hs => b.near hs (h s hs)
  obtain ⟨H,⟨belt⟩,hh,ht⟩ := ((hc.belts p.domain.1).and (hv.and (Ioo_mem_nhdsGT one_pos))).exists
  let F (s t : ℝ) := if Clear b.V a ⟨s,t⟩ then actual l (splice a l.γ) ⟨s,t⟩ else turn_frame 1
  have he (z : ℂ) (hz : z ∈ box H) (hn : Clear b.V a z) : b.Valid a z :=
    hh z (sub_slab hz) hz.2.1 hn
  refine ⟨l,b.wedge,b.V,a,H,F,⟨ha,⟨ht.1,ht.2.le⟩,?_⟩,belt.tube hc p.domain.1 ?_⟩
  · intro t ht s hs
    unfold F; split_ifs with hn
    · exact (he ⟨s,t⟩ ⟨hs,ht⟩ hn).2
    · exact ⟨turn_control ha (norm_one),fun _ => turn_stretch _⟩
  filter_upwards [clear_ae b.V ha] with z hn
  intro hz
  filter_upwards [hn.near,(open_box H).mem_nhds hz] with w hw hw'
  obtain ⟨hd,hm,_⟩ := he w hw' hw
  have hb := (pow_pos l.pos 2).ne'
  rw [Fits,show F w.re w.im = actual l (splice a l.γ) w from ite_eq_left hw]
  refine ⟨hd,?_,?_,lt_of_lt_of_le (by norm_num) hm.1⟩ <;>
    simp only [actual,smul_inv_smul₀ hb]

end Steklov.Plane
