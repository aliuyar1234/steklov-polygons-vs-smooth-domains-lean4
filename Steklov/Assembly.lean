module

public import Steklov.Depth
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Ring

/-! From local charts and a differential almost everywhere off seams
to the global tube used by the area, trace and Stokes arguments. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Real Collar Pole
open scoped Topology NNReal

variable {Ω : Set ℂ} {l : Loop Ω} {φ : ℂ → ℂ} {h : ℝ} {F : ℝ → ℝ → Frame}

lemma slab_full (h : ℝ) : box h =ᵐ[volume] slab h :=
  Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
    (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)

lemma open_box (h : ℝ) : IsOpen (box h) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

lemma sub_slab : box h ⊆ slab h := fun _ hz =>
  ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩

lemma null_image {K : ℝ≥0} {S : Set ℂ} (hl : LipschitzWith K φ) (hz : volume S = 0) :
    volume (φ '' S) = 0 := by
  let E := Complex.measurableEquivRealProd
  have he (s : Set ℂ) : μH[2] (E '' s) = volume s := by
    rw [hausdorffMeasure_prod_real,← Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
      E.measurableEmbedding,E.injective.preimage_image]
  let T := Complex.equivRealProdCLM
  have hh := T.toContinuousLinearMap.lipschitzWith.comp
    (hl.comp T.symm.toContinuousLinearMap.lipschitzWith)
  have hu : LipschitzWith _ (E ∘ φ ∘ E.symm) := hh
  have hm := hu.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) (E '' S)
  have hi : E.symm '' (E '' S) = S := E.symm_image_image S
  rw [image_comp,image_comp,hi,he,he,hz,mul_zero] at hm
  exact nonpos_iff_eq_zero.mp hm

lemma inverse_at {z : ℂ} {n : WithTop ℕ∞} (hd : ContDiffAt ℝ n φ z) (hn : n ≠ 0)
    (hne : (fderiv ℝ φ z).det ≠ 0) : ∃ g, g (φ z) = z ∧ ContDiffAt ℝ n g (φ z) ∧
      (∀ᶠ w in 𝓝 z, g (φ w) = w) ∧ ∀ᶠ w in 𝓝 (φ z), φ (g w) = w := by
  let E := (fderiv ℝ φ z).toContinuousLinearEquivOfDetNeZero hne
  have hf : HasFDerivAt φ (E : ℂ →L[ℝ] ℂ) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hd.differentiableAt hn).hasFDerivAt
  have hh := hd.hasStrictFDerivAt hf hn
  exact ⟨_,hh.localInverse_apply_image,hd.to_localInverse hf hn,
    hh.eventually_left_inverse,hh.eventually_right_inverse⟩

def Fits (l : Loop Ω) (φ : ℂ → ℂ) (F : ℝ → ℝ → Frame) (z : ℂ) :=
  ContDiffAt ℝ 1 φ z ∧ fderiv ℝ φ z 1 = (l.d^2) • (F z.re z.im).1 ∧
    fderiv ℝ φ z Complex.I = (l.d^2) • (F z.re z.im).2 ∧ 0 < jac (F z.re z.im)

lemma Fits.det {z} (hf : Fits l φ F z) : (fderiv ℝ φ z).det ≠ 0 := by
  have he : (fderiv ℝ φ z).det = l.d^4 * jac (F z.re z.im) := by
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,
      Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.coe_coe]
    simp [hf.2.1,hf.2.2.1,jac,-Complex.ofReal_pow]; ring
  rw [he]; exact (mul_pos (pow_pos l.pos _) hf.2.2.2).ne'

lemma Belt.back (b : Belt l φ h) {z} (hz : z ∈ box h) (hf : Fits l φ F z) :
    DifferentiableAt ℝ b.r (φ z) ∧ DifferentiableAt ℝ b.e (φ z) := by
  obtain ⟨g,he,hg,_,ha⟩ := inverse_at hf.1 one_ne_zero hf.det
  have ht : Tendsto g (𝓝 (φ z)) (𝓝 z) := by simpa only [ContinuousAt,he] using hg.continuousAt
  have hh : (fun w => (b.e w,b.r w)) =ᶠ[𝓝 (φ z)] tag ∘ g := by
    filter_upwards [ha,ht.eventually ((open_box h).eventually_mem hz)] with x hx h'
    exact (congrArg (fun w => (b.e w,b.r w)) hx.symm).trans (b.addr _ (sub_slab h'))
  have hd := ((tag_diff.contDiffAt.comp _ hg).differentiableAt one_ne_zero).congr_of_eventuallyEq hh
  exact ⟨hd.snd,hd.fst⟩

lemma Belt.cover (b : Belt l φ h) (ho : IsOpen Ω) {G : Set ℂ} (he : G =ᵐ[volume] box h) :
    ∀ᵐ z ∂area Ω, z ∈ b.ψ '' G ∨ b.r =ᶠ[𝓝 z] fun _ => h := by
  have hn := null_image b.lip (ae_eq_set.mp (he.trans (slab_full h))).2
  have hc := ((compact_slab h).image b.lip.continuous).isClosed
  have hv : ∀ᵐ z ∂volume, z ∉ b.ψ '' (slab h \ G) := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using hn
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hv] with x hx hw
  by_cases h' : x ∈ b.ψ '' slab h
  · obtain ⟨z,hz,rfl⟩ := h'
    exact Or.inl ⟨z,by_contra fun h => hw ⟨z,⟨hz,h⟩,rfl⟩,rfl⟩
  · right
    filter_upwards [ho.mem_nhds hx,hc.isOpen_compl.mem_nhds h'] with y hy hy'
    exact b.deep y hy hy'

theorem Belt.tube (b : Belt l φ h) (a : Sheets l φ) (ho : IsOpen Ω)
    (hf : ∀ᵐ z ∂volume, z ∈ box h → ∀ᶠ w in 𝓝 z, Fits l φ F w) : Nonempty (Tube l h F) := by
  let G := box h ∩ interior {z | Fits l φ F z}
  have he : G =ᵐ[volume] box h := hf.mono fun z hz =>
    ⟨fun h => h.1,fun h => ⟨h,mem_interior_iff_mem_nhds.mpr (hz h)⟩⟩
  have eq (z) (hz : z ∈ G) := b.eq z (sub_slab hz.1)
  have reg (z) (hz : z ∈ G) : Fits l φ F z := interior_subset hz.2
  have coord (z) (hz : z ∈ slab h) : (b.e (b.ψ z),b.r (b.ψ z)) = tag z := by
    rw [(b.eq _ hz).eq_of_nhds,b.addr _ hz]
  refine ⟨⟨b.pos,b.ψ,b.K,b.lip,?_,fun s hs => ((b.eq _ (bottom b.pos.le hs)).eq_of_nhds).trans
      (a.base s hs),b.r,b.e,b.radius,b.phase,b.bound,b.depth,b.inside,?_,G,
    (open_box h).inter isOpen_interior,inter_subset_left,he,b.cover ho he,?_,?_,?_,?_,?_,
    fun z hz => (reg z hz).2.2.2⟩⟩
  · filter_upwards [a.smooth,ae_restrict_mem measurableSet_Ioo] with s hs ht
    exact hs.congr_of_eventuallyEq (b.eq _ (bottom b.pos.le (Ioo_subset_Icc_self ht)))
  · intro s hs t ht
    have hi := coord ⟨s,t⟩ ⟨hs,ht⟩
    exact ⟨congrArg Prod.snd hi,congrArg Prod.fst hi⟩
  · intro z hz w hw h'
    refine tag_inj hz.1.1 hw.1.1 ?_
    rw [← coord z (sub_slab hz.1),← coord w (sub_slab hw.1),h']
  · intro z hz; rw [(eq z hz).eq_of_nhds]; exact b.back hz.1 (reg z hz)
  · exact fun z hz => ((reg z hz).1.congr_of_eventuallyEq (eq z hz)).differentiableAt one_ne_zero
  · intro z hz; rw [(eq z hz).fderiv_eq]; exact (reg z hz).2.1
  · intro z hz; rw [(eq z hz).fderiv_eq]; exact (reg z hz).2.2.1

end Steklov.Plane
