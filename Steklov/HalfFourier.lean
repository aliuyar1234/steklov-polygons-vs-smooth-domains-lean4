module

public import Steklov.Increments
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A Fourier criterion for the intrinsic W^{1/2,2} space. Parseval for
translated differences gives nonnegative summands. The integral of each
multiplier follows by taking its second difference in the frequency. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Half

open MeasureTheory Real Filter Set Pole Function
open scoped RealInnerProductSpace ENNReal

private def kernel (k : ℕ) (s : ℝ) := chord (k*s) / chord s

private lemma mass (k : ℕ) : Integrable (kernel k) μ ∧
    (∫ s in period, kernel k s) = 2*π*k := by
  have hn : ∀ᵐ s ∂μ, chord s ≠ 0 := ((ae_restrict_mem measurableSet_Icc).and (μ.ae_ne 0)).mono
    fun _ hs => (chord_pos hs.1 hs.2).ne'
  induction k using Nat.twoStepInduction with
  | zero => simp [show kernel 0 = fun _ => 0 by ext; simp [kernel,chord]]
  | one =>
    have he : kernel 1 =ᵐ[μ] fun _ => 1 := hn.mono fun s hs => by simp [kernel,hs]
    refine ⟨(integrable_const _).congr he.symm,?_⟩
    rw [integral_congr_ae he,setIntegral_const,smul_eq_mul,volume_real_Icc,sub_neg_eq_add,
      ← two_mul,max_eq_left (by positivity)]; simp
  | more k hk hj =>
    let g (s : ℝ) := cos (((k:ℝ)+1)*s)
    have hg : Integrable g μ := (show Continuous g by unfold g; fun_prop).integrableOn_Icc
    have hz : (∫ s in period, g s) = 0 := by
      simpa [g,show (k:ℤ)+1 ≠ 0 by omega] using int_cos ((k:ℤ)+1)
    have he : kernel (k+2) =ᵐ[μ] fun s => 2*kernel (k+1) s - kernel k s + 2*g s := by
      filter_upwards [hn] with s hs
      unfold kernel g
      rw [← mul_div_assoc,← sub_div,div_eq_iff hs,add_mul,div_mul_cancel₀ _ hs]
      push_cast
      unfold chord
      rw [show ((k:ℝ)+2)*s = ((k:ℝ)+1)*s + s by ring,cos_add,
        show (k:ℝ)*s = ((k:ℝ)+1)*s - s by ring,cos_sub]
      ring
    have hi : Integrable (fun s => 2 * kernel (k+1) s - kernel k s) μ :=
      (hj.1.const_mul 2).sub hk.1
    refine ⟨(hi.add (hg.const_mul 2)).congr he.symm,?_⟩
    rw [integral_congr_ae he,integral_add hi (hg.const_mul 2),
      integral_sub (hj.1.const_mul 2) hk.1,integral_const_mul,integral_const_mul,hz,hk.2,hj.2]
    push_cast; ring

private lemma integrate_series {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (hp : ∀ n s, 0 ≤ G n s) (hi : ∀ n, Integrable (G n) μ)
    (h : ∀ s, HasSum (fun n => G n s) (g s)) :
    Integrable g μ ↔ Summable fun n => ∫ s in period, G n s := by
  have hm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae
    (f := fun n s => ∑ i ∈ Finset.range n, G i s) atTop
    (fun n => (integrable_finsetSum _ (fun i _ => hi i)).1)
    (.of_forall fun s => (h s).tendsto_sum_nat)
  have he : (fun s => ENNReal.ofReal (g s)) = fun s => ∑' n, ENNReal.ofReal (G n s) := by
    ext s
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hp n s) (h s).summable,(h s).tsum_eq]
  have hv (n) := ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))
  rw [← lintegral_ofReal_ne_top_iff_integrable hm (.of_forall fun s =>
    HasSum.nonneg (fun n => hp n s) (h s)),he,lintegral_tsum
      (f := fun n s => ENNReal.ofReal (G n s)) (fun n => (hi n).1.aemeasurable.ennreal_ofReal)]
  simp_rw [← hv,ENNReal.ofReal]
  rw [ENNReal.tsum_coe_ne_top_iff_summable,← NNReal.summable_coe]
  simp only [Real.coe_toNNReal _ (integral_nonneg (μ := μ) (hp _))]

variable {Ω : Set ℂ} {l : Loop Ω} {h : ℝ} {F : ℝ → ℝ → Collar.Frame}
  {a : Dial Ω} {f : ℝ → ℝ}

private def coeff (a : Dial Ω) (f : ℝ → ℝ) (i : Mode) :=
  a.d / √π * ∫ s in period, trig i s * f s

private lemma parseval (ha : a.γ = l.γ) (hm : Measurable f)
    (hl : MemLp f 2 μ) (hz : (∫ s in period, f s) = 0) :
    HasSum (fun i => (coeff a f i)^2) (a.d^2 * ∫ s in period, f s^2) := by
  obtain ⟨x,hx⟩ := l.lift hm hl
  rw [← ha] at hx
  obtain ⟨e,he,_,_,hc⟩ := a.constants
  have hh : ⟪e,x⟫ = 0 := by
    rw [a.integral,← mul_zero (a.d^2),← hz]
    exact congrArg _ (integral_congr_ae (((a.pull he).and hx).mono fun s hs => by simp [hs]))
  let b : a.G.bdry := ⟨x,(a.G.C.mem_orthogonal x).mpr (by
    intro z h; obtain ⟨r,rfl⟩ := hc z h; rw [real_inner_smul_left,hh,mul_zero])⟩
  have heq (i : Mode) : ⟪a.basis i,b⟫ = coeff a f i := by
    rw [a.basis_eq]
    change ⟪a.axis i,x⟫ = _
    rw [a.coordinate,coeff]
    exact congrArg _ (integral_congr_ae (hx.mono fun _ h => by simp only [h]))
  have hnorm : ‖b‖^2 = a.d^2 * ∫ s in period, f s^2 := by
    change ‖x‖^2 = _
    rw [← real_inner_self_eq_norm_sq,a.integral]
    exact congrArg _ (integral_congr_ae (hx.mono fun _ h => by simp only [h,sq]))
  simpa only [heq,Real.norm_eq_abs,sq_abs,hnorm] using a.basis.hasSum_norm_inner_sq b

private lemma rotate (a : Dial Ω) (hp : Periodic f (2*π)) (hm : Measurable f)
    (hl : MemLp f 2 μ) (u : ℝ) (j : ℕ) :
    let g s := f (s+u) - f s
    coeff a g (0,j)^2 + coeff a g (1,j)^2 =
      chord (((j:ℝ)+1)*u) * (coeff a f (0,j)^2 + coeff a f (1,j)^2) := by
  let k := (j:ℝ)+1
  have hi (i : Mode) : MemLp (trig i) 2 μ :=
    (memLp_two_iff_integrable_sq (trig_cont i).aestronglyMeasurable).mpr
      ((trig_cont i).pow 2).integrableOn_Icc
  have ht (i : Mode) : Periodic (fun s => trig i (s-u)*f s) (2*π) := by
    intro t
    dsimp only
    rw [hp,show t+2*π-u = t-u+2*π by ring]
    have hk : freq i = ↑(i.2+1 : ℕ) := by simp [freq]
    simp only [trig,hk,mul_add,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]
  have hs (i : Mode) : coeff a (fun s => f (s+u) - f s) i =
      a.d / √π * ((∫ s in period, trig i (s-u)*f s) - ∫ s in period, trig i s*f s) := by
    have h := shift_integral (ht i) u
    simp only [add_sub_cancel_right] at h
    have hs : Integrable (fun s => trig i s * f (s+u)) μ :=
      (hi i).integrable_mul (shift_lp hp hm hl u)
    have ht : Integrable (fun s => trig i s * f s) μ := (hi i).integrable_mul hl
    simp only [coeff,mul_sub,integral_sub hs ht,h]
  have hc : Integrable (fun s => cos (k*s)*f s) μ := (hi (0,j)).integrable_mul hl
  have hd : Integrable (fun s => sin (k*s)*f s) μ := (hi (1,j)).integrable_mul hl
  dsimp only
  rw [hs,hs]
  simp only [coeff,trig,ite_true,one_ne_zero,ite_false,freq,← show k = (j:ℝ)+1 from rfl,
    mul_sub,cos_sub,sin_sub,add_mul,sub_mul,mul_right_comm _ (cos (k*u)) (f _),
    mul_right_comm _ (sin (k*u)) (f _),integral_add (hc.mul_const _) (hd.mul_const _),
    integral_sub (hd.mul_const _) (hc.mul_const _),integral_mul_const,chord]
  linear_combination (a.d / √π)^2 * ((∫ s in period, cos (k*s)*f s)^2 +
    (∫ s in period, sin (k*s)*f s)^2) * sin_sq_add_cos_sq (k*u)

/-- The mean is free. All other coordinates cost their frequency times
the squared L² coefficient in the physical arclength basis. -/
theorem fourier (c : Tube l h F) (ha : a.γ = l.γ) (b : Data Ω) :
    (∃ f : Half Ω, value Ω f = b) ↔ Summable fun i => freq i * ⟪a.axis i,b⟫^2 := by
  let f := b ∘ l.γ
  have hp : Periodic f (2*π) := fun s => congrArg b (l.periodic s)
  have hm : Measurable f := (Lp.stronglyMeasurable b).measurable.comp l.lip.continuous.measurable
  have hl : MemLp f 2 μ := by simpa only [ha] using! a.lp b
  let A (j : ℕ) := ⟪a.axis (0,j),b⟫^2 + ⟪a.axis (1,j),b⟫^2
  let G (j : ℕ) (u : ℝ) := A j * kernel (j+1) u
  have hi (j) : Integrable (G j) μ := (mass (j+1)).1.const_mul _
  have hn (j s) : 0 ≤ G j s := mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_nonneg (chord_nonneg _) (chord_nonneg _))
  have he (i) : coeff a f i = ⟪a.axis i,b⟫ := by rw [a.coordinate,ha]; rfl
  have hs (u : ℝ) : HasSum (fun j => G j u) (a.d^2 * ∫ s in period, increment f u s) := by
    let g s := f (s+u)-f s
    have hL := shift_lp hp hm hl u
    have hz : (∫ s in period, g s) = 0 := by
      unfold g
      rw [integral_sub (hL.integrable (by norm_num)) (hl.integrable (by norm_num)),
        shift_integral hp,sub_self]
    have h := parseval ha (f := g) (by unfold g; fun_prop) (hL.sub hl) hz
    have h' := (Equiv.prodComm ℕ (Fin 2)).hasSum_iff.mpr h
    simp only [increment,integral_div,← mul_div_assoc]
    apply (h'.div_const (chord u)).prod_fiberwise
    intro j
    convert hasSum_fintype _ using 1
    rw [Fin.sum_univ_two]
    have hr := rotate a hp hm hl u j
    simp only [he] at hr
    simp only [comp_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,← add_div,G,kernel,Nat.cast_add,Nat.cast_one]
    rw [show coeff a g (0,j)^2 + coeff a g (1,j)^2 = _ from hr]
    unfold A; ring
  rw [increments c b hl]
  change Integrable (fun u => ∫ s in period, increment f u s) μ ↔ _
  rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_pos a.pos 2).ne'),
    integrate_series hn hi hs,← (Equiv.prodComm ℕ (Fin 2)).summable_iff]
  rw [summable_prod_of_nonneg (f := (fun i => freq i * ⟪a.axis i,b⟫^2) ∘ Equiv.prodComm ℕ (Fin 2))
      (fun i => mul_nonneg (freq_pos _).le (sq_nonneg _)),
    and_iff_right (fun _ => (hasSum_fintype _).summable)]
  simp only [G,integral_const_mul,(mass _).2,tsum_fintype,Fin.sum_univ_two,
    comp_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,freq,Nat.cast_add,Nat.cast_one,← mul_add]
  rw [← summable_mul_left_iff (a := 2*π) (by positivity) (f := fun j : ℕ => ((j:ℝ)+1)*A j)]
  simp only [mul_left_comm (A _),mul_comm (A _),mul_assoc]

end Steklov.Plane.Half
