module

public import Steklov.Collar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two collar geometries. The smooth frame has the form of the differential
of a truncated Taylor extension. In the polygon frame all nonconformality
is confined to finitely many triangular strips. -/

@[expose] public section

noncomputable section

namespace Steklov.Collar

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] {v : Mode → H}

def core (γ : ℝ → ℂ) (s t : ℝ) :=
  ∑ i ∈ Finset.range 5, (Complex.I * t)^i / i.factorial * iteratedDeriv (i+1) γ s

def last (γ : ℝ → ℂ) (s : ℝ) := Complex.I^5 / 120 * iteratedDeriv 6 γ s

def jet (γ : ℝ → ℂ) (s t : ℝ) : Frame :=
  (core γ s t + (t : ℂ)^5 * last γ s, Complex.I * core γ s t)

lemma jet_continuous {γ : ℝ → ℂ} (hg : ContDiff ℝ ∞ γ) :
    Continuous (fun x : ℝ × ℝ => jet γ x.1 x.2) := by
  have hd (i : ℕ) := (hg.continuous_iteratedDeriv i (by simp)).comp (continuous_fst (Y := ℝ))
  have hc : Continuous (fun x : ℝ × ℝ => core γ x.1 x.2) := by
    exact continuous_finsetSum _ (fun i _ => Continuous.mul (by fun_prop) (hd (i+1)))
  exact (hc.add (Continuous.mul (by fun_prop) (continuous_const.mul (hd 6)))).prodMk
    (continuous_const.mul hc)

lemma jet_base {γ : ℝ → ℂ} {s : ℝ} (hs : ‖deriv γ s‖ = 1) :
    jac (jet γ s 0) = 1 := by
  have he : core γ s 0 = deriv γ s := by
    rw [core, Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [iteratedDeriv_succ]
    · intro i _ hi; simp [hi]
  have hu := congrArg (· ^ 2) hs
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at hu
  simpa [jet, he, jac] using hu

private lemma thin {J : ℝ × ℝ → ℝ} (hc : Continuous J) (hu : ∀ s, J (s,0) = 1) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 h, ∀ s ∈ circle, 1/2 ≤ J (s,t) := by
  obtain ⟨u, v, _, hv, hu', hv', hsub⟩ := generalized_tube_lemma
    (isCompact_Icc (a := -π) (b := π)) (isCompact_singleton (x := (0 : ℝ)))
    (isOpen_lt (continuous_const (y := (1/2 : ℝ))) hc) (by
      rintro ⟨s,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      change 1/2 < J (s,t)
      rw [ht, hu]; norm_num)
  obtain ⟨a,b,hab,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds (hv' (mem_singleton _)))
  filter_upwards [Ioo_mem_nhdsGT hab.2] with h hh
  intro t ht s hs
  exact le_of_lt (hsub (show (s,t) ∈ u ×ˢ v from
    ⟨hu' (Ioo_subset_Icc_self hs), hb ⟨hab.1.trans ht.1, ht.2.trans hh.2⟩⟩))

/-- No smooth spectral or determinant theorem is needed, just the Dirichlet
comparison in sufficiently thin collars of a regular unit speed curve. -/
theorem smooth {γ : ℝ → ℂ} (hg : ContDiff ℝ ∞ γ) (hu : ∀ s, ‖deriv γ s‖ = 1)
    (trial : ∀ᶠ h in 𝓝[>] (0 : ℝ), Trial v h (jet γ)) : PairEstimate v 9 := by
  have hjc : Continuous jac := by unfold jac; fun_prop
  have hthin := thin (hjc.comp (jet_continuous hg)) (fun s => jet_base (hu s))
  obtain ⟨h, htr, hj, hh⟩ := (trial.and (hthin.and
    (eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi 0))))).exists
  change 0 < h at hh
  change ∀ t ∈ Ioo 0 h, ∀ s ∈ circle, 1/2 ≤ jac (jet γ s t) at hj
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-π) π ×ˢ Icc 0 h) (jet_continuous hg).fst.continuousOn
  have hl : Continuous (last γ) := continuous_const.mul (hg.continuous_iteratedDeriv 6 (by simp))
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-π) π) hl.continuousOn
  let C := 4 * (L^2 + (6/h^6*M)^2)
  have hc : 0 ≤ C := by unfold C; positivity
  refine pair (C := 2*π*C) hh (by positivity) htr (fun t ht s hs =>
    lt_of_lt_of_le (by norm_num) (hj t ht s hs)) ?_
  intro k hk t ht
  calc
    _ ≤ ∫ _s in circle, C*(scale k t * t^10) := by
      refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        div_nonneg (sq_nonneg _) (le_trans (by norm_num) (hj t ht s hs))) (integrable_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
      refine (cost_le hh hk ht (by norm_num) (hj t ht s hs)
        (hM (s,t) ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht⟩)).trans ?_
      have he : stretch (jet γ s t) = (t : ℂ)^5 * last γ s := by
        simp only [stretch, jet, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]; ring
      have h₀ := ht.1
      have hb : ‖stretch (jet γ s t)‖ ≤ t^5 * L := by
        rw [he, norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg h₀.le]
        exact mul_le_mul_of_nonneg_left (hL _ (Ioo_subset_Icc_self hs)) (by positivity)
      refine le_trans (b := scale k t * (2/(1/2)*((t^5*L)^2 + (6/h^6*M)^2*t^10))) ?_ ?_
      · have ha : 0 ≤ scale k t := by unfold scale; positivity
        gcongr
      · unfold C; exact le_of_eq (by ring)
    _ = _ := by
      rw [setIntegral_const, volume_circle, smul_eq_mul]
      ring

def strips (V : Finset ℝ) (a t : ℝ) := ⋃ v ∈ V, Icc (v-a*t) (v+a*t)

def Controlled (a : ℝ) (w : Frame) :=
  1/2 ≤ jac w ∧ ‖w.1‖ ≤ 1 ∧ ‖stretch w‖ ≤ 1+a

/-- The two-point extension is conformal away from the triangles over
the vertices. Within them only distortion bounds enter the estimate. -/
def Strips (V : Finset ℝ) (a h : ℝ) (F : ℝ → ℝ → Frame) :=
  0 < a ∧ h ∈ Ioc 0 1 ∧ ∀ t ∈ Ioo 0 h, ∀ s ∈ circle,
  Controlled a (F s t) ∧ (s ∉ strips V a t → stretch (F s t) = 0)

theorem polygon {V : Finset ℝ} {a h : ℝ} {F : ℝ → ℝ → Frame}
    (p : Strips V a h F) (htr : Trial v h F) : PairEstimate v 0 := by
  obtain ⟨ha,hh,hf⟩ := p
  have hj (t) (ht : t ∈ Ioo 0 h) (s) (hs : s ∈ circle) : 0 < jac (F s t) :=
    lt_of_lt_of_le (by norm_num) (hf t ht s hs).1.1
  let C := 2*π*(6/h^6)^2 + V.card*(2*a)*(1+a)^2
  have hc : 0 ≤ C := by unfold C; positivity
  refine pair (C := 4*C) hh.1 (by positivity) htr hj ?_
  intro k hk t ht
  have h₀ := ht.1
  have h₁ := ht.2.le.trans hh.2
  have hs : IsCompact (strips V a t) := V.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc
  have hm : volume.real (circle ∩ strips V a t) ≤ V.card * (2*a*t) := by
    refine (measureReal_mono inter_subset_right hs.measure_lt_top.ne).trans
      ((measureReal_biUnion_finset_le V _).trans ?_)
    have he (v : ℝ) : volume.real (Icc (v-a*t) (v+a*t)) = 2*a*t := by
      rw [volume_real_Icc, show v+a*t-(v-a*t) = 2*a*t by ring, max_eq_left (by positivity)]
    simp [he]
  let r := fun _ : ℝ => (1+a)^2
  let R := (strips V a t).indicator r
  let W := (6/h^6)^2*t
  have hr : IntegrableOn R circle := (integrable_const _).indicator hs.measurableSet
  have ht' : 0 ≤ scale k t := by unfold scale; positivity
  calc
    _ ≤ ∫ s in circle, (scale k t * 4) * (R s + W) := by
      refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioo fun s h =>
        div_nonneg (sq_nonneg _) (hj t ht s h).le) ((hr.add (integrable_const W)).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
      obtain ⟨⟨hj',hm',hl⟩,hz⟩ := hf t ht s hs
      dsimp only
      refine (cost_le hh.1 hk ht (by norm_num) hj' hm').trans ?_
      have hR : ‖stretch (F s t)‖^2 ≤ R s := by
        by_cases hs : s ∈ strips V a t
        · rw [show R s = (1+a)^2 from indicator_of_mem hs r]
          exact pow_le_pow_left₀ (norm_nonneg _) hl _
        · simp [R, hs, hz hs]
      rw [show (2:ℝ)/(1/2) = 4 by norm_num, mul_one, mul_assoc (scale k t)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add hR (mul_le_mul_of_nonneg_left (pow_le_of_le_one h₀.le h₁ (by decide))
          (sq_nonneg _))) (by norm_num)) ht'
    _ = scale k t * 4 * (volume.real (circle ∩ strips V a t) * (1+a)^2 + 2*π*W) := by
      rw [integral_const_mul, integral_add hr (integrable_const W), setIntegral_indicator hs.measurableSet,
        setIntegral_const, setIntegral_const, volume_circle]
      rfl
    _ ≤ scale k t * 4 * (V.card * (2*a*t) * (1+a)^2 + 2*π*W) := by gcongr
    _ = _ := by unfold W C; ring

end Steklov.Collar
