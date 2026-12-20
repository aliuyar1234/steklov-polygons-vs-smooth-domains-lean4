module

public import Steklov.Addresses
import Mathlib.Tactic.Linarith

/-! Extend both cylinder coordinates to the plane. The depth is trapped
between two multiples of distance to the complement before truncation,
so it cannot become positive outside or vanish on a second interior sheet. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter MeasureTheory Real Collar Pole Metric
open scoped Topology NNReal

variable {Ω : Set ℂ} {l : Loop Ω} {φ : ℂ → ℂ}

structure Belt (l : Loop Ω) (φ : ℂ → ℂ) (h : ℝ) where
  pos : 0 < h
  ψ : ℂ → ℂ
  eq : ∀ z ∈ slab h, ψ =ᶠ[𝓝 z] φ
  r : ℂ → ℝ
  e : ℂ → ℂ
  K : ℝ≥0
  lip : LipschitzWith K ψ
  radius : LipschitzWith K r
  phase : LipschitzWith K e
  bound : ∀ x, ‖e x‖ ≤ K
  depth : ∀ x, r x ∈ Icc 0 h
  inside : ∀ x, x ∈ Ω ↔ 0 < r x
  addr : ∀ z ∈ slab h, (e (φ z),r (φ z)) = tag z
  deep : ∀ x ∈ Ω, x ∉ ψ '' slab h → r x = h

private lemma phase : ∃ (p : ℂ → ℂ) (C : ℝ≥0), LipschitzWith C p ∧ (∀ x, ‖p x‖ ≤ 2) ∧
    ∀ x, ‖x‖ = 1 → p x = x := by
  let f (x : ℝ) := max (-1) (min 1 x)
  have hf : LipschitzWith 1 f := by
    simpa only [f,id_eq,max_eq_right zero_le_one] using ((LipschitzWith.const (-1:ℝ)).max
      ((LipschitzWith.const 1).min (LipschitzWith.id (α := ℝ))))
  have hb (x) : |f x| ≤ 1 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have he (x) (h : |x| ≤ 1) : f x = x := by
    unfold f; rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  let m := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  refine ⟨fun z => ⟨f z.re,f z.im⟩,_,m.lipschitzWith.comp
    ((hf.comp Complex.reCLM.lipschitzWith).prodMk (hf.comp Complex.imCLM.lipschitzWith)),?_,?_⟩
  · intro x
    exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (hb _) (hb _)).trans (by norm_num))
  · intro x hx
    exact Complex.ext (he x.re ((Complex.abs_re_le_norm x).trans_eq hx))
      (he x.im ((Complex.abs_im_le_norm x).trans_eq hx))

private lemma scale (c : ℝ) (u : Set ℂ) :
    ∃ K, LipschitzWith K (fun x => c * infDist x u) :=
  ⟨_,(ContinuousLinearMap.lsmul ℝ ℝ c (E := ℝ)).lipschitzWith.comp (lipschitz_infDist_pt u)⟩

lemma bottom {H : ℝ} (hh : 0 ≤ H) {s : ℝ} (hs : s ∈ period) : (s:ℂ) ∈ slab H := ⟨hs,le_rfl,hh⟩

theorem Sheets.belts (a : Sheets l φ) (ho : IsOpen Ω) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Nonempty (Belt l φ h) := by
  obtain ⟨ψ,L,hL,he⟩ := lip_near (φ := φ) fun _ hs => (a.chart _ hs).some.lip
  obtain ⟨_,hb⟩ := a.bound_slab
  have ha := thin_slab (P := fun z => ψ =ᶠ[𝓝 z] φ ∧ (0 < z.im → φ z ∈ Ω)) fun s hs =>
    (he s hs).eventuallyEq_nhds.and (((a.chart _ hs).some.left).mono fun _ h ht => (h ht.le).2 ht)
  obtain ⟨H,hH,hf,hh⟩ := (hb.and (ha.and (eventually_mem_set.mpr
    (self_mem_nhdsWithin (s := Ioi 0))))).exists
  change 0 < H at hh
  obtain ⟨g,C,hg,hi⟩ := factor_tag hH
  have hd := LipschitzWith.prod_snd.comp hg
  obtain ⟨δ,hδ,hu⟩ := a.covers hh ho
  let D (x : ℂ) := infDist x Ωᶜ
  have hn : Ωᶜ.Nonempty := by
    have hx := l.on_edge (left_mem_Icc.mpr (neg_le_self pi_pos.le))
    rw [ho.frontier_eq] at hx; exact ⟨_,hx.2⟩
  have hp (x) : x ∈ Ω ↔ 0 < D x := by
    simp only [D,← infDist_pos_iff_notMem_closure hn,ho.isClosed_compl.closure_eq,notMem_compl_iff]
  let A := ((L:ℝ)+1)⁻¹
  let B := (C:ℝ)+1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hupp (z) (hz : z ∈ slab H) : A * D (φ z) ≤ z.im := by
    have h₀ := bottom hh.le hz.1
    have hx := l.on_edge hz.1
    rw [ho.frontier_eq,← a.base _ hz.1] at hx
    apply (inv_mul_le_iff₀ (by positivity : 0 < (L:ℝ)+1)).mpr
    refine (infDist_le_dist_of_mem hx.2).trans ?_
    rw [← (hf z hz).1.eq_of_nhds,← (hf _ h₀).1.eq_of_nhds]
    refine (hL.dist_le_mul _ _).trans ?_
    have hd' : dist z z.re = z.im := by
      rw [dist_eq_norm,show z - ↑z.re = ↑z.im * Complex.I by apply Complex.ext <;> simp,
        norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_of_nonneg hz.2.1]
    rw [hd']; exact mul_le_mul_of_nonneg_right (by simp) hz.2.1
  have hlo (z) (hz : z ∈ slab H) : z.im ≤ B * D (φ z) := by
    rcases hz.2.1.eq_or_lt with h|h
    · rw [← h]; exact mul_nonneg hB.le infDist_nonneg
    obtain ⟨y,hy,hy'⟩ := exists_mem_frontier_infDist_compl_eq_dist ((hf z hz).2 h)
      (nonempty_compl.mp hn)
    rw [← l.image] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    unfold D; rw [hy',← a.base s hs]
    have h' := hd.dist_le_mul (φ z) (φ s)
    simp only [Function.comp_apply,hi _ hz,hi _ (bottom hh.le hs),tag,Real.dist_eq,
      Complex.ofReal_im,sub_zero,abs_of_pos h,one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by simp [B]) dist_nonneg)
  obtain ⟨p,_,hl,h₂,heq⟩ := phase
  let e (x) := p (g x).1
  have hle := hl.comp (LipschitzWith.prod_fst.comp hg)
  obtain ⟨_,h₁⟩ := scale A Ωᶜ
  obtain ⟨_,h₃⟩ := scale B Ωᶜ
  filter_upwards [Ioo_mem_nhdsGT hh,Ioo_mem_nhdsGT (mul_pos hA hδ)] with h ht hδ'
  let r (x) := min h (min (B * D x) (max (g x).2 (A * D x)))
  have hlr := (LipschitzWith.const h).min (h₃.min (hd.max h₁))
  have hr (z) (hz : z ∈ slab H) : r (φ z) = min h z.im := by
    unfold r; rw [hi z hz,tag,max_eq_left (hupp z hz),min_eq_right (hlo z hz)]
  have hsub : slab h ⊆ slab H := fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans ht.2.le⟩
  obtain ⟨K,hK,hK',hK'',h₂'⟩ : ∃ K : ℝ≥0, LipschitzWith K ψ ∧ LipschitzWith K r ∧
      LipschitzWith K e ∧ 2 ≤ (K:ℝ) := by
    refine ⟨max (max L _) (max _ 2),hL.weaken ((le_max_left ..).trans (le_max_left ..)),
      hlr.weaken ((le_max_right ..).trans (le_max_left ..)),
      hle.weaken ((le_max_left ..).trans (le_max_right ..)),?_⟩
    simp
  refine ⟨⟨ht.1,ψ,fun z hz => (hf z (hsub hz)).1,r,e,K,hK,hK',hK'',
    fun _ => (h₂ _).trans h₂',?_,?_,?_,?_⟩⟩
  · exact fun x => ⟨le_min ht.1.le (le_min (mul_nonneg hB.le infDist_nonneg)
      (le_max_of_le_right (mul_nonneg hA.le infDist_nonneg))),min_le_left ..⟩
  · intro x
    simp only [hp,r,lt_min_iff,ht.1,true_and]
    exact ⟨fun hx => ⟨mul_pos hB hx,lt_max_of_lt_right (mul_pos hA hx)⟩,
      fun hx => pos_of_mul_pos_right hx.1 hB.le⟩
  · intro z hz
    unfold e; rw [hr _ (hsub hz),min_eq_right hz.2.2,hi _ (hsub hz),tag]
    exact Prod.ext (heq _ (Complex.norm_exp_ofReal_mul_I _)) rfl
  · intro x hx hne
    by_cases h' : D x < δ
    · obtain ⟨z,hz,rfl⟩ := hu x hx h'
      rw [hr z hz,min_eq_left]
      exact le_of_not_ge fun hle => hne ⟨z,⟨hz.1,hz.2.1,hle⟩,(hf z hz).1.eq_of_nhds⟩
    · have h₀ := hδ'.2.le.trans (mul_le_mul_of_nonneg_left (not_lt.mp h') hA.le)
      have h₄ : A ≤ B := (inv_le_one_of_one_le₀ (by simp : (1:ℝ) ≤ L+1)).trans (by simp [B])
      exact min_eq_left (le_min (h₀.trans (mul_le_mul_of_nonneg_right h₄ infDist_nonneg))
        (le_max_of_le_right h₀))

end Steklov.Plane
