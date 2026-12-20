module

public import Steklov.Trace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! Construct the ordered energy basis. Mathlib supplies the spectral theorem
in the form of a vanishing orthogonal complement. The order and repetitions
come from listing one index for each vector of each eigenspace. -/

@[expose] public section

noncomputable section

namespace Steklov

open Real Filter Set Module InnerProductSpace
open scoped Topology RealInnerProductSpace

private lemma list_decreasing {I : Type*} [Infinite I] (v : I → ℝ)
    (hf : ∀ i, {j | v i ≤ v j}.Finite) : ∃ e : ℕ ≃ I, Antitone (v ∘ e) := by
  classical
  have h (s : Finset I) : ∃ i ∉ s, ∀ j ∉ s, v j ≤ v i := by
    obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset s
    let r := (hf k).toFinset \ s
    have hr : k ∈ r := by simp [r,hk]
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image r v ⟨k,hr⟩
    refine ⟨i, (Finset.mem_sdiff.mp hi).2, fun j hj => ?_⟩
    rcases le_total (v j) (v k) with he|he
    · exact he.trans (hm k hr)
    · exact hm j (Finset.mem_sdiff.mpr ⟨by simpa using he, hj⟩)
  choose pick hp hm using h
  let s : ℕ → Finset I := Nat.rec ∅ (fun _ a => insert (pick a) a)
  let f : ℕ → I := fun n => pick (s n)
  have hs (n) : s (n+1) = insert (f n) (s n) := rfl
  have hmono : Monotone s := monotone_nat_of_le_succ fun n => hs n ▸ Finset.subset_insert _ _
  have hi (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro he
    apply hp (s j)
    change f j ∈ s j
    rw [← he]
    exact hmono hij (by rw [hs]; exact Finset.mem_insert_self _ _)
  have hinj : Function.Injective f := by
    intro i j hij
    exact le_antisymm (le_of_not_gt fun h => hi _ _ h hij.symm) (le_of_not_gt fun h => hi _ _ h hij)
  have surj : Function.Surjective f := by
    intro i
    by_contra hn
    have hne (n : ℕ) : i ∉ s n := by
      induction n with
      | zero => exact Finset.notMem_empty _
      | succ n ih => rw [hs, Finset.mem_insert]; exact not_or.mpr ⟨fun h => hn ⟨n,h.symm⟩, ih⟩
    have hf' : (range f).Finite := (hf i).subset (by rintro _ ⟨n,rfl⟩; exact hm _ i (hne n))
    exact Infinite.not_finite ((finite_range_iff hinj).mp hf')
  exact ⟨Equiv.ofBijective f ⟨hinj,surj⟩, fun i j hij =>
    hm (s i) (f j) (fun hj => hp _ (hmono hij hj))⟩

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

private lemma finite_above {I : Type*} {A : H →L[ℝ] H} (hc : IsCompactOperator A)
    {v : I → H} (hv : Orthonormal ℝ v) {μ : I → ℝ} (hp : ∀ i, 0 < μ i)
    (he : ∀ i, A (v i) = μ i • v i) (i : I) : {j | μ i ≤ μ j}.Finite := by
  by_contra hn
  let f := Set.Infinite.natEmbedding _ hn
  let u (n : ℕ) := (f n).val
  obtain ⟨K,hK,hsub⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨x,_,φ,hφ,h⟩ := hK.tendsto_subseq (x := fun n => A (v (u n)))
    (fun n => hsub ⟨v (u n), by simp [Metric.mem_closedBall, hv.1], rfl⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h (μ i/2) (half_pos (hp i)))
  let a := u (φ N)
  let b := u (φ (N+1))
  have ha : μ i ≤ μ a := (f (φ N)).property
  have hab : a ≠ b := fun e => Nat.ne_of_lt (Nat.lt_succ_self N)
    (hφ.injective (f.injective (Subtype.ext e)))
  have hd : dist (A (v a)) (A (v b)) < μ i := by
    have h₁ : dist (A (v a)) x < μ i/2 := hN N le_rfl
    have h₂ : dist (A (v b)) x < μ i/2 := hN (N+1) (Nat.le_succ _)
    linarith [dist_triangle_right (A (v a)) (A (v b)) x]
  rw [dist_eq_norm, he, he] at hd
  have hh := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv.inner_eq_zero hab,
    norm_smul, norm_smul, hv.1, hv.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at hh
  nlinarith [pow_le_pow_left₀ (hp i).le ha 2]

variable [CompleteSpace H] [CompleteSpace B]

/-- The sequence (including its multiplicities) and its weak eigenbasis
exist as soon as the trace is compact and injective. -/
theorem Modes.ordered (D : Modes H B) (hc : IsCompactOperator D.tr) (hinj : Function.Injective D.tr) :
    ∃ σ : ℕ → ℝ, σ 0 = 0 ∧ Nonempty (TraceSystem D σ) := by
  let T : H →L[ℝ] B := ⟨D.tr, hc.continuous⟩
  let A := (ContinuousLinearMap.adjoint T).comp T
  have ha : IsCompactOperator A := hc.clm_comp _
  have hform (x y) : ⟪A x, y⟫ = ⟪D.tr x, D.tr y⟫ :=
    ContinuousLinearMap.adjoint_inner_left T y (T x)
  have hsym : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x,y⟫ = ⟪x,A y⟫
    rw [hform, real_inner_comm (A y), hform, real_inner_comm]
  let E := Module.End.eigenspace A.toLinearMap
  have hzero : E 0 = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h : A x = 0 := (Module.End.mem_eigenspace_iff.mp hx).trans (zero_smul ℝ x)
    have hh := hform x x
    rw [h, inner_zero_left, real_inner_self_eq_norm_sq] at hh
    exact hinj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)).trans (map_zero _).symm)
  let : ∀ r, FiniteDimensional ℝ (E r) := fun r => by
    by_cases hr : r = 0
    · rw [hr, hzero]; infer_instance
    exact ContinuousLinearMap.finite_dimensional_eigenspace ha r hr
  let I := (r : ℝ) × Fin (finrank ℝ (E r))
  let b (r : ℝ) := stdOrthonormalBasis ℝ (E r)
  let v : I → H := fun i => b i.1 i.2
  have hv : Orthonormal ℝ v := hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun r => (b r).orthonormal)
  have hsp : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    refine le_trans (b := (⨆ r, E r)ᗮ) (Submodule.orthogonal_le (iSup_le fun r => ?_))
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ha hsym).le
    intro x hx
    let z : E r := ⟨x,hx⟩
    change (z : H) ∈ _
    rw [← (b r).sum_repr z, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r,j⟩,rfl⟩)
  let P := HilbertBasis.mkOfOrthogonalEqBot hv hsp
  have hP : ⇑P = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv hsp
  let : Infinite I := by
    refine ⟨fun h => ?_⟩
    let := Fintype.ofFinite I
    let : FiniteDimensional ℝ H := Module.Finite.of_basis P.toOrthonormalBasis.toBasis
    exact Infinite.not_finite (D.ortho.linearIndependent.of_comp D.tr).finite
  have he (i : I) : A (v i) = i.1 • v i := Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have hp (i : I) : 0 < i.1 := by
    have hh := hform (v i) (v i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hv.1, one_pow, mul_one,
      real_inner_self_eq_norm_sq] at hh
    rw [hh]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun h =>
      hv.ne_zero i (hinj (h.trans (map_zero _).symm))))
  obtain ⟨e,hm⟩ := list_decreasing (fun i : I => i.1) (finite_above ha hv hp he)
  let σ : ℕ → ℝ := fun n => Nat.casesOn n 0 (fun j => (e j).1⁻¹)
  refine ⟨σ,rfl,⟨⟨fun i j hij => inv_anti₀ (hp _) (hm hij), P.reindex e.symm, ?_⟩⟩⟩
  intro j x
  rw [HilbertBasis.reindex_apply, Equiv.symm_symm, hP, ← hform, he, real_inner_smul_left]
  exact (inv_mul_cancel_left₀ (hp _).ne' _).symm

end Steklov
