module

public import Steklov.Volume
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A sharp product controls the angle between low and high Fourier modes in energy. -/

@[expose] public section

noncomputable section

namespace Steklov

open InnerProductSpace Module Matrix Finset Real
open scoped RealInnerProductSpace

variable {d n : ℕ} {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pair the cosine and sine primitives at each frequency, listing cosines first. -/
def fourierForm (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun i : Fin n =>
    !![0, -((i.val : ℝ) + 1)⁻¹; ((i.val : ℝ) + 1)⁻¹, 0])

theorem fourierForm_det (n : ℕ) : (fourierForm n).det = ((n.factorial : ℝ) ^ 2)⁻¹ := by
  rw [fourierForm, det_reindex_self, det_blockDiagonal]
  simp only [det_fin_two_of, zero_mul, neg_mul, zero_sub, neg_neg]
  simp_rw [← sq]
  rw [Finset.prod_pow, prod_inv_distrib, inv_pow, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range]
  simp

/-- Positive eigenvalues start at index 1. -/
def ratio (σ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ i : Fin (2 * n), σ (i.val + 1)) / (n.factorial : ℝ) ^ 2

private lemma column_bound (u v : Fin d → H) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (y : H) (hy : ‖y‖ = 1) (ho : ∀ i, ⟪u i, y⟫ = 0) (k : Fin d) :
    (Matrix.of fun i j => ⟪u i, v j⟫).det ^ 2 ≤ 1 - ⟪v k, y⟫ ^ 2 := by
  let c (j : Fin d) := ∑ i, ⟪u i, v j⟫ ^ 2
  have hc (j) : 0 ≤ c j := sum_nonneg fun _ _ => sq_nonneg _
  have hB (x : H) : ∑ i, ⟪u i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu.sum_inner_products_le (s := univ) x
  have h1 (j) : c j ≤ 1 := by simpa [hv.1 j, c] using hB (v j)
  have hk : c k ≤ 1 - ⟪v k, y⟫ ^ 2 := by
    have ht := hB (v k - ⟪v k, y⟫ • y)
    simp only [inner_sub_right, real_inner_smul_right, ho, mul_zero, sub_zero,
      norm_sub_sq_real, hv.1 k, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs] at ht
    dsimp [c]
    linarith
  refine (hadamard_cols _).trans ?_
  change ∏ j, c j ≤ _
  rw [← prod_erase_mul univ c (mem_univ k)]
  exact (mul_le_of_le_one_left (hc k)
    (prod_le_one₀ (fun j _ => hc j) (fun j _ => h1 j))).trans hk

/-- In any energy-orthonormal basis of the low space the compressed conjugation
has determinant of absolute value at least the spectral ratio. -/
lemma ratio_le_det [FiniteDimensional ℝ V] (J I : V →ₗᵢ[ℝ] H)
    (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (T : Coeff (2 * n) →ₗ[ℝ] V)
    (z : Fin (2 * n) → Coeff (2 * n)) (σ : ℕ → ℝ) (hσ : ∀ j, 0 < σ (j + 1))
    (rayleigh : ∀ (i : Fin (2 * n)) (u : Coeff (2 * n)), (∀ j < i, ⟪u, z j⟫ = 0) →
      ‖T u‖ ^ 2 ≤ (σ (i.val + 1))⁻¹ * ‖u‖ ^ 2)
    (hform : pairing J.toLinearMap I.toLinearMap (T ∘ EuclideanSpace.basisFun _ ℝ) =
      fourierForm n) :
    |ratio σ n| ≤ |(pairing J.toLinearMap I.toLinearMap b).det| := by
  let e := T ∘ EuclideanSpace.basisFun (Fin (2 * n)) ℝ
  let D := (pairing J.toLinearMap I.toLinearMap b).det
  let s := ∏ i : Fin (2 * n), σ (i.val + 1)
  have hs : 0 < s := prod_pos fun _ _ => hσ _
  have hvol : (gram ℝ e).det ≤ s⁻¹ := by
    unfold s
    rw [← prod_inv_distrib]
    exact compression_det_le (finrank_eq_card_basis b.toBasis) T z _ rayleigh
  have he : ((n.factorial : ℝ) ^ 2)⁻¹ = (gram ℝ e).det * D := by
    rw [← fourierForm_det, ← hform]
    exact pairing_det b e J.toLinearMap I.toLinearMap
  calc
    |ratio σ n| = s * ((gram ℝ e).det * |D|) := by
      rw [ratio, div_eq_mul_inv, he, abs_mul, abs_mul,
        abs_of_pos hs, abs_of_nonneg (posSemidef_gram ℝ e).det_nonneg]
    _ ≤ s * (s⁻¹ * |D|) := by gcongr
    _ = |D| := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- Geometric part of the estimate, for arbitrary pairs of isometric embeddings. -/
lemma angle_bound [FiniteDimensional ℝ V] (J I : V →ₗᵢ[ℝ] H)
    (hd : finrank ℝ V = Fintype.card (Fin d)) (hd' : 0 < d) (r : ℝ)
    (hdet : ∀ b : OrthonormalBasis (Fin d) ℝ V, |r| ≤ |(pairing J.toLinearMap I.toLinearMap b).det|)
    (x : V) (y : H) (ho : ∀ w, ⟪J w, y⟫ = 0) :
    r ≤ 1 ∧ |⟪I x, y⟫| ≤ √(1 - r ^ 2) * ‖x‖ * ‖y‖ := by
  let b := gramSchmidtOrthonormalBasis hd (fun _ => x)
  refine ⟨(le_abs_self r).trans ((hdet b).trans ?_), ?_⟩
  · apply (sq_le_one_iff_abs_le_one _).mp
    refine (hadamard_cols _).trans (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_)
    intro j _
    have ht := (b.orthonormal.comp_linearIsometry J).sum_inner_products_le (I (b j)) (s := univ)
    rw [I.norm_map, b.orthonormal.1 j, one_pow] at ht
    simp only [Real.norm_eq_abs, sq_abs] at ht
    exact ht
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let : NeZero d := ⟨hd'.ne'⟩
  have hb : b ⊥ = ‖x‖⁻¹ • x := by
    have h : gramSchmidtNormed ℝ (fun _ : Fin d => x) ⊥ = ‖x‖⁻¹ • x := by
      have hempty : Iio (⊥ : Fin d) = ∅ := eq_empty_of_forall_notMem fun _ hi =>
        not_lt_bot (mem_Iio.mp hi)
      rw [gramSchmidtNormed, gramSchmidt_def, hempty, sum_empty, sub_zero]; rfl
    exact (gramSchmidtOrthonormalBasis_apply hd (by rw [h]; simp [hx])).trans h
  have hny : ‖‖y‖⁻¹ • y‖ = 1 := by simp [norm_smul, hy]
  have ht := column_bound _ _ (b.orthonormal.comp_linearIsometry J)
    (b.orthonormal.comp_linearIsometry I) _ hny
    (fun i => by simp only [Function.comp_apply, real_inner_smul_right, ho, mul_zero]) ⊥
  have hsq : r ^ 2 ≤ 1 - ⟪I (b ⊥), ‖y‖⁻¹ • y⟫ ^ 2 := (sq_le_sq.mpr (hdet b)).trans ht
  have he : |⟪I (b ⊥), ‖y‖⁻¹ • y⟫| ≤ √(1 - r ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  rw [hb, map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy))] at he
  field_simp at he
  simpa only [mul_assoc, mul_comm, mul_left_comm] using he

end Steklov
