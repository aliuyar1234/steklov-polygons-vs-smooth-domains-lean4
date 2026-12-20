module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.Ring

/-! Finite volumes for two real inner products. The ambient energy space can be infinite. -/

@[expose] public section

noncomputable section

namespace Steklov

open InnerProductSpace Module Matrix
open scoped RealInnerProductSpace

abbrev Coeff (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma coeff_rank (d : ℕ) : finrank ℝ (Coeff d) = Fintype.card (Fin d) :=
  finrank_euclideanSpace

variable {d : ℕ} {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairing (J I : V →ₗ[ℝ] H) (e : Fin d → V) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => ⟪J (e i), I (e j)⟫

private lemma gram_det (b : OrthonormalBasis (Fin d) ℝ V) (e : Fin d → V) :
    (gram ℝ e).det = (b.toBasis.det e) ^ 2 := by
  have h : b.toBasis.toMatrix e = Matrix.of fun i j => b.repr (e j) i := by
    ext i j
    exact b.coe_toBasis_repr_apply (e j) i
  rw [gram_eq_conjTranspose_mul b, det_mul, det_conjTranspose, star_trivial,
    Basis.det_apply, h, sq]

lemma pairing_det (b : OrthonormalBasis (Fin d) ℝ V) (e : Fin d → V) (J I : V →ₗ[ℝ] H) :
    (pairing J I e).det = (gram ℝ e).det * (pairing J I b).det := by
  let A := b.toBasis.toMatrix e
  have ha (i j : Fin d) : A i j = b.repr (e j) i := b.coe_toBasis_repr_apply (e j) i
  have h : pairing J I e = Aᵀ * pairing J I b * A := by
    ext i j
    calc
      _ = ⟪J (∑ k, b.repr (e i) k • b k), I (∑ l, b.repr (e j) l • b l)⟫ := by
          rw [b.sum_repr, b.sum_repr]; rfl
      _ = _ := by
          simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
            real_inner_smul_right, Matrix.mul_apply, transpose_apply, ha, pairing, of_apply,
            ← Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, det_mul, det_mul, det_transpose, gram_det b e, Basis.det_apply]
  dsimp [A]
  ring

lemma hadamard [FiniteDimensional ℝ V] (h : finrank ℝ V = Fintype.card (Fin d))
    (e : Fin d → V) : (gram ℝ e).det ≤ ∏ i, ‖e i‖ ^ 2 := by
  let b := gramSchmidtOrthonormalBasis h e
  rw [gram_det b, gramSchmidtOrthonormalBasis_det, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) ?_
  intro i _
  have he := abs_real_inner_le_norm (b i) (e i)
  rw [b.orthonormal.1 i, one_mul] at he
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

lemma hadamard_cols (A : Matrix (Fin d) (Fin d) ℝ) :
    A.det ^ 2 ≤ ∏ j, ∑ i, (A i j) ^ 2 := by
  let v (j : Fin d) : Coeff d := WithLp.toLp 2 (fun i => A i j)
  let a := EuclideanSpace.basisFun (Fin d) ℝ
  have h := hadamard (coeff_rank d) v
  have he : a.toBasis.toMatrix v = A := by
    ext i j
    rw [Basis.toMatrix_apply, a.coe_toBasis_repr_apply]
    rfl
  rw [gram_det a, Basis.det_apply, he] at h
  simpa only [EuclideanSpace.real_norm_sq_eq, v, WithLp.ofLp_toLp] using h

/-- A Rayleigh upper bound on successive orthogonal complements bounds the Gram volume.
The vectors `z i` need not be independent: they are restrictions of eigenfunction tests. -/
lemma compression_det_le [FiniteDimensional ℝ V]
    (h : finrank ℝ V = Fintype.card (Fin d)) (T : Coeff d →ₗ[ℝ] V)
    (z : Fin d → Coeff d) (μ : Fin d → ℝ)
    (rayleigh : ∀ (i : Fin d) (u : Coeff d), (∀ j < i, ⟪u, z j⟫ = 0) →
      ‖T u‖ ^ 2 ≤ μ i * ‖u‖ ^ 2) :
    (gram ℝ (T ∘ EuclideanSpace.basisFun (Fin d) ℝ)).det ≤ ∏ i, μ i := by
  let b := gramSchmidtOrthonormalBasis (coeff_rank d) z
  let a := EuclideanSpace.basisFun (Fin d) ℝ
  have hd : (gram ℝ (T ∘ a)).det = (gram ℝ (T ∘ b)).det := by
    have ht := pairing_det b a T T
    rw [gram_eq_one_iff_orthonormal.mpr a.orthonormal, det_one, one_mul] at ht
    exact ht
  rw [hd]
  refine (hadamard h (T ∘ b)).trans (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_)
  intro i _
  have hr := rayleigh i (b i) (fun _ hj =>
    gramSchmidtOrthonormalBasis_inv_triangular (coeff_rank d) z hj)
  simpa [b.orthonormal.1 i] using hr

end Steklov
