module

public import Steklov.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reverse volume estimate. Project an energy-orthonormal basis of the
Fourier space onto the first `2*n` energy eigenvectors. The loss in squared
volume is bounded by the sum of the losses in squared lengths. -/

@[expose] public section

noncomputable section

namespace Steklov

open InnerProductSpace Module Matrix Finset Real Modes
open scoped RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {d n : ℕ}

def cross (w x : Fin d → H) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => ⟪w i, x j⟫

lemma bessel {ι : Type*} {w : ι → H} (hw : Orthonormal ℝ w) (s : Finset ι) (x : H) :
    ∑ i ∈ s, ⟪w i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hw.sum_inner_products_le x (s := s)

private lemma cross_le {w x : Fin d → H} (hw : Orthonormal ℝ w) (hx : Orthonormal ℝ x)
    (t : Fin d → ℝ) : star t ⬝ᵥ ((cross w x)ᴴ * cross w x) *ᵥ t ≤ star t ⬝ᵥ t := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have h := bessel hw univ (∑ j, t j • x j)
  rw [← real_inner_self_eq_norm_sq, hx.inner_sum] at h
  simpa only [dotProduct, star_trivial, starRingEnd_apply, Pi.star_apply, mulVec,
    cross, of_apply, inner_sum, real_inner_smul_right, sq, mul_comm] using h

private lemma prod_loss (f : Fin d → ℝ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1)
    (s : Finset (Fin d)) : 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h := mul_le_of_le_one_right (sub_nonneg.mpr (hi a))
      (prod_le_one₀ (s := s) (fun i _ => lo i) (fun i _ => hi i))
    linarith

lemma projection_loss {w x : Fin d → H} (hw : Orthonormal ℝ w) (hx : Orthonormal ℝ x) :
    1 - (cross w x).det ^ 2 ≤ ∑ j, (1 - ∑ i, ⟪w i, x j⟫ ^ 2) := by
  let A := cross w x
  let h := isHermitian_conjTranspose_mul_self A
  have hi (j) : h.eigenvalues j ≤ 1 := by
    have ht := cross_le hw hx (h.eigenvectorBasis j).ofLp
    have hu : star (h.eigenvectorBasis j).ofLp ⬝ᵥ (h.eigenvectorBasis j).ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        real_inner_self_eq_norm_sq, h.eigenvectorBasis.orthonormal.1, one_pow]
    rw [h.mulVec_eigenvectorBasis, dotProduct_smul, hu, smul_eq_mul, mul_one] at ht
    exact ht
  have hl := prod_loss _ (eigenvalues_conjTranspose_mul_self_nonneg A) hi univ
  rw [sum_sub_distrib] at hl
  have he := h.det_eq_prod_eigenvalues
  have ht := h.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq, det_mul, det_conjTranspose, star_trivial] at he ht
  rw [← he, ← ht] at hl
  rw [sum_sub_distrib]
  simpa only [A, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial,
    cross, of_apply, sq] using hl

private lemma cross_change {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : V →ₗᵢ[ℝ] H) (b : OrthonormalBasis (Fin d) ℝ V) (e : Fin d → V) (w : Fin d → H) :
    (cross w (I ∘ e)).det ^ 2 = (cross w (I ∘ b)).det ^ 2 * (gram ℝ e).det := by
  let A := b.toBasis.toMatrix e
  have ha (i j) : A i j = b.repr (e j) i := b.coe_toBasis_repr_apply (e j) i
  have he : cross w (I ∘ e) = cross w (I ∘ b) * A := by
    ext i j
    change ⟪w i, I (e j)⟫ = _
    conv_lhs => rw [← b.sum_repr (e j)]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, cross, of_apply,
      Function.comp_apply, Matrix.mul_apply, ha, mul_comm]
  have hg : gram ℝ e = Aᴴ * A := by
    rw [gram_eq_conjTranspose_mul b]
    congr 1
  rw [he, hg, det_mul, det_mul, det_conjTranspose, star_trivial, mul_pow, sq (det A)]

private lemma freq_prod (n : ℕ) : ∏ i, freq (idx n i) = (n.factorial : ℝ) ^ 2 := by
  rw [← (finProdFinEquiv (m := 2) (n := n)).prod_comp, Fintype.prod_prod_type,
    Fin.prod_univ_two, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range, sq]
  simp [idx, freq]

variable {D : Modes H B} {σ : ℕ → ℝ} (S : TraceSystem D σ)

def TraceSystem.first (n : ℕ) (j : Fin (2 * n)) := S.energy j.val

lemma TraceSystem.first_ortho (n : ℕ) : Orthonormal ℝ (S.first n) :=
  S.energy.orthonormal.comp _ Fin.val_injective

lemma TraceSystem.factor (j : ℕ) (x : H) :
    ⟪S.energy j, x⟫ = √(σ (j+1)) * ⟪S.boundary j, D.tr x⟫ := by
  rw [S.weak, TraceSystem.boundary, real_inner_smul_left, ← mul_assoc,
    Real.mul_self_sqrt (S.pos j).le]

private lemma primitive_det (n : ℕ) :
    (cross (S.first n) (primitive D.v ∘ idx n)).det ^ 2 ≤
      ratio σ n * ((n.factorial : ℝ) ^ 2)⁻¹ := by
  let u (i : Fin (2 * n)) := S.boundary i.val
  let v (i : Fin (2 * n)) := D.tr (D.v (idx n i))
  have hu : Orthonormal ℝ u := S.orthonormal.comp _ Fin.val_injective
  have hv : Orthonormal ℝ v := D.ortho.comp _ (inj n)
  have hB : (cross u v).det ^ 2 ≤ 1 := by
    refine (hadamard_cols _).trans (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_)
    intro j _
    exact (bessel hu univ (v j)).trans_eq (by rw [hv.1 j, one_pow])
  have he : cross (S.first n) (primitive D.v ∘ idx n) =
      diagonal (fun i : Fin (2 * n) => √(σ (i.val+1))) * cross u v *
        diagonal (fun i => (freq (idx n i))⁻¹) := by
    ext i j
    simp only [cross, of_apply, TraceSystem.first, Function.comp_apply, S.factor,
      primitive, map_smul, real_inner_smul_right, mul_diagonal, diagonal_mul, u, v]
    ring
  rw [he, det_mul, det_mul, det_diagonal, det_diagonal, prod_inv_distrib, freq_prod,
    mul_pow, mul_pow, ← Finset.prod_pow]
  simp_rw [Real.sq_sqrt (S.pos _).le]
  have hp : 0 ≤ ∏ i : Fin (2 * n), σ (i.val + 1) := prod_nonneg fun _ _ => (S.pos _).le
  calc
    _ ≤ (∏ i : Fin (2 * n), σ (i.val+1)) * 1 * (((n.factorial : ℝ) ^ 2)⁻¹) ^ 2 := by gcongr
    _ = _ := by rw [ratio, div_eq_mul_inv]; ring

abbrev Modes.level (D : Modes H B) (n : ℕ) :=
  Submodule.span ℝ (Set.range (primitive D.v ∘ idx n))

lemma TraceSystem.cross_le_ratio (n : ℕ) (b : OrthonormalBasis (Fin (2*n)) ℝ (D.level n)) :
    (cross (S.first n) ((D.level n).subtypeₗᵢ ∘ b)).det ^ 2 ≤ ratio σ n := by
  let I := (D.level n).subtypeₗᵢ
  let J := D.J.comp I
  let e := Basis.span (D.independent n)
  have he : I ∘ e = primitive D.v ∘ idx n := funext fun i => by
    change (Basis.span (D.independent n) i : H) = _
    rw [Basis.span_apply]
  have hw : pairing J.toLinearMap I.toLinearMap e = fourierForm n := by
    ext i j
    change ⟪D.J ((I ∘ e) i), (I ∘ e) j⟫ = _
    rw [he]
    exact (D.stokes _ _).trans (D.entries i j)
  have hm : |(pairing J.toLinearMap I.toLinearMap b).det| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    refine (hadamard_cols _).trans (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_)
    intro j _
    exact (bessel (b.orthonormal.comp_linearIsometry J) univ (I (b j))).trans_eq
      (by rw [I.norm_map, b.orthonormal.1, one_pow])
  have hg : ((n.factorial : ℝ) ^ 2)⁻¹ ≤ (gram ℝ e).det := by
    rw [← fourierForm_det, ← hw, pairing_det b]
    exact mul_le_of_le_one_right (posSemidef_gram ℝ e).det_nonneg ((le_abs_self _).trans hm)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n.factorial : ℝ) ^ 2)⁻¹)
  refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
  rw [← cross_change, he]
  exact primitive_det S n

end Steklov
