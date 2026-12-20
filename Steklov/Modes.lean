module

public import Steklov.Angle
import Mathlib.Tactic.FinCases

/-! Fourier cutoffs constructed in the energy space from the normalized sine and
cosine functions. Only the traces of these functions are orthonormal. -/

@[expose] public section

noncomputable section

namespace Steklov

open Module Matrix Finset
open scoped RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

abbrev Mode := Fin 2 × ℕ

def freq (i : Mode) : ℝ := (i.2 : ℝ) + 1

lemma freq_pos (i : Mode) : 0 < freq i := by unfold freq; positivity

def primitive (v : Mode → H) (i : Mode) := (freq i)⁻¹ • v i

def velocity (b : Mode → B) (i : Mode) :=
  if i.1 = 0 then -b (i.1.rev, i.2) else b (i.1.rev, i.2)

/-- `H` has the energy inner product, `B` the boundary L² inner product. The trace
of `v (a,j)` is cosine for `a=0`, sine for `a=1`, at frequency `j+1`, divided by √π.
`J` is negative harmonic conjugation modulo constants. -/
structure Modes (H B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] where
  tr : H →ₗ[ℝ] B
  J : H →ₗᵢ[ℝ] H
  v : Mode → H
  ortho : Orthonormal ℝ (tr ∘ v)
  stokes : ∀ i x, ⟪J (primitive v i), x⟫ = ⟪velocity (tr ∘ v) i, tr x⟫

/-- Coordinates on a finite set of modes and their derivatives. -/
structure Cut (tr : H →ₗ[ℝ] B) (J : H →ₗᵢ[ℝ] H) (P : H → H) (n : ℕ) where
  V : Submodule ℝ H
  primitive : Coeff (2 * n) ≃ₗ[ℝ] V
  deriv : Coeff (2 * n) →ₗᵢ[ℝ] B
  stokes : ∀ u x, ⟪J (primitive u), x⟫ = ⟪deriv u, tr x⟫
  low : ∀ x, P x ∈ V
  high : ∀ u x, ⟪deriv u, tr (x - P x)⟫ = 0
  fourier : ∀ i j, ⟪deriv (EuclideanSpace.basisFun _ ℝ i),
      tr (primitive (EuclideanSpace.basisFun _ ℝ j))⟫ = fourierForm n i j

namespace Modes

variable (S : Modes H B) {n : ℕ}

def idx (n : ℕ) : Fin (2 * n) → Mode :=
  fun i => let t := finProdFinEquiv.symm i; (t.1, t.2.val)

lemma inj (n : ℕ) : Function.Injective (idx n) := by
  intro i j h
  have ht := Prod.mk.inj h
  exact finProdFinEquiv.symm.injective (Prod.ext ht.1 (Fin.ext ht.2))

def band (n : ℕ) := univ.image (idx n)

@[simp] lemma mem_band (i : Mode) (n : ℕ) : i ∈ band n ↔ i.2 < n := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exact (finProdFinEquiv.symm j).2.isLt
  · exact mem_image.mpr ⟨finProdFinEquiv (i.1, (⟨i.2, h⟩ : Fin n)), mem_univ _, by simp [idx]⟩

@[simp] lemma card_band (n : ℕ) : (band n).card = 2 * n := by
  rw [band, card_image_of_injective _ (inj n), card_univ, Fintype.card_fin]

lemma sum_band (n : ℕ) (f : Mode → ℝ) :
    ∑ i ∈ band n, f i = ∑ k ∈ range n, (f (0, k) + f (1, k)) := by
  rw [band, sum_image (inj n).injOn, ← (finProdFinEquiv (m := 2) (n := n)).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp [idx]

def P (n : ℕ) (x : H) : H :=
  ∑ i, ⟪S.tr (S.v (idx n i)), S.tr x⟫ • S.v (idx n i)

lemma zero (x : H) : S.P 0 x = 0 := by simp [P]

private lemma orth (i j : Mode) : ⟪S.tr (S.v i), S.tr (S.v j)⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp S.ortho i j

lemma project (i : Mode) (n : ℕ) (x : H) :
    ⟪S.tr (S.v i), S.tr (S.P n x)⟫ = if i.2 < n then ⟪S.tr (S.v i), S.tr x⟫ else 0 := by
  simp only [P, map_sum, map_smul, inner_sum, real_inner_smul_right, S.orth]
  split
  next hi =>
    let k := finProdFinEquiv (i.1, (⟨i.2, hi⟩ : Fin n))
    have hk : idx n k = i := by simp [idx, k]
    rw [sum_eq_single k, hk]
    · simp
    · intro j _ hj
      simp [show i ≠ idx n j from fun h => hj (inj n (h.symm.trans hk.symm))]
    · simp
  next hi =>
    exact sum_eq_zero fun j _ => by
      have h : i ≠ idx n j := fun e => hi (e.symm ▸ (show (idx n j).2 < n from
        (finProdFinEquiv.symm j).2.isLt))
      simp [h]

lemma velocities : Orthonormal ℝ (velocity (S.tr ∘ S.v)) := by
  let swap : Mode → Mode := fun i => (i.1.rev, i.2)
  have hi : Function.Injective swap := by
    intro i j h
    exact Prod.ext (Fin.rev_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
  apply (S.ortho.comp swap hi).orthonormal_of_forall_eq_or_eq_neg
  intro i
  unfold velocity
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma entries (i j : Fin (2 * n)) :
    ⟪velocity (S.tr ∘ S.v) (idx n i), S.tr (primitive S.v (idx n j))⟫ = fourierForm n i j := by
  obtain ⟨⟨a, k⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := n)).surjective i
  obtain ⟨⟨b, l⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := n)).surjective j
  rw [fourierForm, reindex_apply, submatrix_apply, blockDiagonal_apply]
  simp only [idx, primitive, freq, velocity, map_smul, real_inner_smul_right, Equiv.symm_apply_apply]
  by_cases h : k = l
  · subst l
    have hn (i : Mode) : ‖S.tr (S.v i)‖ = 1 := S.ortho.1 i
    fin_cases a <;> fin_cases b <;> simp [inner_neg_left, S.orth, hn]
  · have hv : k.val ≠ l.val := fun e => h (Fin.ext e)
    split <;> simp [inner_neg_left, S.orth, hv]

lemma independent (n : ℕ) : LinearIndependent ℝ (primitive S.v ∘ idx n) := by
  let w (i : Mode) : ℝˣ := Units.mk0 (freq i)⁻¹ (inv_ne_zero (freq_pos i).ne')
  exact ((S.ortho.linearIndependent.of_comp S.tr).units_smul w).comp _ (inj n)

def cut (n : ℕ) : Cut S.tr S.J (S.P n) n := by
  let e := primitive S.v ∘ idx n
  let d := velocity (S.tr ∘ S.v) ∘ idx n
  have he : LinearIndependent ℝ e := S.independent n
  let V := Submodule.span ℝ (Set.range e)
  let b := EuclideanSpace.basisFun (Fin (2 * n)) ℝ
  let T : Coeff (2 * n) ≃ₗ[ℝ] V := b.toBasis.equiv (Basis.span he) (Equiv.refl _)
  let D := b.toBasis.constr ℝ d
  have ht (i) : (T (b i) : H) = e i := by
    change (b.toBasis.equiv (Basis.span he) (Equiv.refl _) (b.toBasis i) : H) = _
    rw [Basis.equiv_apply, Basis.span_apply]; rfl
  have hd (i) : D (b i) = d i := b.toBasis.constr_basis ℝ d i
  let I := D.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    rw [show D ∘ b.toBasis = d from funext hd]
    exact S.velocities.comp _ (inj n))
  have hi (i) : I (b i) = d i := hd i
  refine ⟨V, T, I, ?_, ?_, ?_, ?_⟩
  · intro u x
    rw [← b.sum_repr u]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      ht, hi, sum_inner, real_inner_smul_left, e, d, Function.comp_apply, S.stokes]
  · intro x
    apply V.sum_mem
    intro i _
    apply V.smul_mem
    have hp : ((idx n i).2 : ℝ) + 1 ≠ 0 := by positivity
    exact (V.smul_mem_iff (inv_ne_zero hp)).mp (Submodule.subset_span (Set.mem_range_self i))
  · intro u x
    rw [← b.sum_repr u, map_sum, sum_inner]
    refine sum_eq_zero fun i _ => ?_
    have h : (idx n i).2 < n := (finProdFinEquiv.symm i).2.isLt
    rw [map_smul, hi, real_inner_smul_left]
    unfold d Function.comp velocity
    split <;> simp [inner_neg_left, inner_sub_right, S.project, h]
  · intro i j
    change ⟪I (b i), S.tr (T (b j))⟫ = _
    rw [hi, ht]
    exact S.entries i j

end Modes
end Steklov
