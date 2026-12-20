module

public import Steklov.Green
public import Steklov.Normal
import Mathlib.Tactic.Ring

/-! The integral and Dirichlet-to-Neumann Steklov problems, followed by an
alternative corner test using the boundary Poisson kernel. Only the
alternative test takes analytic inputs. -/

@[expose] public section

noncomputable section

namespace Steklov

/-- Dryden et al., Conjecture 6.18. The multiplicities at some positive
eigenvalue differ, with Euclidean area and unweighted boundary length. -/
theorem Plane.dryden_6_18 : Plane.Conjecture :=
  Plane.from_geometry Plane.polygon_charts Plane.smooth_charts

namespace Plane

/-- The same distinction in H¹ completed with the bulk norm alone.
`Polygon.mem_H1_iff` and `Smooth.mem_H1_iff` identify this space with
the graph of the distributional gradient. The trace operators exist
uniquely; none is a hypothesis. -/
theorem dryden_6_18_h1 (q : ℕ) (hq : 3 ≤ q) (Q U : Set ℂ) (p : Polygon q Q) (s : Smooth U) :
    (∃! T : H1 Q →L[ℝ] Data Q, IsTrace T) ∧ (∃! S : H1 U →L[ℝ] Data U, IsTrace S) ∧
    ∃ t > (0:ℝ), ∀ (T : H1 Q →L[ℝ] Data Q) (S : H1 U →L[ℝ] Data U), IsTrace T → IsTrace S →
      FiniteDimensional ℝ (H1weak T t) ∧ FiniteDimensional ℝ (H1weak S t) ∧
        Module.finrank ℝ (H1weak T t) ≠ Module.finrank ℝ (H1weak S t) := by
  obtain ⟨t,ht,hQ,hU,hd⟩ := dryden_6_18 q hq Q U p s
  obtain ⟨T,hT,hT',e⟩ := (p.h1_bounds hq).trace
  obtain ⟨S,hS,hS',f⟩ := s.h1_bounds.trace
  refine ⟨⟨T,hT,hT'⟩,⟨S,hS,hS'⟩,t,ht,fun V W hv hw => ?_⟩
  rw [hT' V hv,hS' W hw]
  obtain ⟨a⟩ := e t
  obtain ⟨b⟩ := f t
  exact ⟨a.symm.finiteDimensional,b.symm.finiteDimensional,by rwa [a.finrank_eq,b.finrank_eq]⟩

/-- Dryden et al., Conjecture 6.18 in the Dirichlet-to-Neumann formulation
of §1. Both maps W^{1/2,2} → W^{-1/2,2} exist uniquely. At some positive
parameter the full boundary eigenspaces have different finite dimensions. -/
theorem dryden_6_18_dtn (q : ℕ) (hq : 3 ≤ q) (Q U : Set ℂ) (p : Polygon q Q) (s : Smooth U) :
    (∃! D : Half Q →L[ℝ] MinusHalf Q, IsDtN D) ∧ (∃! F : Half U →L[ℝ] MinusHalf U, IsDtN F) ∧
    ∃ t > (0:ℝ), ∀ (D : Half Q →L[ℝ] MinusHalf Q) (F : Half U →L[ℝ] MinusHalf U),
      IsDtN D → IsDtN F → FiniteDimensional ℝ (DtNSpace D t) ∧ FiniteDimensional ℝ (DtNSpace F t) ∧
        Module.finrank ℝ (DtNSpace D t) ≠ Module.finrank ℝ (DtNSpace F t) := by
  have hp := p.h1_bounds hq
  have hs := s.h1_bounds
  obtain ⟨⟨T,hT,_⟩,⟨S,hS,_⟩,t,ht,h⟩ := dryden_6_18_h1 q hq Q U p s
  refine ⟨p.dtn hq,s.dtn,t,ht,fun D F hd hf => ?_⟩
  obtain ⟨finQ,finU,hne⟩ := h T S hT hS
  obtain ⟨a⟩ := IsDtN.equivalence hp hd hT t
  obtain ⟨b⟩ := IsDtN.equivalence hs hf hS t
  exact ⟨a.finiteDimensional (V := H1weak T t),b.finiteDimensional (V := H1weak S t),
    by rwa [← a.finrank_eq,← b.finrank_eq]⟩

end Plane

open Filter Real
open scoped RealInnerProductSpace Topology

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

variable {σ : ℕ → ℝ} {D : Modes H B} {p : ℝ}

private def difference (c : Corner D p) (l N : ℕ) : ℝ :=
  let K := fun a b => interaction mass c.chart p a b l N
  K 3 1 + K 1 1 - (K 2 2 + K 2 0)

private theorem difference_limit (S : TraceSystem D σ) (c : Corner D p)
    (hp : 1 < p) (hs : Tendsto (ratio σ) atTop (𝓝 1)) (l : ℕ) :
    Tendsto (difference c l) atTop (𝓝 0) := by
  have h := S.wave_limit hs (f := fun N => c.F l N 2) (g := fun N => c.G l N 1)
    (u := fun N => midpoint (c.F l N 1) (c.F l N 3))
    (v := fun N => midpoint (c.G l N 2) (c.G l N 0))
    (fun N hn => (c.left l N hn).packet hn) (fun N hn => (c.right l N hn).packet hn)
  have he := h.const_mul (-2 * π)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [c.local_energy hp l] with N hn
  simp only [difference, midpoint, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right]
  rw [← hn 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ← hn 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ← hn 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ← hn 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- A sharp convex corner is incompatible with the smooth normalized product law.
No product law for the polygon is used as an input. -/
theorem corner_obstruction (S : TraceSystem D σ) (c : Corner D p) (hp : 1 < p) :
    ¬ Tendsto (ratio σ) atTop (𝓝 1) := by
  intro hs
  have h (l : ℕ) : ∃ N : ℕ, l ≤ N ∧ ‖difference c l N‖ < 1 / ((l : ℝ) + 1) := by
    have hl := (difference_limit S c hp hs l).norm
    rw [norm_zero] at hl
    exact ((eventually_ge_atTop l).and (hl.eventually (gt_mem_nhds (by positivity)))).exists
  choose N hn hd using h
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hz : Tendsto (fun l => difference c l (N l)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun l => (hd l).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hK (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) := blowup c.chart mass hp ha hb ht
  have hdif := ((hK 3 1 (by norm_num) (by norm_num)).add (hK 1 1 (by norm_num) (by norm_num))).sub
    ((hK 2 2 (by norm_num) (by norm_num)).add (hK 2 0 (by norm_num) (by norm_num)))
  exact (sub_pos.mpr (sector_mismatch hp)).ne' (tendsto_nhds_unique hdif hz)

/-- A fixed deficit occurs at arbitrarily large cutoffs for this domain. -/
theorem corner_deficit (S : TraceSystem D σ) (c : Corner D p) (hp : 1 < p) :
    ∃ ε > (0 : ℝ), ∃ᶠ n in atTop, ratio σ n ≤ 1 - ε :=
  S.deficit (corner_obstruction S c hp)

/-- The polygon and the smooth domain can have different perimeters `L` and `R`.
The conclusion concerns the original positive eigenvalues with multiplicity. -/
theorem different_spectra {L R α : ℝ} {τ : ℕ → ℝ} (hL : 0 < L) (hR : 0 < R)
    (hα : 0 < α) (hπ : α < π) (wσ : Weyl L σ) (wτ : Weyl R τ)
    (S : TraceSystem D (normalized L σ)) (c : Corner D (π / α))
    (smooth : SmoothData (normalized R τ)) : ∃ j, σ (j + 1) ≠ τ (j + 1) := by
  by_contra! he
  unfold Weyl at wσ wτ
  simp only [he] at wσ
  have hL' : R = L := mul_left_cancel₀ Real.pi_ne_zero
    ((div_eq_div_iff hL.ne' hR.ne').mp (tendsto_nhds_unique wσ wτ))
  subst R
  apply corner_obstruction S c ((one_lt_div hα).mpr hπ)
  have h : ratio (normalized L σ) = ratio (normalized L τ) := by
    ext; simp only [ratio, normalized, he]
  rw [h]
  exact smooth.product_limit

end Steklov
