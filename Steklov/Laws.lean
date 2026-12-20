module

public import Steklov.Crossing
public import Steklov.Seams
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two product laws stated for the original domains. The list starts at
zero. Its multiplicity formula includes the constant mode, and applies even
to real numbers outside the spectrum. -/

@[expose] public section

noncomputable section

namespace Steklov

open Set Module Real MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def normalized (L : ℝ) (σ : ℕ → ℝ) (j : ℕ) := L * σ j / (2 * π)

def Weyl (L : ℝ) (σ : ℕ → ℝ) :=
  Tendsto (fun j : ℕ => σ (j + 1) / ((j : ℝ) + 1)) atTop (𝓝 (π / L))

theorem TraceSystem.deficit {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {σ : ℕ → ℝ} {D : Modes H B} (S : TraceSystem D σ) (hn : ¬ Tendsto (ratio σ) atTop (𝓝 1)) :
    ∃ ε > (0 : ℝ), ∃ᶠ n in atTop, ratio σ n ≤ 1 - ε := by
  by_contra h
  apply hn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ha : ¬ ∃ᶠ n in atTop, ratio σ n ≤ 1 - ε := fun hf => h ⟨ε, hε, hf⟩
  filter_upwards [not_frequently.mp ha] with n he
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (S.low_high n 0 0).1)]
  exact sub_lt_comm.mp (not_le.mp he)

namespace Plane

variable {Ω : Set ℂ} {σ : ℕ → ℝ} {q : ℕ}

def perimeter (Ω : Set ℂ) := (edge Ω).real univ

def IsSpectrum (Ω : Set ℂ) (σ : ℕ → ℝ) : Prop :=
  σ 0 = 0 ∧ (∀ j, 0 < σ (j+1)) ∧ Monotone σ ∧ Tendsto σ atTop atTop ∧
  ∀ t : ℝ, FiniteDimensional ℝ (eigenspace Ω t) ∧
    finrank ℝ (eigenspace Ω t) = {j | σ j = t}.ncard

private lemma negative {t : ℝ} (ht : t < 0) : eigenspace Ω t = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have h := hz.2 z hz.1
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have h₀ : z.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (h.trans_le (mul_nonpos_of_nonpos_of_nonneg ht.le (sq_nonneg _))) (sq_nonneg _)))
  rw [h₀,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact Prod.ext h₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left ht.ne)))

private lemma simple_zero (a : Dial Ω) : FiniteDimensional ℝ (eigenspace Ω 0) ∧
    finrank ℝ (eigenspace Ω 0) = 1 := by
  obtain ⟨e,_,hn,he,hm⟩ := a.constants
  let v : Field Ω × Data Ω := (0,e)
  have hv : v ≠ 0 := fun h => hn (congrArg Prod.snd h)
  have h : eigenspace Ω 0 = Submodule.span ℝ {v} := by
    refine le_antisymm (fun z hz => ?_) (Submodule.span_le.mpr (singleton_subset_iff.mpr
      ⟨he,fun _ _ => by simp [v]⟩))
    have h₀ : z.1 = 0 := inner_self_eq_zero.mp ((hz.2 z hz.1).trans (zero_mul _))
    have h₁ : (0,z.2) ∈ pairs Ω := by rw [← h₀]; exact hz.1
    obtain ⟨m,hm⟩ := hm z.2 h₁
    exact Submodule.mem_span_singleton.mpr ⟨m,Prod.ext ((smul_zero m).trans h₀.symm) hm.symm⟩
  rw [h]
  exact ⟨FiniteDimensional.span_of_finite _ (finite_singleton _),finrank_span_singleton hv⟩

private lemma Clock.unscale (a : Clock Ω) (hb : a.boundary.modes.PairBound q)
    (h₀ : σ 0 = 0) (S : TraceSystem a.boundary.modes σ) :
    ∃ τ, IsSpectrum Ω τ ∧ Weyl (perimeter Ω) τ ∧ normalized (perimeter Ω) τ = σ := by
  let τ (j : ℕ) := σ j / a.d^2
  have hp := pow_pos a.pos 2
  have hz : τ 0 = 0 := by simp [τ,h₀]
  have ht (i) : 0 < τ (i+1) := div_pos (S.pos i) hp
  have hw := S.weyl_of_excess a.boundary.full hb.rough_sum
  have hd := TraceGraph.divergent hw a.G
  refine ⟨τ,⟨hz,ht,monotone_nat_of_le_succ ?_,(tendsto_add_atTop_iff_nat 1).mp hd,?_⟩,?_,?_⟩
  · rintro (_|i)
    · exact hz.trans_le (ht 0).le
    · exact div_le_div_of_nonneg_right (S.mono (Nat.le_succ i)) hp.le
  · intro t
    rcases lt_trichotomy t 0 with h|rfl|h
    · have hs : {j | τ j = t} = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
        have hh : τ j < 0 := (show τ j = t from hj).trans_lt h
        cases j with
        | zero => exact hz.not_lt hh
        | succ k => exact (ht k).not_gt hh
      rw [negative h,hs,ncard_empty,finrank_bot]
      exact ⟨inferInstance,rfl⟩
    · have hs : {j | τ j = 0} = {0} := by
        ext (_|j) <;> simp [hz,(ht _).ne']
      rw [hs,ncard_singleton]
      exact simple_zero a.toDial
    · have hs : {j | τ j = t} = Nat.succ '' {j | τ (j+1) = t} := by
        ext (_|j) <;> simp [hz,h.ne]
      rw [hs,ncard_image_of_injective _ Nat.succ_injective]
      exact TraceGraph.multiplicity S h hd
  · have he : π / perimeter Ω = 1/2 / a.d^2 := by
      rw [perimeter,a.perimeter]; field_simp
    rw [Weyl,he]
    exact (hw.div_const _).congr fun j => div_right_comm _ _ _
  · ext j
    dsimp [normalized,τ]
    rw [perimeter,a.perimeter]; field_simp [a.pos.ne']

theorem Polygon.spectral_law (p : Polygon q Ω) (hq : 3 ≤ q) :
    ∃ σ, IsSpectrum Ω σ ∧ Weyl (perimeter Ω) σ ∧
      ∃ ε > (0:ℝ), ∃ᶠ n in atTop, ratio (normalized (perimeter Ω) σ) n ≤ 1 - ε := by
  obtain ⟨a,h⟩ := (polygon_charts q hq Ω p).clock p.domain.1 p.domain.2
  have hb := a.estimate h.estimate
  obtain ⟨σ,h₀,⟨S⟩⟩ := a.boundary.ordered hb
  obtain ⟨τ,ht,hw,he⟩ := a.unscale hb h₀ S
  obtain ⟨w⟩ := h.1
  refine ⟨τ,ht,hw,?_⟩
  rw [he]
  exact S.deficit (w.obstruction (a := a) p.domain.1 p.domain.2 S)

theorem Smooth.spectral_law (p : Smooth Ω) :
    ∃ σ, IsSpectrum Ω σ ∧ Weyl (perimeter Ω) σ ∧
      Paired (normalized (perimeter Ω) σ) ∧
      HasDerivAt (relativeZeta (normalized (perimeter Ω) σ)) 0 0 ∧
      Tendsto (ratio (normalized (perimeter Ω) σ)) atTop (𝓝 1) := by
  obtain ⟨a,h⟩ := (smooth_charts Ω p).clock p.1 p.2.1
  have hb := a.estimate h.estimate
  obtain ⟨σ,h₀,⟨S⟩⟩ := a.boundary.ordered hb
  obtain ⟨τ,ht,hw,he⟩ := a.unscale hb h₀ S
  obtain ⟨hp,hd⟩ := smooth_determinant h S
  refine ⟨τ,ht,hw,?_⟩
  rw [he]
  refine ⟨hp,?_,S.product_of_excess a.boundary.full hb.smooth_sum⟩
  have h₀ := (hp.analytic.differentiableAt (Metric.ball_mem_nhds (0:ℂ) (by norm_num))).hasDerivAt
  rwa [hd] at h₀

end Plane
end Steklov
