module

public import Steklov.Circuit
public import Steklov.Addresses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize one circuit to period 2π, retaining its local descriptions
at the chosen speed. The bound on chords uses only right derivatives. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Real Pole MeasureTheory
open scoped Topology

variable {Ω : Set ℂ} {P : Walk → Prop} {x : ℂ}

structure Tour (Ω : Set ℂ) (P : Walk → Prop) where
  d : ℝ
  pos : 0 < d
  γ : Walk
  cont : Continuous γ
  periodic : Function.Periodic γ (2*π)
  short : ∀ s t, s < t → t < s+2*π → γ s ≠ γ t
  full : γ '' period = frontier Ω
  arcs : ∀ s : ℝ, ∃ f, P f ∧ ∀ t : ℝ, γ (t+s) = f (d^2*t)

theorem Atlas.tour (a : Atlas (frontier Ω) P) (hx : x ∈ frontier Ω)
    (surj : ∀ f, f 0 = x → (∀ s, P (slide f s)) → range f = frontier Ω) :
    ∃ l : Tour Ω P, l.γ 0 = x := by
  obtain ⟨f,he,hf⟩ := a.follow hx
  obtain ⟨L,hL,hp,hi⟩ := a.first_return hf
  let c := L/(2*π)
  have hc : 0 < c := by unfold c; positivity
  have hL' : c*(2*π) = L := div_mul_cancel₀ _ (by positivity)
  let γ (t : ℝ) := f (c*t)
  have hper : Function.Periodic γ (2*π) := by
    intro t; simp only [γ,mul_add,hL',hp _]
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun _ => a.continuous (hf _)
  refine ⟨⟨√c,Real.sqrt_pos.mpr hc,γ,hcont.comp (continuous_const.mul continuous_id'),
    hper,?_,?_,?_⟩,by simpa [γ] using he⟩
  · intro s t h h'
    apply hi _ _ (mul_lt_mul_of_pos_left h hc)
    simpa only [mul_add,hL'] using mul_lt_mul_of_pos_left h' hc
  · rw [← surj f he hf]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t,_,rfl⟩; exact ⟨_,rfl⟩
    rintro _ ⟨t,rfl⟩
    obtain ⟨n,hn⟩ := wrap (t/c:ℝ)
    rw [← Complex.ofReal_zsmul,← Complex.ofReal_sub,Complex.ofReal_re] at hn
    exact ⟨_,Ico_subset_Icc_self hn,(hper.sub_zsmul_eq n).trans
      (congrArg f (mul_div_cancel₀ t hc.ne'))⟩
  · intro s; refine ⟨_,hf (c*s),fun t => ?_⟩
    simp [γ,slide,Real.sq_sqrt hc.le,mul_add]

namespace Tour

variable (l : Tour Ω P)

lemma on_edge (t : ℝ) : l.γ t ∈ frontier Ω := by
  obtain ⟨n,hn⟩ := wrap t
  rw [← Complex.ofReal_zsmul,← Complex.ofReal_sub,Complex.ofReal_re] at hn
  exact l.full.le ⟨_,Ico_subset_Icc_self hn,l.periodic.sub_zsmul_eq n⟩

lemma simple : InjOn l.γ (Ico (-π) π) := by
  intro s hs t ht he
  rcases lt_trichotomy s t with h|h|h
  · exact (l.short _ _ h (by linarith [hs.1,ht.2]) he).elim
  · exact h
  · exact (l.short _ _ h (by linarith [ht.1,hs.2]) he.symm).elim

lemma lip (h : ∀ s, ∃ u, HasDerivWithinAt l.γ u (Ici s) s ∧ ‖u‖ = l.d^2) :
    LipschitzWith ⟨l.d^2,sq_nonneg _⟩ l.γ := by
  choose u hu he using h
  have hb (s t) (hst : s ≤ t) : dist (l.γ t) (l.γ s) ≤ l.d^2 * dist t s := by
    rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment l.cont.continuousOn
      (fun x _ => hu x) (fun x _ => (he x).le) _ (right_mem_Icc.mpr hst)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total t s with h|h
  · exact hb _ _ h
  · rw [dist_comm,dist_comm s]; exact hb _ _ h

def loop (h : ∀ s, ∃ u, HasDerivWithinAt l.γ u (Ici s) s ∧ ‖u‖ = l.d^2)
    (hs : ∀ᵐ s ∂volume.restrict period, HasDerivAt l.γ (deriv l.γ s) s ∧ ‖deriv l.γ s‖ = l.d^2) :
    Loop Ω := ⟨l.d,l.pos,l.γ,l.lip h,hs,by simpa [show -π+2*π = π by ring] using
      (l.periodic (-π)).symm,l.simple,l.full⟩

end Tour

end Steklov.Plane
