module

public import Steklov.Plane
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Ring

/-! The intrinsic boundary space W^{1/2,2}. Its norm is the maximum of the
L² norm and the Slobodeckij seminorm. No trace or extension occurs here. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Filter
open scoped Topology

abbrev Differences (Ω : Set ℂ) := Lp ℝ 2 ((edge Ω).prod (edge Ω))

variable {Ω : Set ℂ}

def differenceQuotient (b : Data Ω) (p : ℂ × ℂ) := (b p.1 - b p.2) / dist p.1 p.2

private lemma both {P : ℂ → Prop} (h : ∀ᵐ z ∂edge Ω, P z) :
    ∀ᵐ p ∂(edge Ω).prod (edge Ω), P p.1 ∧ P p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

/-- Square integrability of the difference quotient on the full boundary
product, with the Euclidean chord in the denominator (zero on the diagonal). -/
def Half (Ω : Set ℂ) : Submodule ℝ (Data Ω × Differences Ω) where
  carrier := {p | ⇑p.2 =ᵐ[(edge Ω).prod (edge Ω)] differenceQuotient p.1}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 ((edge Ω).prod (edge Ω)),
      both (Lp.coeFn_zero ℝ 2 (edge Ω))] with p hz h
    simp only [Prod.fst_zero,Prod.snd_zero,differenceQuotient,h.1,h.2,hz,Pi.zero_apply,sub_zero,zero_div]
  add_mem' {x y} hx hy := by
    filter_upwards [hx,hy,Lp.coeFn_add x.2 y.2,both (Lp.coeFn_add x.1 y.1)] with p ha hb hc hd
    simp only [Prod.snd_add,Prod.fst_add,differenceQuotient,hc,hd.1,hd.2,Pi.add_apply,ha,hb]
    ring
  smul_mem' r x hx := by
    filter_upwards [hx,Lp.coeFn_smul r x.2,both (Lp.coeFn_smul r x.1)] with p ha hb hc
    simp only [Prod.smul_snd,Prod.smul_fst,differenceQuotient,hb,hc.1,hc.2,Pi.smul_apply,
      smul_eq_mul,ha]
    ring

namespace Half

def value (Ω : Set ℂ) : Half Ω →L[ℝ] Data Ω :=
  (ContinuousLinearMap.fst ℝ (Data Ω) (Differences Ω)).comp (Half Ω).subtypeL

theorem injective : Function.Injective (value Ω) := by
  intro f g he
  change f.val.1 = g.val.1 at he
  have hf : ⇑f.val.2 =ᵐ[(edge Ω).prod (edge Ω)] differenceQuotient f.val.1 := f.property
  rw [he] at hf
  exact Subtype.ext (Prod.ext he (Lp.ext (hf.trans (Filter.EventuallyEq.symm g.property))))

theorem range (b : Data Ω) : (∃ f : Half Ω, value Ω f = b) ↔
    MemLp (differenceQuotient b) 2 ((edge Ω).prod (edge Ω)) := by
  constructor
  · rintro ⟨f,rfl⟩; exact (Lp.memLp f.val.2).ae_eq f.property
  · intro h; exact ⟨⟨(b,h.toLp _),h.coeFn_toLp⟩,rfl⟩

theorem closed (Ω : Set ℂ) : IsClosed (Half Ω : Set (Data Ω × Differences Ω)) := by
  apply IsSeqClosed.isClosed
  intro f b hf ht
  obtain ⟨m,hm,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp ht.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨n,hn,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ht.snd_nhds.comp hm.tendsto_atTop)).exists_seq_tendsto_ae
  have hh : ∀ᵐ p ∂(edge Ω).prod (edge Ω), ∀ i : ℕ,
      (f i).2 p = differenceQuotient (f i).1 p := ae_all_iff.mpr hf
  filter_upwards [both h₁,h₂,hh] with p h₁ h₂ hh
  exact tendsto_nhds_unique (h₂.congr (fun i => hh (m (n i))))
    (((h₁.1.sub h₁.2).div_const (dist p.1 p.2)).comp hn.tendsto_atTop)

instance : CompleteSpace (Half Ω) := (closed Ω).completeSpace_coe

end Half
end Steklov.Plane
