module

public import Steklov.Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Multiplicity in the unscaled, all-tests weak equation. There is no
enumeration of the spectrum in the definition. -/

@[expose] public section

noncomputable section

namespace Steklov

open Filter Module Set
open scoped RealInnerProductSpace Topology

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Pairs `(gradient, boundary trace)` solving the weak equation at `t`.
The tests run over all admissible pairs, including constants and zero traces. -/
def weak (P : Submodule ℝ (A × B)) (t : ℝ) : Submodule ℝ (A × B) where
  carrier := {x | x ∈ P ∧ ∀ y ∈ P, ⟪x.1,y.1⟫ = t * ⟪x.2,y.2⟫}
  zero_mem' := ⟨P.zero_mem,by simp⟩
  add_mem' hx hy := ⟨P.add_mem hx.1 hy.1,fun z hz => by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hx.2 z hz, hy.2 z hz, mul_add]⟩
  smul_mem' r _ hx := ⟨P.smul_mem r hx.1,fun z hz => by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, hx.2 z hz, mul_left_comm r t]⟩

private lemma fibers {f : ℕ → ℝ} (h : Tendsto f atTop atTop) (t : ℝ) :
    {i | f i = t}.Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (eventually_gt_atTop t))
  exact (finite_lt_nat n).subset fun i hi => lt_of_not_ge (fun he => (hn i he).ne' hi)

private lemma smaller {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Monotone g)
    {n : ℕ} (ha : ∀ m < n, f m = g m) (hb : f n < g n) :
    {i | g i = f n}.ncard < {i | f i = f n}.ncard := by
  refine ncard_lt_ncard ⟨?_, fun h => hb.ne' (h (show n ∈ {i | f i = f n} from rfl))⟩ (fibers hf _)
  intro i hi
  exact (ha i (lt_of_not_ge fun he => (hb.trans_le (hg he)).ne' hi)).trans hi

private lemma order_ext {f g : ℕ → ℝ} (mf : Monotone f) (mg : Monotone g)
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (hc : ∀ t > 0, {i | f i = t}.ncard = {i | g i = t}.ncard) (n : ℕ) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy (f n) (g n) with h|h|h
    · exact ((smaller hf mg ih h).ne (hc _ (pf n)).symm).elim
    · exact h
    · exact ((smaller hg mf (fun m hm => (ih m hm).symm) h).ne (hc _ (pg n))).elim

namespace TraceGraph

variable [CompleteSpace B] (G : TraceGraph A B)

def pack : G.energy →ₗ[ℝ] A × B :=
  G.energy.subtype.prod (G.d • (G.bdry.subtype.comp G.tr))

lemma pack_injective : Function.Injective G.pack :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

variable [CompleteSpace A]

lemma weak_pair {t : ℝ} (ht : 0 < t) (z : A × B) :
    z ∈ weak G.pairs t ↔ ∃ x : G.energy, G.pack x = z ∧
      ∀ y, ⟪x,y⟫ = (t*G.d^2) * ⟪G.tr x,G.tr y⟫ := by
  rcases z with ⟨a,b⟩
  constructor
  · rintro ⟨h,hv⟩
    have ha : a ∈ G.energy := ⟨G.head h, (G.Z.mem_orthogonal' a).mpr fun u hu => by
      simpa using hv (u,0) hu⟩
    have hb : b ∈ G.bdry := (G.C.mem_orthogonal' b).mpr fun v hv' => by
      simpa [ht.ne'] using (hv (0,v) hv').symm
    let x : G.energy := ⟨a,ha⟩
    have he : G.d • (G.tr x : B) = b := sub_eq_zero.mp (Submodule.disjoint_def.mp
      G.C.orthogonal_disjoint _ (by
        change (0,G.d • (G.tr x : B)-b) ∈ G.pairs
        simpa [x] using G.pairs.sub_mem (G.pair x) h)
      (G.bdry.sub_mem (G.bdry.smul_mem _ (G.tr x).property) hb))
    refine ⟨x,Prod.ext rfl he,fun y => ?_⟩
    have hy := hv _ (G.pair y)
    change ⟪a,(y : A)⟫ = t * ⟪b,G.d • (G.tr y : B)⟫ at hy
    rw [← he, real_inner_smul_left, real_inner_smul_right] at hy
    exact hy.trans (by change _ = _ * ⟪(G.tr x : B),(G.tr y : B)⟫; ring)
  · rintro ⟨x,he,hw⟩
    rw [← he]
    refine ⟨G.pair x,?_⟩
    rintro ⟨u,v⟩ h
    obtain ⟨y,hu,hv⟩ := G.decompose h
    have ha := (G.Z.mem_orthogonal' _).mp x.property.2 _ hu
    have hb := (G.C.mem_orthogonal' _).mp (G.tr x).property _ hv
    rw [inner_sub_right, sub_eq_zero] at ha hb
    change ⟪(x : A),u⟫ = t * ⟪G.d • (G.tr x : B),v⟫
    rw [ha, real_inner_smul_left, hb, real_inner_smul_right]
    exact (hw y).trans (by change _ = t * (G.d * (G.d * ⟪G.tr x,G.tr y⟫)); ring)

variable {G} {σ : ℕ → ℝ} {a : Boundary G} (S : TraceSystem a.modes σ)

def unscaled (G : TraceGraph A B) (σ : ℕ → ℝ) (j : ℕ) := σ (j+1) / G.d^2

private lemma span_weak {t : ℝ} (ht : 0 < t) (hf : {j | G.unscaled σ j = t}.Finite) :
    weak G.pairs t = Submodule.span ℝ (range (G.pack ∘ S.energy ∘
      (Subtype.val : {j | G.unscaled σ j = t} → ℕ))) := by
  let I := {j | G.unscaled σ j = t}
  let : Fintype I := hf.fintype
  have hm (j : ℕ) : j ∈ I ↔ σ (j+1) = t*G.d^2 := div_eq_iff (pow_ne_zero _ G.pos.ne')
  apply le_antisymm
  · intro z hz
    obtain ⟨x,rfl,hx⟩ := (G.weak_pair ht z).mp hz
    have hs : Function.support (fun j => S.energy.repr x j • S.energy j) ⊆ I := by
      intro j hj
      change S.energy.repr x j • S.energy j ≠ 0 at hj
      have hn : ⟪S.energy j,x⟫ ≠ 0 := fun h => hj (by rw [S.energy.repr_apply_apply, h, zero_smul])
      have he := hx (S.energy j)
      rw [real_inner_comm, real_inner_comm (G.tr (S.energy j))] at he
      have e : ⟪S.energy j,x⟫ = σ (j+1) * ⟪G.tr (S.energy j),G.tr x⟫ := S.weak j x
      exact (hm j).mpr (mul_right_cancel₀ (right_ne_zero_of_mul (e ▸ hn)) (e.symm.trans he))
    have hsum := (hasSum_subtype_iff_of_support_subset hs).mpr (S.energy.hasSum_repr x)
    rw [hsum.unique (hasSum_fintype _), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    simp only [Function.comp_apply, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine (G.weak_pair ht _).mpr ⟨S.energy i,rfl,fun y => ?_⟩
    rw [← (hm i).mp i.property]
    exact S.weak _ _

include S in
theorem multiplicity {t : ℝ} (ht : 0 < t) (h : Tendsto (G.unscaled σ) atTop atTop) :
    FiniteDimensional ℝ (weak G.pairs t) ∧
      finrank ℝ (weak G.pairs t) = {j | G.unscaled σ j = t}.ncard := by
  have hf := fibers h t
  let : Fintype {j | G.unscaled σ j = t} := hf.fintype
  rw [span_weak S ht hf, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact ⟨FiniteDimensional.span_of_finite _ (finite_range _),finrank_span_eq_card
    ((S.energy.orthonormal.linearIndependent.comp _ Subtype.val_injective).map' G.pack
      (LinearMap.ker_eq_bot.mpr G.pack_injective))⟩

omit [CompleteSpace A] [CompleteSpace B] in
lemma divergent {u : ℕ → ℝ} (h : Tendsto (fun j : ℕ => u (j+1) / ((j : ℝ)+1))
    atTop (𝓝 (1/2))) (G : TraceGraph A B) : Tendsto (G.unscaled u) atTop atTop := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine ((h.pos_mul_atTop (by norm_num) ht).atTop_div_const (pow_pos G.pos 2)).congr fun j => ?_
  rw [div_mul_cancel₀ _ (by positivity)]; rfl

variable {A' B' : Type*} [NormedAddCommGroup A'] [InnerProductSpace ℝ A'] [CompleteSpace A']
  [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']
  {G' : TraceGraph A' B'} {τ : ℕ → ℝ} {b : Boundary G'} (T : TraceSystem b.modes τ)

include S T in
theorem normalized_eq {q r : ℕ} (h : a.modes.PairBound q) (k : b.modes.PairBound r)
    (he : ∀ t > 0, finrank ℝ (weak G.pairs t) = finrank ℝ (weak G'.pairs t)) :
    G.d^2 = G'.d^2 ∧ ∀ j, σ (j+1) = τ (j+1) := by
  have hs := S.weyl_of_excess a.full h.rough_sum
  have ht := T.weyl_of_excess b.full k.rough_sum
  have ds := divergent hs G
  have dt := divergent ht G'
  have hu := order_ext (f := G.unscaled σ) (g := G'.unscaled τ)
    (fun _ _ h => div_le_div_of_nonneg_right (S.mono h) (sq_nonneg _))
    (fun _ _ h => div_le_div_of_nonneg_right (T.mono h) (sq_nonneg _))
    (fun i => div_pos (S.pos i) (pow_pos G.pos 2)) (fun i => div_pos (T.pos i) (pow_pos G'.pos 2))
    ds dt (fun t ht => (multiplicity S ht ds).2.symm.trans ((he t ht).trans (multiplicity T ht dt).2))
  have hz : (1/2 : ℝ) / G.d^2 = 1/2 / G'.d^2 := by
    refine tendsto_nhds_unique ((hs.div_const _).congr ?_) (ht.div_const _)
    intro j
    rw [div_right_comm, div_right_comm (τ _)]
    exact congrArg (· / ((j : ℝ)+1)) (hu j)
  have hd : G.d^2 = G'.d^2 := (mul_left_cancel₀ (by norm_num : (1/2 : ℝ) ≠ 0)
    ((div_eq_div_iff (pow_ne_zero _ G.pos.ne') (pow_ne_zero _ G'.pos.ne')).mp hz)).symm
  refine ⟨hd, fun j => ?_⟩
  have he' := hu j
  rw [unscaled,unscaled,← hd] at he'
  exact (div_left_inj₀ (pow_ne_zero _ G.pos.ne')).mp he'

end TraceGraph
end Steklov
