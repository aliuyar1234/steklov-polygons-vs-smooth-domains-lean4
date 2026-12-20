module

public import Steklov.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second corner test, independent of the conformal chart. The real and
imaginary parts of an analytic function are `x` and `-J x` modulo constants.
Only two moments of their boundary values will enter the obstruction. -/

@[expose] public section

noncomputable section

namespace Steklov

open Finset Real Filter Modes
open scoped RealInnerProductSpace Topology

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] (D : Modes H B)

/-- Complex cosine and sine coefficients. The conjugation in `Modes` is
clockwise, hence the minus sign. -/
def Modes.z (x : H) (i : Mode) : ℂ :=
  ↑⟪D.tr (D.v i), D.tr x⟫ - Complex.I * ↑⟪D.tr (D.v i), D.tr (D.J x)⟫

def Modes.shell (x y : H) (j : ℕ) : ℝ := ((j : ℝ)+1) *
  (D.z y (0,j) * D.z x (1,j) - D.z x (0,j) * D.z y (1,j)).im

private lemma inner_mode (i : Mode) (y : H) : ⟪D.v i,y⟫ =
    freq i * ⟪velocity (D.tr ∘ D.v) i,D.tr (D.J y)⟫ := by
  rw [← D.stokes, primitive, D.J.inner_map_map, real_inner_smul_left,
    mul_inv_cancel_left₀ (freq_pos i).ne']

theorem Modes.shell_sum (x y : H) (n : ℕ) :
    ∑ j ∈ range n, D.shell x y j = defect (D.P n) y x := by
  let f (i : Mode) := ⟪D.tr (D.v i),D.tr y⟫ * ⟪D.v i,x⟫ -
    ⟪D.tr (D.v i),D.tr x⟫ * ⟪D.v i,y⟫
  have h : defect (D.P n) y x = ∑ i ∈ band n, f i := by
    rw [defect, real_inner_comm (D.P n x), P, P, sum_inner, sum_inner,
      ← sum_sub_distrib, band, sum_image (inj n).injOn]
    simp only [real_inner_smul_left, f]
  rw [h, sum_band]
  refine sum_congr rfl fun j _ => ?_
  simp [shell,z,f,inner_mode,velocity,Fin.rev,freq,inner_neg_left]
  ring

variable {D} {σ : ℕ → ℝ} [CompleteSpace B] (S : TraceSystem D σ)

include S in
private lemma portions {C : ℝ} {n : ℕ} (hn : √(1-ratio σ n^2) ≤ 1/2)
    (x : H) (hx : ‖x‖ ≤ C) : ‖D.P n x‖ ≤ 2*C ∧ ‖x-D.P n x‖ ≤ 2*C := by
  let u := D.P n x
  let v := x-u
  have he : u+v = x := add_sub_cancel _ _
  have ha := (neg_le_abs _).trans (S.low_high n x x).2
  have hb : -⟪u,v⟫ ≤ 1/2 * ‖u‖ * ‖v‖ := ha.trans (by gcongr)
  have hc : 0 ≤ C := (norm_nonneg _).trans hx
  have hd : ‖u‖^2 + ‖v‖^2 ≤ 2*C^2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (he ▸ hx : ‖u+v‖ ≤ C) 2
    rw [norm_add_sq_real] at hs
    linarith [sq_nonneg (‖u‖-‖v‖)]
  change ‖u‖ ≤ _ ∧ ‖v‖ ≤ _
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    linarith [sq_nonneg ‖u‖,sq_nonneg ‖v‖,sq_nonneg C]

include S in
private lemma small_sums (hs : Tendsto (ratio σ) atTop (𝓝 1)) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : H, ‖x‖ ≤ C → ‖y‖ ≤ C →
      ∑ j ∈ range n, D.shell x y j ∈ Set.Ioo (-ε) ε := by
  have ht : Tendsto (fun n => √(1-ratio σ n^2)) atTop (𝓝 0) := by
    simpa using ((hs.pow 2).const_sub 1).sqrt
  have he := ht.const_mul (2*(2*C)^2)
  rw [mul_zero] at he
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    he.eventually (gt_mem_nhds hε)] with n hn hh
  intro x y hx hy
  have hx' := portions S hn.le x hx
  have hy' := portions S hn.le y hy
  rw [D.shell_sum]
  exact abs_lt.mp ((S.defect_le _ _ _ hy'.1 hy'.2 hx'.1 hx'.2).trans_lt hh)

def Modes.sample (x : ℕ → H) (N j : ℕ) :=
  D.shell (x N) (x (2*N)) j * (N : ℝ)^3 / ((j:ℝ)+1)^2

include S in
private lemma select (hs : Tendsto (ratio σ) atTop (𝓝 1)) (x : ℕ → H) {C : ℝ}
    (hx : ∀ N > 0, ‖x N‖ ≤ C) (l : ℕ) :
    ∃ N j : ℕ, l < N ∧ ((j:ℝ)+1) / N ≤ 2/((l:ℝ)+1) ∧
      D.sample x N j ≤ 1/((l:ℝ)+1) := by
  let L := (l:ℝ)+1
  have hl : 0 < L := by unfold L; positivity
  have ht := small_sums S hs C (by positivity : 0 < 1/(2*L^4))
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  obtain ⟨n,hn,ha,hb⟩ := ((eventually_gt_atTop 0).and (ht.and (h2.eventually ht))).exists
  let N := (l+1)*n
  have hN : l < N := Nat.le_mul_of_pos_right _ hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < N := by omega
  have he : (N:ℝ) = L * n := by simp [N,L]
  have hu := (ha _ _ (hx N hp) (hx (2*N) (by omega))).1
  have hv := (hb _ _ (hx N hp) (hx (2*N) (by omega))).2
  have hsum : ∑ j ∈ Ico n (2*n), D.shell (x N) (x (2*N)) j ≤
      ∑ _j ∈ Ico n (2*n), 1/(L^4 * n) := by
    rw [sum_Ico_eq_sub _ (by omega),sum_const,Nat.card_Ico,show 2*n-n = n by omega,nsmul_eq_mul]
    have heq : (n:ℝ) * (1/(L^4*n)) = 1/(2*L^4)+1/(2*L^4) := by field_simp; ring
    rw [heq]
    linarith
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_Ico.mpr (by omega)) hsum
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  refine ⟨N,j,hN,?_,?_⟩
  · rw [he, div_le_div_iff₀ (by positivity) hl]
    have : (j:ℝ)+1 ≤ 2*n := by exact_mod_cast (show j+1 ≤ 2*n by omega)
    exact (mul_le_mul_of_nonneg_right this hl.le).trans_eq (by ring)
  · rw [sample,he]
    have : (n:ℝ) ≤ j+1 := by exact_mod_cast (show n ≤ j+1 by omega)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj' (by positivity))
      (sq_nonneg _)).trans ?_
    change _ ≤ 1/L
    field_simp
    gcongr

private lemma scaling (a b c d : ℂ) (n j : ℕ) :
    RCLike.im (↑(2*n) * c * ((n:ℂ)^2 / ((j:ℂ)+1) * b)/2 -
      (n:ℂ) * a * ((↑(2*n):ℂ)^2 / ((j:ℂ)+1) * d)/4) =
    ((j:ℝ)+1)*(c*b-a*d).im * (n:ℝ)^3 / ((j:ℝ)+1)^2 := by
  have e : (↑(2*n):ℂ) * c * ((n:ℂ)^2 / ((j:ℂ)+1) * b)/2 -
      (n:ℂ) * a * ((↑(2*n):ℂ)^2 / ((j:ℂ)+1) * d)/4 =
      Complex.ofReal ((n:ℝ)^3 / ((j:ℝ)+1)) * (c*b-a*d) := by
    push_cast
    ring
  rw [e,RCLike.im_to_complex,Complex.im_ofReal_mul]
  field_simp

include S in
/-- Nonzero zeroth and first moments obstruct the smooth product law. The
quantifiers allow the scale and the testing frequency to depend on one another. -/
theorem TraceSystem.moment_obstruction (x : ℕ → H) {C : ℝ} (hx : ∀ N > 0, ‖x N‖ ≤ C)
    {A B : ℂ} (hp : 0 < (A*B).im)
    (moments : ∀ N j : ℕ → ℕ, Tendsto N atTop atTop →
      Tendsto (fun l => ((j l:ℝ)+1) / N l) atTop (𝓝 0) →
      Tendsto (fun l => (N l:ℂ) * D.z (x (N l)) (0,j l)) atTop (𝓝 A) ∧
      Tendsto (fun l => (N l:ℂ)^2 / ((j l:ℂ)+1) * D.z (x (N l)) (1,j l)) atTop (𝓝 B)) :
    ¬ Tendsto (ratio σ) atTop (𝓝 1) := by
  intro hs
  choose N j hn hk hd using select S hs x hx
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun l => (hn l).le) tendsto_id
  have h2 : Tendsto (fun l => 2*N l) atTop atTop := tendsto_atTop_mono (fun l => by omega) hN
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht : Tendsto (fun l => ((j l:ℝ)+1) / N l) atTop (𝓝 0) := by
    have hu := h0.const_mul 2
    rw [mul_zero] at hu
    exact squeeze_zero (fun l => by positivity) (fun l => by simpa [div_eq_mul_inv] using hk l) hu
  have ht' : Tendsto (fun l => ((j l:ℝ)+1) / (↑(2*N l):ℝ)) atTop (𝓝 0) := by
    have hv := ht.div_const 2
    rw [zero_div] at hv
    exact hv.congr fun l => by simp only [div_div, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  obtain ⟨ha,hb⟩ := moments _ _ hN ht
  obtain ⟨hc,he⟩ := moments _ _ h2 ht'
  have hu := (((hc.mul hb).div_const (2:ℂ)).sub ((ha.mul he).div_const (4:ℂ))).im
  have hm : Tendsto (fun l => D.sample x (N l) (j l)) atTop (𝓝 ((A*B).im/4)) := by
    have hv : RCLike.im (A*B/2 - A*B/4) = (A*B).im/4 := by
      change (A*B/2 - A*B/4).im = _
      rw [show A*B/2 - A*B/4 = A*B/4 by ring, Complex.div_ofNat_im]
    rw [hv] at hu
    exact hu.congr fun l => scaling _ _ _ _ (N l) (j l)
  exact (not_le_of_gt (by positivity : 0 < (A*B).im/4)) (le_of_tendsto_of_tendsto' hm h0 hd)

end Steklov
