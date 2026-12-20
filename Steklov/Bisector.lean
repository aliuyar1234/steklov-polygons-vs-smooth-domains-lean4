module

public import Steklov.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In coordinates along the inward bisector a unit speed arc is
`(r |s|, -m s)` with `m > 0`. Straight arcs are included (`r = 0`). -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Set Filter Complex
open scoped Topology

variable {Ω : Set ℂ} {q : ℕ} {x y d u v b : ℂ}

structure Bend where
  r : ℝ
  m : ℝ
  hr : 0 ≤ r
  hm : 0 < m
  sq : r^2 + m^2 = 1

namespace Bend

variable (c : Bend)

def line (s : ℝ) : ℂ := ⟨c.r*|s|,-(c.m*s)⟩

def lower : ℂ := ⟨c.r,-c.m⟩
def upper : ℂ := ⟨c.r,c.m⟩

lemma unit : ‖c.lower‖ = 1 := by
  have h : ‖c.lower‖^2 = 1 := by
    rw [Complex.sq_norm,normSq_apply,← pow_two,← pow_two]
    simpa [lower] using c.sq
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg c.lower])

lemma on_right {s} (hs : 0 ≤ s) : c.line s = s • c.lower := by
  apply Complex.ext <;> simp [line,lower,abs_of_nonneg hs,mul_comm]

lemma on_left {s} (hs : s ≤ 0) : c.line s = (-s) • c.upper := by
  apply Complex.ext <;> simp [line,upper,abs_of_nonpos hs,mul_comm]

lemma read {w : ℂ} (he : c.r*|w.im| = c.m*w.re) : c.line (-w.im / c.m) = w := by
  apply Complex.ext
  · change c.r * |-w.im/c.m| = w.re
    rw [abs_div,abs_neg,abs_of_pos c.hm,← mul_div_assoc,he,mul_div_assoc,mul_div_cancel₀ _ c.hm.ne']
  · change -(c.m * (-w.im/c.m)) = w.im
    rw [mul_div_cancel₀ _ c.hm.ne',neg_neg]

lemma axis {z : ℂ} (h : c.r*|z.im| ≤ c.m*z.re) : 0 ≤ z.re :=
  nonneg_of_mul_nonneg_right ((mul_nonneg c.hr (abs_nonneg _)).trans h) c.hm

lemma tip {z : ℂ} (hp : 0 < c.r) (h : c.r*|z.im| ≤ c.m*z.re) (he : z.re ≤ 0) : z = 0 := by
  have ht := h.trans (mul_nonpos_of_nonneg_of_nonpos c.hm.le he)
  exact Complex.ext ((c.axis h).antisymm' he) (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right ht hp))

end Bend

structure Fan (Ω : Set ℂ) (x : ℂ) extends Bend where
  b : ℂ
  norm : ‖b‖ = 1
  support : ∀ z ∈ closure Ω, r*|(b*(z-x)).im| ≤ m*(b*(z-x)).re
  inside : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ r*|(b*(z-x)).im| < m*(b*(z-x)).re
  sharp : 0 < r ↔ x ∈ (closure Ω).extremePoints ℝ

lemma orient_rotate (hb : ‖b‖ = 1) (k : ℝ) (u v : ℂ) :
    orient k u v = orient k (b*u) (b*v) := by
  have hn := congrArg (· ^ 2) hb
  rw [Complex.sq_norm,normSq_apply,one_pow] at hn
  simp only [orient,mul_re,mul_im]
  linear_combination -k * (u.re*v.im-u.im*v.re) * hn

private lemma bisect (hu : Side Ω x 1 u) (hv : Side Ω x (-1) v) (p : Polygon q Ω) :
    ∃ (c : Bend) (b : ℂ), ‖b‖ = 1 ∧ b*u = c.lower ∧ b*v = c.upper := by
  obtain ⟨y,hy⟩ := p.1
  have hn : v-u ≠ 0 := sub_ne_zero.mpr fun he => by
    have h₁ := hu.positive p one_ne_zero hy
    have h₂ := hv.positive p (by norm_num) hy
    simp only [he,orient,neg_one_mul,one_mul] at h₁ h₂
    linarith
  let b := I * ↑‖v-u‖ / (v-u)
  have hp := norm_pos_iff.mpr hn
  have hb : ‖b‖ = 1 := by simp [b,hp.ne']
  have he : b*v-b*u = I * ↑‖v-u‖ := by rw [← mul_sub]; exact div_mul_cancel₀ _ hn
  have hr : (b*v).re = (b*u).re := by simpa [sub_eq_zero] using congrArg re he
  have hi : (b*u).im < (b*v).im := by
    have := congrArg im he
    rw [sub_im,mul_im I,I_re,I_im,zero_mul,one_mul,zero_add,ofReal_re] at this
    exact sub_pos.mp (this.symm ▸ hp)
  have h₁ : ‖b*u‖^2 = 1 := by simp [hb,hu.unit]
  have h₂ : ‖b*v‖^2 = 1 := by simp [hb,hv.unit]
  rw [Complex.sq_norm,normSq_apply] at h₁
  rw [Complex.sq_norm,normSq_apply,hr] at h₂
  have hh : (b*u).im = -(b*v).im := by
    have hz : ((b*v).im - (b*u).im)*((b*v).im + (b*u).im) = 0 := by linarith
    linarith [(mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hi).ne']
  have hm : 0 < (b*v).im := by linarith
  have ha := hu.on_ray hv.travel
  rw [orient_rotate hb,orient,hr,hh] at ha
  have hr' : 0 ≤ (b*u).re := nonneg_of_mul_nonneg_right (by linarith) hm
  exact ⟨⟨(b*u).re,(b*v).im,hr',hm,by linarith⟩,b,hb,Complex.ext rfl hh,Complex.ext hr rfl⟩

theorem Side.fan (hu : Side Ω x 1 u) (hv : Side Ω x (-1) v) (p : Polygon q Ω) :
    ∃ c : Fan Ω x, c.b*u = c.lower ∧ c.b*v = c.upper := by
  obtain ⟨c,b,hb,he,he'⟩ := bisect hu hv p
  have hs (z) (hz : z ∈ closure Ω) : c.r*|(b*(z-x)).im| ≤ c.m*(b*(z-x)).re := by
    have ha := hu.support z hz
    have hd := hv.support z hz
    rw [orient_rotate hb,he,orient] at ha
    rw [orient_rotate hb,he',orient] at hd
    simp only [Bend.lower,Bend.upper] at ha hd
    rw [← abs_of_nonneg c.hr,← abs_mul,abs_le]; constructor <;> linarith
  refine ⟨⟨c,b,hb,hs,?_,?_⟩,he,he'⟩
  · filter_upwards [hu.spans hv p] with z hz
    rw [hz,orient_rotate hb,orient_rotate hb (-1),he,he',orient,orient,
      ← abs_of_nonneg c.hr,← abs_mul,abs_lt]
    simp only [Bend.lower,Bend.upper]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [p.convex.mem_extremePoints_iff_forall_add_sub]
  constructor
  · intro hp
    refine ⟨frontier_subset_closure (hu.base p one_ne_zero),fun z ha hd => ?_⟩
    have h₁ := hs _ ha
    have h₂ := c.axis (hs _ hd)
    rw [add_sub_cancel_left] at h₁
    rw [sub_right_comm,sub_self,zero_sub,mul_neg,neg_re,neg_nonneg] at h₂
    exact (mul_eq_zero.mp (c.tip hp h₁ h₂)).resolve_left (unit_ne hb)
  · rintro ⟨_,h⟩
    by_contra! hn
    have hh : v = -u := mul_left_cancel₀ (unit_ne hb) (by
      rw [mul_neg,he,he']; apply Complex.ext <;> simp [Bend.upper,Bend.lower,hn.antisymm c.hr])
    obtain ⟨t,⟨ha,hd⟩,hp⟩ := (((hu.travel.and hv.travel).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    change 0 < t at hp
    rw [hh,smul_neg,← sub_eq_add_neg] at hd
    exact smul_ne_zero hp.ne' (unit_ne hu.unit) (h _ (ha hp.le) (hd hp.le))

end Steklov.Plane
