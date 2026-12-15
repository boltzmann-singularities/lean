module

public import BoltzmannBlowup.Fluid.VelocityTail.Power
public import BoltzmannBlowup.Fluid.Classical.Basic

/-!
# Sharp decay and obstruction to uniform rapid decay

The estimate after `eq:data` in §3 gives a concrete line on which every
larger velocity weight is unbounded. This rules out uniform rapid
velocity decay already at derivative order zero. The estimate persists
under the positive compensation and the regular summand in `eq:datum`
(5.1). See `pulse_sharp`, `Sharp.uniform_iff` and `Sharp.not_rapid`.
-/

@[expose] public section
noncomputable section

open Filter Set Bornology

namespace BoltzmannBlowup.Fluid.VelocityTail

open Pulse

variable {ε T t d q m : ℝ} {N : ℕ} {S : Packets} {f g : Vel → Vel → ℝ}

/-- Position at which the particle of velocity v hits the focus at time T. -/
def ray (ε T t : ℝ) (v : Vel) : Vel := -(((T-t)/ε) • v)

/-- The chosen position makes the transported position zero. -/
theorem ray_zero (ε T t : ℝ) (v : Vel) : Y ε T t (ray ε T t v) v = 0 := by
  simp [ray,Y,freeX]

/-- Uniform upper bound at velocity order q and matching positive lower
bound at the specific position dictated by free transport. -/
structure Sharp (ε T t q : ℝ) (f : Vel → Vel → ℝ) : Prop where
  /-- The upper bound holds at every position and every velocity. -/
  upper : ∃ C > (0:ℝ), ∀ x v, bracket v ^ q * |f x v| ≤ C
  /-- The lower bound holds in every direction at all sufficiently large speeds. -/
  lower : ∃ c > (0:ℝ), ∀ᶠ v in cobounded Vel, c ≤ bracket v ^ q * f (ray ε T t v) v

/-- The exact algebraic order of the free pulse on every time slice. -/
theorem pulse_sharp (hN : ReadyFrom S N) (hε : 0 < ε)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (T t : ℝ) :
    Sharp ε T t (exponent d) (pulse ε T S d N t) := by
  refine ⟨⟨6 * ((1+4*ε) ^ exponent d * (ε ^ 3)⁻¹),by positivity,fun x v => ?_⟩,
    ⟨(ε ^ exponent d * (ε ^ 3)⁻¹)/2,by positivity,?_⟩⟩
  · rw [abs_of_nonneg (hN.pulse_nonneg hε T hd t x v)]
    exact pulse_upper hN hε hl hd T t x v
  · filter_upwards [pulse_lower S N hε hl hd] with v hv
    exact hv _ _ _ (ray_zero ε T t v)

/-- Positive scaling and addition of a background nonnegative on the
incoming line preserve the two-sided estimate. -/
theorem Sharp.combine (h : Sharp ε T t q f) {a : ℝ} (ha : 0 < a)
    (hu : ∃ B : ℝ, 0 ≤ B ∧ ∀ x v, bracket v ^ q * |g x v| ≤ B)
    (hl : ∀ᶠ v in cobounded Vel, 0 ≤ g (ray ε T t v) v) :
    Sharp ε T t q (fun x v => g x v + a * f x v) := by
  obtain ⟨A,hA,hf⟩ := h.upper
  obtain ⟨B,hB,hg⟩ := hu
  obtain ⟨c,hc,hc'⟩ := h.lower
  refine ⟨⟨B+a*A,by positivity,?_⟩,⟨a*c,mul_pos ha hc,?_⟩⟩
  · intro x v
    have hq := Real.rpow_nonneg (bracket_pos v).le q
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hq).trans ?_
    rw [mul_add,abs_mul,abs_of_pos ha,mul_left_comm _ a]
    exact add_le_add (hg x v) (mul_le_mul_of_nonneg_left (hf x v) ha.le)
  · filter_upwards [hc',hl] with v hv hh
    rw [mul_add,mul_left_comm _ a]
    exact (mul_le_mul_of_nonneg_left hv ha.le).trans (le_add_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) hh))

/-- Every strictly higher velocity weight diverges along the incoming line. -/
theorem Sharp.diverges (h : Sharp ε T t q f) (hm : q < m) :
    Tendsto (fun v => bracket v ^ m * f (ray ε T t v) v) (cobounded Vel) atTop := by
  obtain ⟨c,hc,hc'⟩ := h.lower
  have hb : Tendsto (fun v : Vel => bracket v) (cobounded Vel) atTop :=
    tendsto_atTop_mono norm_le_bracket tendsto_norm_cobounded_atTop
  refine tendsto_atTop_mono' _ ?_
    (((tendsto_rpow_atTop (sub_pos.mpr hm)).comp hb).atTop_mul_const hc)
  filter_upwards [hc'] with v hv
  change bracket v ^ (m-q) * c ≤ bracket v ^ m * f (ray ε T t v) v
  exact (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg (bracket_pos _).le (m-q))).trans_eq
    (by rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), sub_add_cancel])

/-- A uniform polynomial estimate at any larger exponent is impossible. -/
theorem Sharp.no_faster (h : Sharp ε T t q f) (hm : q < m) :
    ¬ ∃ C : ℝ, ∀ x v, bracket v ^ m * |f x v| ≤ C := by
  rintro ⟨C,hC⟩
  obtain ⟨v,hv⟩ := ((h.diverges hm).eventually (eventually_gt_atTop C)).exists
  exact hv.not_ge ((mul_le_mul_of_nonneg_left (le_abs_self _)
    (Real.rpow_nonneg (bracket_pos v).le m)).trans (hC _ v))

/-- The uniform polynomial weights of the function are precisely those
up to and including the stated exponent. -/
theorem Sharp.uniform_iff (h : Sharp ε T t q f) (m : ℝ) :
    (∃ C : ℝ, ∀ x v, bracket v ^ m * |f x v| ≤ C) ↔ m ≤ q := by
  constructor
  · exact fun hb => le_of_not_gt fun hm => h.no_faster hm hb
  · intro hm
    obtain ⟨C,_,hc⟩ := h.upper
    refine ⟨C,fun x v => ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hm) (abs_nonneg _)).trans (hc x v)

/-- In particular the fourth power alone obstructs rapid decay on the
whole phase space for either density choice. -/
theorem Sharp.not_rapid (h : Sharp ε T t q f) (hq : q < 4) :
    ¬ Classical.Rapid (Function.uncurry f) := by
  intro hr
  obtain ⟨C,_,hb⟩ := hr.bound 0 4
  apply h.no_faster hq
  refine ⟨C, fun x v => ?_⟩
  simpa only [Real.rpow_ofNat, norm_iteratedFDeriv_zero, Function.uncurry,
    Real.norm_eq_abs] using hb (x,v)

end BoltzmannBlowup.Fluid.VelocityTail
