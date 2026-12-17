module

public import Landau.Data.PhaseRegularity
public import Landau.Hydro.Profile

/-!
# Absolute entropy and second moments

Section 4.1 of Theorem 1 (`theo:main`), after (1.3) (`eq:profile`).
We estimate both signs of f log f. The negative part is compared with
a reference density exp(−⟨y⟩−⟨v⟩), leaving only a linear moment.
This also gives a bound for the absolute entropy flux |v| f |log f|.
`initial_integrals` gives the bounds at the datum.
`Controlled.entropyMomentBound` supplies the uniform conclusion before
focusing. The scalar entropy inequality is adapted from
`BoltzmannBlowup.Data.Entropy` (focusing, 7d12bcb).
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace Landau

/-- The relative estimate itself forces its constant to be nonnegative. -/
theorem ProfileBound.const_nonneg {ε C : ℝ} {f : Gas}
    (hf : ProfileBound ε C f) (hε : 0 < ε) : 0 ≤ C := by
  have ht := (abs_nonneg _).trans (hf 0 ⟨le_rfl, zero_lt_one⟩ 0 0)
  simp only [bracket_zero, Real.one_rpow, mul_one] at ht
  exact nonneg_of_mul_nonneg_left ht hε

/-- A consequence of (1.3) with no velocity dependence in the relative factor. -/
theorem ProfileBound.le_free {ε C : ℝ} {f : Gas} (hf : ProfileBound ε C f)
    (hε : 0 < ε) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    f t x v ≤ (1 + C * ε) * free ε t x v := by
  have h := hf.abs_le_free hε ht x v
  rw [abs_of_nonneg (hf.const_nonneg hε)] at h
  exact (le_abs_self _).trans h

/-- Polynomial multiples of the exponential reference density are integrable. -/
theorem integrable_bracket_pow_exp (k : ℕ) :
    Integrable (fun y : Vel => bracket y ^ k * Real.exp (-bracket y)) := by
  have hm : Measurable (fun y : Vel => bracket y ^ k * Real.exp (-bracket y)) :=
    ((continuous_bracket.pow k).mul (Real.continuous_exp.comp continuous_bracket.neg)).measurable
  refine (integrable_Phi.const_mul ((k + 10).factorial : ℝ)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hb := bracket_pos y
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (k + 10).factorial)).mp
    (Real.pow_div_factorial_le_exp (bracket y) hb.le (k + 10))
  have hPhi : Phi y = 1 / bracket y ^ 10 := by
    rw [show 10 = 2 * 5 by decide, pow_mul, bracket_sq]
    rfl
  rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv, hPhi,
    mul_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hb _), ← pow_add, mul_comm _ (Real.exp _)]
  exact h

/-- Comparison of the negative part of r log r with an exponential reference. -/
theorem entropy_lower {r : ℝ} (hr : 0 ≤ r) (A : ℝ) :
    -(A * r + Real.exp (-A)) ≤ r * Real.log r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_add, zero_mul]
    exact neg_nonpos.mpr (Real.exp_pos _).le
  have he := Real.exp_pos (-A)
  have hl := Real.log_le_sub_one_of_pos (div_pos he h)
  rw [Real.log_div he.ne' h.ne', Real.log_exp] at hl
  have hz := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul (Real.exp (-A) / r), div_mul_cancel₀ _ h.ne'] at hz
  linarith only [hz, h]

/-- A pointwise estimate for both signs of the entropy density. -/
theorem abs_entropy_le {r A M : ℝ} (hr : 0 ≤ r) (hM : r ≤ M) (hA : 0 ≤ A) :
    r * |Real.log r| ≤ (A + M) * r + Real.exp (-A) := by
  rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, abs_le]
  constructor
  · linarith only [entropy_lower hr A, mul_nonneg (hr.trans hM) hr]
  · linarith only [mul_le_mul_of_nonneg_left ((Real.log_le_self hr).trans hM) hr,
      Real.exp_pos (-A), mul_nonneg hA hr]

/-- An integrable bound in moving coordinates for the entropy and entropy flux. -/
def entropyMajorant (M : ℝ) (z : Phase) : ℝ :=
  (2 + M) * M * (bracket z.2 ^ 2 * bracket z.1 ^ 2 * P z.1 z.2) +
    Real.exp (-bracket z.1) * (bracket z.2 * Real.exp (-bracket z.2))

/-- Integrability of the reference majorant is independent of the time. -/
theorem integrable_entropyMajorant (M : ℝ) :
    Integrable (entropyMajorant M) (volume.prod volume) := by
  have h₀ : Integrable (fun x : Vel => Real.exp (-bracket x)) := by
    simpa only [pow_zero, one_mul] using integrable_bracket_pow_exp 0
  have h₁ : Integrable (fun x : Vel => bracket x * Real.exp (-bracket x)) := by
    simpa only [pow_one] using integrable_bracket_pow_exp 1
  exact ((integrable_moving_weight 2).const_mul ((2 + M) * M)).add (h₀.mul_prod h₁)

private theorem bracket_entropy_le {R Y M : ℝ} (hR : 1 ≤ R) (hY : 1 ≤ Y) (hM : 0 ≤ M) :
    R * (Y + R + M) ≤ (2 + M) * (R ^ 2 * Y ^ 2) := by
  have hR₀ := zero_le_one.trans hR
  have hY₀ := zero_le_one.trans hY
  have hR₂ : R ≤ R ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hR₀ hR
  have hY₂ : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hY₀ hY
  have h₁ := mul_le_mul hR₂ hY₂ hY₀ (sq_nonneg R)
  have h₂ := le_mul_of_one_le_right (sq_nonneg R) (hY.trans hY₂)
  have h₃ := mul_le_mul_of_nonneg_right (hR₂.trans h₂) hM
  linarith only [h₁, h₂, h₃]

/-- From the upper envelope alone, control the entropy with an additional
factor of the velocity bracket. No lower estimate on r is needed. -/
theorem entropy_flux_le {r M : ℝ} {y v : Vel} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : r ≤ M * P y v) :
    bracket v * (r * |Real.log r|) ≤ entropyMajorant M (y,v) := by
  have hR := bracket_pos v
  have hY := bracket_pos y
  have hrM := h.trans (mul_le_of_le_one_right hM ((P_le_B y v).trans
    (B_le_one (one_le_bracket v))))
  have hb := abs_entropy_le hr hrM (add_nonneg hY.le hR.le)
  refine (mul_le_mul_of_nonneg_left hb hR.le).trans ?_
  rw [mul_add, ← mul_assoc, neg_add, Real.exp_add]
  have hp := P_pos y v
  have hq := bracket_entropy_le (one_le_bracket v) (one_le_bracket y) hM
  refine (add_le_add_left (mul_le_mul hq h hr (by positivity)) _).trans_eq ?_
  simp only [entropyMajorant]
  ring

/-- The moving spatial moment majorant on 0 ≤ s ≤ 1. -/
def momentMajorant (M : ℝ) (z : Phase) : ℝ :=
  5 * M * (bracket z.2 ^ 2 * bracket z.1 ^ 2 * P z.1 z.2)

/-- The quadratic majorant uses exactly the integrable moving weight. -/
theorem integrable_momentMajorant (M : ℝ) :
    Integrable (momentMajorant M) (volume.prod volume) :=
  (integrable_moving_weight 2).const_mul _

/-- An estimate uniform in the remaining time for the total quadratic moment. -/
theorem quadratic_le {r M s : ℝ} {x v : Vel} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : 0 ≤ r) (h : r ≤ M * P (x + s • v) v) :
    (bracket v ^ 2 + ‖x‖ ^ 2) * r ≤ momentMajorant M (x + s • v,v) := by
  have h₂ := pow_le_pow_left₀ hs.1 hs.2 2
  have hq := (moment_le_shear s x v).trans (mul_le_mul_of_nonneg_right
    (show 3 + 2 * s ^ 2 ≤ 5 by linarith only [h₂]) (by positivity))
  refine (mul_le_mul hq h hr (by positivity)).trans_eq ?_
  simp only [momentMajorant]
  ring

/-- Integration of a nonnegative quantity bounded by an integrable sheared
majorant. The upper bound is the fixed integral in moving coordinates. -/
theorem integral_le_of_sheared_majorant {s : ℝ} {F G : Phase → ℝ} (hm : Measurable F)
    (hG : Integrable G (volume.prod volume))
    (h : ∀ z, 0 ≤ F z ∧ F z ≤ G (z.1 + s • z.2, z.2)) :
    Integrable F (volume.prod volume) ∧
      (∫ z, F z ∂volume.prod volume) ≤ ∫ z, G z ∂volume.prod volume := by
  have hi := (measurePreserving_flight_shear s).integrable_comp_of_integrable hG
  have hF := hi.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_of_nonneg (h z).1).trans_le (h z).2)
  exact ⟨hF, (integral_mono hF hi (fun z => (h z).2)).trans_eq (integral_flight_shear s G)⟩

/-- Absolute entropy, including the flux weight, and the spatial moment are
controlled by time-independent integrals under a sheared profile bound. -/
theorem integral_bounds {s M : ℝ} {F : Phase → ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M) (hm : Measurable F)
    (h : ∀ z, 0 ≤ F z ∧ F z ≤ M * P (z.1 + s • z.2) z.2) :
    let E := fun z : Phase => F z * |Real.log (F z)|
    let X := fun z : Phase => ‖z.1‖ ^ 2 * F z
    let R := fun z : Phase => bracket z.2 * E z
    Integrable E (volume.prod volume) ∧ Integrable X (volume.prod volume) ∧
      Integrable R (volume.prod volume) ∧
      (∫ z, E z ∂volume.prod volume) ≤ ∫ z, entropyMajorant M z ∂volume.prod volume ∧
      (∫ z, X z ∂volume.prod volume) ≤ ∫ z, momentMajorant M z ∂volume.prod volume ∧
      (∫ z, R z ∂volume.prod volume) ≤ ∫ z, entropyMajorant M z ∂volume.prod volume := by
  intro E X R
  have hE : Measurable E := hm.mul (continuous_abs.measurable.comp (Real.measurable_log.comp hm))
  have hX : Measurable X := (measurable_fst.norm.pow_const 2).mul hm
  have hR : Measurable R := (continuous_bracket.measurable.comp measurable_snd).mul hE
  have he (z : Phase) : 0 ≤ E z := mul_nonneg (h z).1 (abs_nonneg _)
  have hr (z : Phase) : R z ≤ entropyMajorant M (z.1 + s • z.2, z.2) :=
    entropy_flux_le (h z).1 hM (h z).2
  have iE := integral_le_of_sheared_majorant hE (integrable_entropyMajorant M)
    (s := s) fun z => ⟨he z, (le_mul_of_one_le_left (he z) (one_le_bracket z.2)).trans (hr z)⟩
  have iX := integral_le_of_sheared_majorant hX (integrable_momentMajorant M)
    (s := s) fun z => ⟨mul_nonneg (sq_nonneg _) (h z).1,
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (h z).1).trans
        (quadratic_le hs (h z).1 (h z).2)⟩
  have iR := integral_le_of_sheared_majorant hR (integrable_entropyMajorant M)
    (s := s) fun z => ⟨mul_nonneg (bracket_pos _).le (he z), hr z⟩
  exact ⟨iE.1, iX.1, iR.1, iE.2, iX.2, iR.2⟩

/-- All integral assumptions on (1.2), including the entropy flux. -/
theorem initial_integrals {ε : ℝ} (hε : 0 < ε) :
    let F := fun z : Phase => datum ε z.1 z.2
    Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2 + ‖z.1‖ ^ 2) * F z) (volume.prod volume) ∧
    Integrable (fun z : Phase => F z * |Real.log (F z)|) (volume.prod volume) ∧
    Integrable (fun z : Phase => bracket z.2 * (F z * |Real.log (F z)|))
      (volume.prod volume) := by
  intro F
  have hm : Measurable F := by unfold F datum P B Phi D L bracket; fun_prop
  have h := integral_bounds (s := 1) ⟨zero_le_one, le_rfl⟩ hε.le hm fun z =>
    ⟨(datum_pos hε _ _).le, by simp only [F, datum, one_smul, le_refl]⟩
  exact ⟨by simpa only [bracket_sq] using initial_moments_integrable ε, h.1, h.2.2.1⟩

/-- Theorem 1, uniform entropy flux and quadratic spatial moment from (1.3). -/
theorem ProfileBound.integrals {ε C : ℝ} {f : Gas} (hf : ProfileBound ε C f)
    (hε : 0 < ε) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hm : Measurable (fun z : Phase => f t z.1 z.2))
    (hn : ∀ x v, 0 ≤ f t x v) :
    let M := (1 + C * ε) * ε
    let E := fun z : Phase => f t z.1 z.2 * |Real.log (f t z.1 z.2)|
    let X := fun z : Phase => ‖z.1‖ ^ 2 * f t z.1 z.2
    let R := fun z : Phase => bracket z.2 * E z
    Integrable E (volume.prod volume) ∧ Integrable X (volume.prod volume) ∧
      Integrable R (volume.prod volume) ∧
      (∫ z, E z ∂volume.prod volume) ≤ ∫ z, entropyMajorant M z ∂volume.prod volume ∧
      (∫ z, X z ∂volume.prod volume) ≤ ∫ z, momentMajorant M z ∂volume.prod volume ∧
      (∫ z, R z ∂volume.prod volume) ≤ ∫ z, entropyMajorant M z ∂volume.prod volume := by
  intro M
  have hC := hf.const_nonneg hε
  have hM : 0 ≤ M := by unfold M; positivity
  exact integral_bounds (s := 1 - t) ⟨(sub_pos.mpr ht.2).le, sub_le_self _ ht.1⟩ hM hm
    fun z => ⟨hn _ _, (hf.le_free hε ht _ _).trans_eq (mul_assoc _ _ _).symm⟩

/-- Theorem 1, §4.1, the uniform absolute entropy and second spatial moment. -/
theorem Controlled.entropyMomentBound {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) : EntropyMomentBound (physical ε g) := by
  let M := (1 + 3 * C 0 * ε) * ε
  refine ⟨max (∫ z, entropyMajorant M z ∂volume.prod volume)
    (∫ z, momentMajorant M z ∂volume.prod volume), ?_⟩
  intro t ht
  obtain ⟨he, hx, _, hE, hX, _⟩ := hg.profile.integrals hg.pos ht
    (hg.smooth_physical ht).continuous.measurable (fun x v => (hg.positive ht x v).le)
  exact ⟨he, hx, hE.trans (le_max_left _ _), hX.trans (le_max_right _ _)⟩

end Landau
