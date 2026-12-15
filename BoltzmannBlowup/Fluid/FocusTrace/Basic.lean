module

public import BoltzmannBlowup.Fluid.Pulse.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Velocity moments at the focusing point

For the packets of `eq:pulse`, the speed is comparable to r^(-1-κ) and
the mass on an active shell to r^d. Each power j of the speed adds
(1+κ)j to the growth exponent. We record the extended integral at
the focus separately from the real-valued moments before the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

open Pulse

/-- Integrand of the j-th absolute velocity moment. -/
def weighted (j : ℕ) (F : Gas) (t : ℝ) (x v : Vel) := ‖v‖ ^ j * F t x v

/-- Absolute velocity moment at the spatial origin. -/
def moment (j : ℕ) (F : Gas) (t : ℝ) := ∫ v, weighted j F t 0 v

/-- The real zeroth moment is the density. -/
theorem moment_zero (F : Gas) (t : ℝ) : moment 0 F t = rho F t 0 := by
  simp only [moment, weighted, pow_zero, one_mul, rho, mass]

/-- Divergence at a single position and time, expressed by a nonnegative
extended integral so it cannot be confused with the real-valued convention. -/
def Infinite (T : ℝ) (j : ℕ) (F : Gas) : Prop :=
  (∫⁻ v, ENNReal.ofReal (weighted j F T 0 v)) = ⊤

/-- The order of the dyadic amplitude of a moment. -/
def growth (d : ℝ) (j : ℕ) : ℝ := (1+κ) * j - d

/-- The time exponent obtained by eliminating the dyadic radius. -/
def exponent (b : Bool) (j : ℕ) : ℝ := growth (densityPower b) j / α

/-- A positive two-sided power law in the remaining physical time. -/
def Law (T p : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < p ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t)^(-p) ≤ f t ∧ f t ≤ C * (T-t)^(-p)

/-- The integrability and divergence properties common to both constructions,
independent of the rates at which their moments grow. -/
structure Slices (T : ℝ) (b : Bool) (F : Gas) : Prop where
  /-- Moment integrability up to T, except possibly at the focusing point. -/
  finite : ∀ t ∈ Icc 0 T, ∀ x, t ≠ T ∨ x ≠ 0 → ∀ j ≤ 1, Integrable (weighted j F t x)
  /-- Every natural moment of positive growth order is infinite at the focus. -/
  terminal : ∀ j, 0 < growth (densityPower b) j → Infinite T j F

/-- The moment estimates retained through the nonlinear perturbation. -/
structure Observed (T : ℝ) (b : Bool) (F : Gas) : Prop where
  /-- Moment integrability up to T, except possibly at the focusing point. -/
  finite : ∀ t ∈ Icc 0 T, ∀ x, t ≠ T ∨ x ≠ 0 → ∀ j ≤ 1, Integrable (weighted j F t x)
  /-- Every natural moment of positive growth order is infinite at the focus. -/
  terminal : ∀ j, 0 < growth (densityPower b) j → Infinite T j F
  /-- Two-sided rates for the diverging moments of orders zero and one. -/
  rates : ∀ j ≤ 1, 0 < growth (densityPower b) j → Law T (exponent b j) (moment j F)

/-- Retain the exceptional velocity slices without specifying the rates. -/
theorem Observed.slices {T : ℝ} {b : Bool} {F : Gas} (h : Observed T b F) :
    Slices T b F := ⟨h.finite,h.terminal⟩

/-- The corresponding properties of the full gas in Theorem 1(iv), with
the growth of the loss at zero velocity and the normalization in the
bounded branch. -/
structure Result (T : ℝ) (b : Bool) (F : Gas) : Prop extends Observed T b F where
  /-- The time derivative at zero diverges at the same rate as the density. -/
  derivative : b = false → Law T (exponent false 0) (fun t => -deriv (fun s => F s 0 0) t)
  /-- The bounded branch has unit density even at T, x = 0. -/
  normalized : b = true → Integrable (F T 0) ∧ rho F T 0 = 1

variable {p T c : ℝ} {b : Bool} {j : ℕ} {H F : Gas} {f g : ℝ → ℝ}

/-- The singularity at the focus prevents integrability in velocity. -/
theorem Infinite.not_integrable (h : Infinite T j F) : ¬ Integrable (weighted j F T 0) := by
  intro hi
  exact (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hi.hasFiniteIntegral).ne h

/-- A fixed positive fraction of a nonintegrable slice still has infinite moment. -/
theorem Infinite.of_dominates (h : Infinite T j H) (hc : 0 < c)
    (hle : ∀ v, c * H T 0 v ≤ F T 0 v) : Infinite T j F := by
  have hn := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hh := (ENNReal.mul_eq_top (a := ENNReal.ofReal c)).mpr (Or.inl ⟨hn, h⟩)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  apply top_le_iff.mp
  refine hh.ge.trans (lintegral_mono fun v => ?_)
  rw [← ENNReal.ofReal_mul hc.le, weighted, weighted, mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle v) (by positivity))

private theorem power_top (T : ℝ) (hp : 0 < p) :
    Tendsto (fun t => (T-t)^(-p)) (𝓝[<] T) atTop := by
  have ht : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hs : Continuous (fun t => T-t) := by fun_prop
      simpa only [sub_self] using (hs.tendsto T).mono_left
        (nhdsWithin_le_nhds (s := Iio T))
    filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  exact (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp)).comp ht

/-- A two-sided law of positive order implies divergence to infinity. -/
theorem Law.tendsto (h : Law T p f) : Tendsto f (𝓝[<] T) atTop := by
  obtain ⟨hp,c,hc,_,_,hh⟩ := h
  exact tendsto_atTop_mono' _ (hh.mono fun _ h => h.1) ((power_top T hp).const_mul_atTop hc)

/-- Positive multiplicative comparisons with bounded additive errors preserve
the exponent. -/
theorem Law.transfer (h : Law T p f) {a A D : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hle : ∀ᶠ t in 𝓝[<] T, a * f t - D ≤ g t ∧ g t ≤ A * f t + D) :
    Law T p g := by
  obtain ⟨hp,c,hc,C,hC,hf⟩ := h
  have hu := power_top T hp
  have hv := hu.const_mul_atTop (by positivity : 0 < a*c/2)
  refine ⟨hp,a*c/2,by positivity,A*C+1,by positivity,?_⟩
  filter_upwards [hle,hf,hu.eventually (eventually_ge_atTop D),
    hv.eventually (eventually_ge_atTop D)] with t hg hh h₁ h₂
  constructor
  · linarith only [hg.1,h₂,mul_le_mul_of_nonneg_left hh.1 ha.le]
  · linarith only [hg.2,h₁,mul_le_mul_of_nonneg_left hh.2 hA.le]

end BoltzmannBlowup.Fluid.FocusTrace
