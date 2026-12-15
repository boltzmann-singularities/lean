module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Power
public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Critical
public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Continuous

/-!
# Complete time law of the central moments

For the parameters of `eq:pulse`, the two changes of behaviour in
the real order m occur at nonintegral m. The first natural moment
governed by the physical Gaussian window is the forty-sixth.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

/-- Time laws and the exact velocity integrability criterion for one
real moment. The two critical cases are logarithmic. -/
structure OrderLaw (T d m : ℝ) (H : Gas) : Prop where
  /-- The moment exists on the pre-focus interval. -/
  finite : ∀ t ∈ Ico 0 T, Integrable (weighted m H t)
  /-- A convergent moment has a finite and positive limit. -/
  bounded : growth d m < 0 → Integrable (weighted m H T) ∧
    Tendsto (moment m H) (𝓝[<] T) (𝓝 (moment m H T)) ∧ 0 < moment m H T
  /-- At and above the threshold the terminal velocity integral is infinite. -/
  terminal : 0 ≤ growth d m → (∫⁻ v, ENNReal.ofReal (weighted m H T v)) = ⊤
  /-- Rate away from the two logarithmic orders. -/
  powers : 0 < growth d m → growth d m ≠ axialPower*24 →
    FocusTrace.Law T (timePower d m) (moment m H)
  /-- The first critical order. -/
  first : growth d m = 0 → LogLaw T 0 (moment m H)
  /-- The second critical order. -/
  second : growth d m = axialPower*24 → LogLaw T 24 (moment m H)

/-- A single cutoff suffices for the entire real moment scale. -/
theorem order_law (hN : Tail.Controls S d N) (hε : 0 < ε) (T : ℝ) (hm : 0 ≤ m) :
    OrderLaw T d m (series ε T S d N) := by
  obtain ⟨h₁,h₂⟩ := logarithms hN hε hm T
  refine ⟨fun _ ht => (finite hN hε hm ht.2).1,?_,fun hg => infinite hN hε hm hg T,
    power_law hN hε hm T,h₁,h₂⟩
  intro hg
  obtain ⟨hi,hc,hp⟩ := continuous_limit hN hε hm hg T
  exact ⟨hi T,(hc.tendsto T).mono_left nhdsWithin_le_nhds,hp⟩

/-- Growth is positive at every positive natural order and also at
order zero in the concentrating branch. -/
theorem growth_nat (b : Bool) (j : ℕ) :
    0 < growth (exponent b) j ↔ 0 < j ∨ b = false := by
  cases j with
  | zero => cases b <;> norm_num [growth,exponent]
  | succ j =>
    refine iff_of_true ?_ (Or.inl (Nat.succ_pos _))
    rw [growth,Nat.cast_succ]
    have hx := exponent_upper b
    norm_num [velocityPower,speedPower] at *
    linarith only [hx,Nat.cast_nonneg (α := ℝ) j]

/-- No natural order is logarithmic at the upper transition. -/
theorem transition (b : Bool) (j : ℕ) :
    (j ≤ 45 → growth (exponent b) j < axialPower * 24) ∧
    (45 < j → axialPower * 24 < growth (exponent b) j) := by
  norm_num [growth,velocityPower,speedPower,axialPower_eq]
  constructor
  · intro hj
    have hu : (j:ℝ) ≤ 45 := by exact_mod_cast hj
    linarith only [hu,exponent_lower b]
  · intro hj
    have hl : (46:ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith only [hl,exponent_upper b]

/-- The piecewise natural-order exponent, written without a comparison
of real powers. -/
def naturalPower (b : Bool) (j : ℕ) : ℝ :=
  if j ≤ 45 then growth (exponent b) j / axialPower
  else 24 + residual (growth (exponent b) j) / velocityPower

/-- Evaluation at natural orders. -/
theorem timePower_nat (b : Bool) (j : ℕ) :
    timePower (exponent b) j = naturalPower b j := by
  by_cases h : j ≤ 45
  · rw [naturalPower,ite_eq_left h,timePower,ite_eq_left ((transition b j).1 h)]
  · rw [naturalPower,ite_eq_right h,timePower,
      ite_eq_right ((transition b j).2 (lt_of_not_ge h)).not_gt]

/-- Two-sided laws at natural orders, with no omitted critical cases. -/
theorem OrderLaw.natural {H : Gas} {b : Bool} {j : ℕ}
    (h : OrderLaw T (exponent b) j H) (hj : 0 < j ∨ b = false) :
    FocusTrace.Law T (naturalPower b j) (FocusTrace.moment j H) := by
  rw [← moment_nat,← timePower_nat]
  apply h.powers ((growth_nat b j).mpr hj)
  rcases le_or_gt j 45 with hl | hu
  · exact ((transition b j).1 hl).ne
  · exact ((transition b j).2 hu).ne'

/-- Explicit physical exponents of the density and first absolute moments. -/
theorem low_orders :
    naturalPower false 0 = 3/1484 ∧ naturalPower false 1 = 783/1484 ∧
    naturalPower true 1 = 387/742 := by
  norm_num [naturalPower,growth,velocityPower,speedPower,exponent,axialPower_eq]

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
