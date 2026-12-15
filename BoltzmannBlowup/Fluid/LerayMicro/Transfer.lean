module

public import BoltzmannBlowup.Fluid.LerayMicro.Dispersion
public import BoltzmannBlowup.Fluid.LerayMicro.Tail

/-!
# Transporting the concentrated component

In Remark 4 (`sec:conclude`), the relative change of velocity during
a free flight is zero. Apply the envelope at the arrival point and
the concentration weight at the departure point. The only term
outside the short-flight error and the excess then contains the
product of the local densities with an explicit ε² factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {W : Vel → ℝ} {H : Gas} {U A B C ε s τ : ℝ}

/-- Pointwise comparison of the concentrated energy with a flight
error, a transported excess, and the weighted density product. -/
theorem high_flight (hτ : 0 < τ) (ε s : ℝ) (H : Gas) (p : ST × Vel)
    (hB : 0 ≤ B) (hv : W p.2 ≤ B) :
    high ε τ H p ≤ 2 * change ε s H p ^ 2 +
      2 * (excess W H (move ε s p) + (ε^2/τ*B) * interaction ε s H p) := by
  let q := move ε s p
  let a := fraction ε τ H p.1
  obtain ⟨ha,ha',hb⟩ := fraction_bounds hτ ε H p.1
  have he : a * (density H q.1 * W q.2) ≤ (ε^2/τ*B) * interaction ε s H p := by
    calc
      a * (density H q.1 * W q.2) ≤ a * (density H q.1 * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (density_nonneg ..)) ha
      _ ≤ ε^2 * density H p.1 / τ * (density H q.1 * B) :=
        mul_le_mul_of_nonneg_right hb (mul_nonneg (density_nonneg ..) hB)
      _ = _ := by unfold interaction q; ring
  have hj : a * field H q ^ 2 ≤ excess W H q + (ε^2/τ*B) * interaction ε s H p := by
    refine (mul_le_mul_of_nonneg_left (envelope W H q) ha).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (excess_nonneg ..) ha') he
  have hk : change ε s H p = field H q - field H p := rfl
  have ht : field H p ^ 2 ≤ 2 * change ε s H p ^ 2 + 2 * field H q ^ 2 := by
    rw [hk]
    nlinarith only [sq_nonneg (field H p - 2 * field H q)]
  have hd : a * change ε s H p ^ 2 ≤ change ε s H p ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) ha'
  change a * field H p ^ 2 ≤ 2 * change ε s H p ^ 2 +
    2 * (excess W H q + (ε^2/τ*B) * interaction ε s H p)
  linarith only [show a * field H p ^ 2 ≤ a * _ from mul_le_mul_of_nonneg_left ht ha,hd,hj]

/-- The estimate on a phase box, with all integrals finite. -/
theorem Control.high_flight_integral (h : Control C H) (hw : Profile W)
    (hU : 0 ≤ U) (hτ : 0 < τ) (he : ε ∈ Icc 0 1) (hs : s ∈ Ioc 0 1)
    (hB : 0 ≤ B) (hv : ∀ v ∈ closedBall (0:Vel) A, W v ≤ B) :
    (∫ p, high ε τ H p ∂phaseBox U A) ≤
      2 * (∫ p, change ε s H p ^ 2 ∂phaseBox U A) +
      2 * ((∫ p, excess W H p ∂full (U+1)) + (ε^2/τ*B) * (U*C * ((s^3)⁻¹*C))) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hm := move_full he hs'
    (h.excess_int (add_nonneg hU zero_le_one) hw.continuous.measurable hw.nonneg)
    (excess_nonneg W H) A
  have hd := h.dispersion hU hs.1 ε
  have hp : (∫ p, interaction ε s H p ∂phaseBox U A) ≤ U*C * ((s^3)⁻¹*C) :=
    (integral_mono_measure (phaseBox_le U A) (ae_of_all _ (interaction_nonneg ε s H)) hd.1).trans hd.2
  have hi := (h.high_int hτ ε hU).mono_measure (phaseBox_le U A)
  have hc := (h.change_int hU he hs' A).const_mul 2
  have hx := (hd.1.mono_measure (phaseBox_le U A)).const_mul (ε^2/τ*B)
  have ht := (hm.1.add hx).const_mul 2
  refine (integral_mono_ae hi (hc.add ht) ?_).trans ?_
  · have hb : ∀ᵐ p ∂phaseBox U A, p.2 ∈ closedBall (0:Vel) A :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)
    filter_upwards [hb] with p hh
    exact high_flight hτ ε s H p hB (hv _ hh)
  · rw [integral_add' hc ht,integral_const_mul,integral_const_mul,integral_add' hm.1 hx,
      integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hm.2
      (mul_le_mul_of_nonneg_left hp (by positivity))) zero_le_two)

/-- Size of the high component on the original cylinder in terms of four
errors from the flight, the excess, dispersion, and the velocity tail. -/
theorem Control.concentrated (h : Control C H) (hw : Profile W)
    (hU : 0 ≤ U) (hτ : 0 < τ) (he : ε ∈ Icc 0 1) (hs : s ∈ Ioc 0 1)
    {R η : ℝ} (hA : R ≤ A) (hB : 0 ≤ B) (hv : ∀ v ∈ closedBall (0:Vel) A, W v ≤ B)
    (hc : (∫ p, change ε s H p ^ 2 ∂phaseBox U A) ≤ η)
    (hx : (∫ p, excess W H p ∂full (U+1)) ≤ 3*η)
    (hd : (ε^2/τ*B) * (U*C * ((s^3)⁻¹*C)) ≤ η)
    (ht : U*C * (∫ v, outside W A v) ≤ η) :
    (∫ p, high ε τ H p ∂cylinder U R) ≤ 14*η := by
  have h₁ := h.high_tail hw hU hτ hA ε
  have h₂ := h.high_flight_integral hw hU hτ he hs hB hv
  linarith only [h₁,h₂,hc,hx,hd,ht]

end BoltzmannBlowup.Fluid.LerayMicro
