module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Sums
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Local

/-!
# The four smallness estimates for finite and infinite Gaussian pulses

Equation `eq:data` with both choices of density exponent. The pointwise
bounds stabilize locally in velocity, and Fatou's lemma applies to the
two weighted integrals. Each resulting tolerance is independent of the
upper cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

/-- Keep the two half tolerances separately for passage to the limit.
The velocity moment of the value is uniform in all real times. -/
structure Estimate (ε T δ η : ℝ) (b : Bool) (H : Gas) : Prop extends
    PhasePulse.Data ε T δ η b H where
  /-- Value part of the total weighted norm. -/
  value_half : ∀ t, phaseNorm 2 (H t) ≤ δ/2
  /-- Phase gradient part of the total weighted norm. -/
  gradient_half : ∀ t ∈ Icc 0 T, phaseNorm (7/4) (PhasePulse.gradient H t) ≤ δ/2

variable {b : Bool}

private theorem limits (hN : Valid S N) (hε : 0 < ε) (hδ : 0 < δ)
    (h : ∀ J, Estimate ε T δ η b (segment ε T S d N J)) :
    Estimate ε T δ η b (series ε T S d N) := by
  have hs := hN.series_smooth hε T d
  have hu (t : ℝ) := phase_limit (F := fun J => segment ε T S d N J t)
    (fun J => ⟨(h J).second t,(h J).value_half t⟩) (hs t).continuous (fun x v => by
      filter_upwards [eventually_segment hε T S d N ‖v‖] with J hJ
      exact hJ t x v le_rfl)
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) := phase_limit
    (F := fun J => PhasePulse.gradient (segment ε T S d N J) t)
    (fun J => ⟨((h J).moment t ht).1,(h J).gradient_half t ht⟩)
    (PhasePulse.gradient_continuous (hs t)) (eventually_segment_gradient hε T S d N t)
  refine ⟨⟨⟨?_,fun t ht => ⟨(hg t ht).1,(hg t ht).2.trans (half_le_self hδ.le)⟩⟩,
    hs,?_,?_,fun t => (hu t).1,?_⟩,fun t => (hu t).2,fun t ht => (hg t ht).2⟩
  · intro t ht x v
    obtain ⟨J,hJ⟩ := (eventually_segment_gradient hε T S d N t x v).exists
    exact hJ.symm.trans_le ((h J).pointwise t ht x v)
  · intro t x v
    obtain ⟨J,hJ⟩ := (eventually_segment hε T S d N ‖v‖).exists
    rw [← hJ t x v le_rfl]
    exact (h J).value t x v
  · intro hb t x v
    obtain ⟨J,hJ⟩ := (eventually_segment hε T S d N ‖v‖).exists
    rw [← hJ t x v le_rfl]
    exact (h J).improved hb t x v
  · intro t ht
    exact (add_le_add (hu t).2 (hg t ht).2).trans_eq (add_halves _)

/-- The four exponents needed for the unmodified Gaussian packets. -/
theorem exponents (b : Bool) :
    relative (0-exponent b) decayP < 0 ∧ relative (1-exponent b) decayQ < 0 ∧
    weighted (0-exponent b) 2 < 0 ∧ weighted (1-exponent b) (7/4) < 0 := by
  cases b <;> norm_num [relative,weighted,speedPower,exponent,β,decayP,decayQ]

/-- The exact upper endpoint is 1/130 for the bounded alternative. -/
theorem improved_iff (η : ℝ) :
    relative (0-exponent true) (3+η) < 0 ↔ η < 1/130 := by
  simp only [relative,speedPower,exponent,ite_true]
  constructor <;> intro h <;> linarith only [h]

private theorem extension (hε : 0 < ε) (hη : 0 < η) (hη' : η < 1/130)
    (hδ : 0 < δ) (hf : Profile ε T (0-exponent b) univ
      (shell ε T S (exponent b))) :
    ∀ᶠ N in atTop, b = true → ∀ J t x v,
      |segment ε T S (exponent b) N J t x v| ≤ δ * narrow ε T (3+η) t x v := by
  cases b with
  | false => exact .of_forall fun _ h => Bool.false_ne_true h |>.elim
  | true =>
    filter_upwards [hf.narrow_sum hε (by positivity : 0 ≤ 3+η) ((improved_iff η).mpr hη') hδ]
      with N hn _ J t x v
    rw [segment_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hn J t (mem_univ _) x v)

/-- Pass from the zeroth and first profile estimates to the full
series and every finite segment, with both weighted norms small. -/
theorem of_profiles (hε : 0 < ε) (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ)
    (hf : Profile ε T (0-exponent b) univ (shell ε T S (exponent b)))
    (hg : Profile ε T (1-exponent b) (Icc 0 T)
      (fun n => PhasePulse.derivative (shell ε T S (exponent b) n))) :
    ∀ᶠ N in atTop, Estimate ε T δ η b (series ε T S (exponent b) N) ∧
      ∀ J, Estimate ε T δ η b (segment ε T S (exponent b) N J) := by
  obtain ⟨hp,hq,h₂,h₇⟩ := exponents b
  filter_upwards [eventually_valid S,extension hε hη hη' hδ hf,
    hf.narrow_sum hε (by norm_num [decayP]) hp hδ,
    hg.narrow_sum hε (by norm_num [decayQ]) hq hδ,
    hf.moment_sum hε (by norm_num) h₂ (half_pos hδ),
    hg.moment_sum hε (by norm_num) h₇ (half_pos hδ)] with N hn hi hP hQ hF hG
  suffices hc : ∀ J, Estimate ε T δ η b (segment ε T S (exponent b) N J) from
    ⟨limits hn hε hδ hc,hc⟩
  intro J
  have hs := hn.segment_smooth ε T (exponent b) J
  have hu (t : ℝ) := hF J t (mem_univ _) _ (hs t).continuous (fun x v => by
    rw [segment_apply]
    exact Finset.abs_sum_le_sum_abs _ _)
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) := hG J t ht _
    (PhasePulse.gradient_continuous (hs t)) (hn.segment_gradient ε T (exponent b) J t)
  refine ⟨⟨⟨?_,fun t ht => ⟨(hw t ht).1,(hw t ht).2.trans (half_le_self hδ.le)⟩⟩,
    hs,?_,fun hb => hi hb J,fun t => (hu t).1,?_⟩,fun t => (hu t).2,fun t ht => (hw t ht).2⟩
  · intro t ht x v
    exact (le_abs_self _).trans ((hn.segment_gradient ..).trans (hQ J t ht x v))
  · intro t x v
    rw [segment_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hP J t (mem_univ _) x v)
  · intro t ht
    exact (add_le_add (hu t).2 (hw t ht).2).trans_eq (add_halves _)

end Data

end BoltzmannBlowup.Fluid.GaussianPulse
