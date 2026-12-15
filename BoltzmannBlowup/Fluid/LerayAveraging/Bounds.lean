module

public import BoltzmannBlowup.Fluid.LerayAveraging.Basic

/-!
# Squared bounds for velocity moments

In the averaging step of Remark 4 (`sec:conclude`), the shift of a
velocity moment is tested against a function bounded in L². We use
Cauchy–Schwarz both for such pairings and to discard the tail of a
velocity test. All estimates are for measurable representatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} {ρ : Measure Y} {f g : X → ℝ} {A B : ℝ}

/-- Restricting the measure can only improve a square bound. -/
theorem reduce (hf : SquareBound μ f A) (h : ν ≤ μ) : SquareBound ν f A := by
  exact ⟨hf.meas, hf.int.mono_measure h,
    (integral_mono_measure h (.of_forall fun _ => sq_nonneg _) hf.int).trans hf.le⟩

/-- Change the representative on a null set, preserving measurability. -/
theorem replace (hf : SquareBound μ f A) (hg : Measurable g) (he : g =ᵐ[μ] f) :
    SquareBound μ g A :=
  .of_le hg hf.int (he.mono fun _ h => by rw [h]) hf.le

/-- Multiplying by a bounded weight. -/
theorem weighted (hf : SquareBound μ f A) (hg : Measurable g) (hb : ∀ x, |g x| ≤ B) :
    SquareBound μ (fun x => g x * f x) (B ^ 2 * A) := by
  refine .of_le (hg.mul hf.meas) (hf.scale B).int (.of_forall fun x => ?_) (hf.scale B).le
  rw [mul_pow, mul_pow, ← sq_abs (g x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb x) _) (sq_nonneg _)

/-- The constant function one on a finite measure space. -/
theorem one_bound (μ : Measure X) [IsFiniteMeasure μ] :
    SquareBound μ (fun _ => 1) (μ.real univ) :=
  ⟨measurable_const, integrable_const _, by simp⟩

/-- Regard a field as independent of a finite-measure variable. -/
theorem lift [SFinite μ] (hf : SquareBound μ f A) (ρ : Measure Y) [IsFiniteMeasure ρ] :
    SquareBound (μ.prod ρ) (fun p : X × Y => f p.1) (A * ρ.real univ) := by
  simpa only [mul_one] using hf.tensor (one_bound ρ)

/-- Cauchy–Schwarz with arbitrary positive first bound. -/
theorem cauchy (hA : 0 < A) (hf : SquareBound μ f A) (hg : SquareBound μ g B) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ A * B := by
  let r := ∫ x, f x * g x ∂μ
  have h := (hf.scale r).pair (hg.scale A)
  simp_rw [show ∀ x, r * f x * (A * g x) = r * A * (f x * g x) from fun _ => by ring,
    integral_const_mul] at h
  change 2 * (r * A * r) ≤ _ at h
  change r ^ 2 ≤ _
  exact le_of_mul_le_mul_left (by linarith only [h]) hA

/-- A small squared bound and a common L² bound give a small pairing. -/
theorem small_pair {δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hf : SquareBound μ f A)
    (hg : SquareBound μ g (δ ^ 2 / A)) : (∫ x, f x * g x ∂μ) ≤ δ := by
  have h := cauchy hA hf hg
  rw [mul_div_cancel₀ _ hA.ne'] at h
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans (abs_of_pos hδ).le)

/-- Integrating against a velocity test of arbitrary norm. -/
theorem project_bound [SFinite μ] [SFinite ρ] {u : Y → ℝ} {H : X × Y → ℝ}
    (hA : 0 < A) (hu : SquareBound ρ u A) (hh : SquareBound (μ.prod ρ) H B) :
    SquareBound μ (fun x => ∫ y, u y * H (x, y) ∂ρ) (A * B) := by
  have hm : StronglyMeasurable (fun p : X × Y => u p.2 * H p) :=
    ((hu.meas.comp measurable_snd).mul hh.meas).stronglyMeasurable
  refine .of_le hm.integral_prod_right'.measurable
    (hh.int.integral_prod_left.const_mul A) ?_ ?_
  · filter_upwards [hh.int.prod_right_ae] with x hx
    exact cauchy hA hu (.of_int (hh.meas.comp (show Measurable (fun y => (x, y))
      by fun_prop)) hx)
  · rw [integral_const_mul, ← integral_prod _ hh.int]
    exact mul_le_mul_of_nonneg_left hh.le hA.le

end BoltzmannBlowup.Fluid.LerayAveraging
