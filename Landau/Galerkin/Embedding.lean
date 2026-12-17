module

public import Landau.Galerkin.Cube
public import Landau.Galerkin.HitBounds
public import Landau.Galerkin.Energy
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Sobolev estimates on a closed phase cube

For the compactness step of §3.1, one derivative per chart coordinate
suffices to control pointwise values by the integrated energy. We first
bound the variation of a squared word on a unit interval. We then
successively average the six coordinates using Tonelli's theorem. No
periodicity or boundary conditions on the smooth field are needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Interval

namespace Landau.Galerkin.Cube
open Bernstein (Index indexOf index_le mixed_smooth mixed_cons prepend)

variable (c : Cube) {u : Phase → ℝ} {m n : ℕ}

/-- Averaging the fundamental theorem of calculus on a unit interval. -/
theorem line_estimate {a x A : ℝ} {f df e : ℝ → ℝ} (hx : x ∈ Icc a (a + 1))
    (hf : ∀ t, HasDerivAt f (df t) t) (hd : Continuous df) (he : Continuous e)
    (h₀ : ∀ t, f t ≤ e t) (h₁ : ∀ t, |df t| ≤ A * e t) :
    f x ≤ (1 + A) * ∫ t in Icc a (a + 1), e t := by
  have hi : IntegrableOn e (Icc a (a + 1)) := he.integrableOn_Icc
  have hm (t : ℝ) (ht : t ∈ Icc a (a + 1)) :
      f x ≤ e t + A * ∫ r in Icc a (a + 1), e r := by
    have h : f x - f t ≤ A * ∫ r in Icc a (a + 1), e r := calc
      _ ≤ ‖f x - f t‖ := Real.le_norm_self _
      _ ≤ ∫ r in Ι t x, ‖df r‖ := by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := df)
          (fun y _ => hf y) (hd.intervalIntegrable t x)]
        exact intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ r in Icc a (a + 1), ‖df r‖ :=
        setIntegral_mono_set hd.norm.integrableOn_Icc (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ hr => uIcc_subset_Icc ht hx (uIoc_subset_uIcc hr))
      _ ≤ ∫ r in Icc a (a + 1), A * e r :=
        setIntegral_mono_on hd.norm.integrableOn_Icc (hi.const_mul A) measurableSet_Icc
          (fun r _ => h₁ r)
      _ = _ := integral_const_mul _ _
    linarith [h₀ t]
  have hc (k : ℝ) : IntegrableOn (fun _ => k) (Icc a (a + 1)) :=
    continuous_const.integrableOn_Icc
  have h := setIntegral_mono_on (hc _) (hi.add (hc _)) measurableSet_Icc hm
  rw [integral_add' hi (hc _), setIntegral_const, setIntegral_const, Real.volume_real_Icc,
    add_sub_cancel_left, max_eq_left zero_le_one, one_smul, one_smul] at h
  rwa [add_mul, one_mul]

/-- Direction in phase space of a unit displacement in a chart coordinate. -/
def axis (i : Direction) : Phase := c.chart.symm (Pi.single i 1)

/-- Cost of estimating derivatives along the chosen axis by coordinate derivatives. -/
def axisCost (i : Direction) : ℝ := 2 * ∑ d, |phaseCoord (c.axis i) d|

/-- Nonnegativity of the coordinate cost. -/
theorem axisCost_nonneg (i : Direction) : 0 ≤ c.axisCost i := by
  unfold axisCost
  positivity

/-- Vary just one chart coordinate with the others held fixed. -/
def line (y : Direction → ℝ) (i : Direction) (t : ℝ) : Phase :=
  c.chart.symm (update y i t)

/-- A chart coordinate line has constant velocity. -/
theorem line_deriv (y : Direction → ℝ) (i : Direction) (t : ℝ) :
    HasDerivAt (c.line y i) (c.axis i) t := by
  have h : HasDerivAt (fun r : ℝ => update y i r) (Pi.single i 1) t := by
    have ha : (fun r : ℝ => update y i r) =
        fun r : ℝ => update y i 0 + r • Pi.single i 1 := by
      funext r j
      by_cases he : j = i
      · subst j
        simp
      · simp [he]
    rw [ha]
    simpa using ((hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ))).const_add (update y i 0)
  exact c.chart.symm.hasFDerivAt.comp_hasDerivAt t h

/-- Continuity of the pointwise energy for a smooth field. -/
theorem continuous_energy (m : ℕ) (hu : ContDiff ℝ ∞ u) : Continuous (energy m u) :=
  continuous_finsetSum _ (fun i _ => (mixed_smooth i.2 1 hu).continuous.pow 2)

/-- The derivative of the square of a word loses only one order of energy. -/
theorem square_deriv_le (hu : ContDiff ℝ ∞ u) (hn : n ≤ m) (I : Word n) (i : Direction)
    (x : Phase) :
    |2 * mixed I 1 u x * fderiv ℝ (mixed I 1 u) x (c.axis i)| ≤
      c.axisCost i * energy (m + 1) u x := by
  let A := ∑ d, |phaseCoord (c.axis i) d|
  let E := energy (m + 1) u x
  have hE : 0 ≤ E := energy_nonneg _ _ _
  have hd : |fderiv ℝ (mixed I 1 u) x (c.axis i)| ≤ A * Real.sqrt E := by
    calc
      _ = |∑ d, phaseCoord (c.axis i) d * fderiv ℝ (mixed I 1 u) x (dir 1 d)| := by
        conv_lhs => rw [← sum_phaseCoord_smul_dir (c.axis i)]
        simp only [map_sum, map_smul, smul_eq_mul]
      _ ≤ _ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        unfold A
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
        have h := mixed_le_sqrt_energy (Nat.succ_le_succ hn) (prepend d I) u x
        rw [mixed_cons _ _ _ hu] at h
        exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
  have hm := mixed_le_sqrt_energy (Nat.le_succ_of_le hn) I u x
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hm zero_le_two) hd
    (abs_nonneg _) (by positivity)).trans_eq ?_
  change 2 * Real.sqrt E * (A * Real.sqrt E) = 2 * A * E
  rw [show 2 * Real.sqrt E * (A * Real.sqrt E) = 2 * A * Real.sqrt E ^ 2 by ring,
    Real.sq_sqrt hE]

/-- One-dimensional Sobolev bound for a word of order at most m. -/
theorem line_word (hu : ContDiff ℝ ∞ u) (hn : n ≤ m) (I : Word n) (i : Direction)
    (y : Direction → ℝ) (hy : y i ∈ Icc (lower i) (upper i)) :
    mixed I 1 u (c.chart.symm y) ^ 2 ≤ (1 + c.axisCost i) *
      ∫ t in Icc (lower i) (upper i), energy (m + 1) u (c.line y i t) := by
  let f := mixed I 1 u
  let p := c.line y i
  let df := fun t => 2 * f (p t) * fderiv ℝ f (p t) (c.axis i)
  have hs : ContDiff ℝ ∞ f := mixed_smooth I 1 hu
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun t =>
    (c.line_deriv y i t).continuousAt
  have hf (t : ℝ) : HasDerivAt (fun r => f (p r) ^ 2) (df t) t := by
    have h := ((hs.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t
      (c.line_deriv y i t)
    simpa only [df, Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using h.fun_pow 2
  have hd : Continuous df :=
    (continuous_const.mul (hs.continuous.comp hp)).mul
      (((hs.fderiv_right (m := ∞) (by simp)).continuous.comp hp).clm_apply continuous_const)
  have h₀ (t : ℝ) : f (p t) ^ 2 ≤ energy (m + 1) u (p t) :=
    Finset.single_le_sum (f := fun j : Index (m+1) => mixed j.2 1 u (p t) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (indexOf (Nat.le_succ_of_le hn) I))
  have h := line_estimate (A := c.axisCost i) hy hf hd ((continuous_energy _ hu).comp hp)
    h₀ (fun t => c.square_deriv_le hu hn I i (p t))
  simpa only [f, p, line, upper, Function.comp_apply, update_eq_self] using h

/-- Cost for one coordinate when estimating the sum over all words. -/
def stepCost (m : ℕ) (i : Direction) : ℝ :=
  Fintype.card (Index m) * (1 + c.axisCost i)

/-- Every step in the embedding has strictly positive cost. -/
theorem stepCost_pos (m : ℕ) (i : Direction) : 0 < c.stepCost m i := by
  have hc : 0 < Fintype.card (Index m) :=
    Fintype.card_pos_iff.mpr ⟨indexOf (Nat.zero_le _) Fin.elim0⟩
  have h := c.axisCost_nonneg i
  unfold stepCost
  positivity

/-- One coordinate average raises the required energy by one order. -/
theorem line_energy (m : ℕ) (hu : ContDiff ℝ ∞ u) (i : Direction)
    (y : Direction → ℝ) (hy : y i ∈ Icc (lower i) (upper i)) :
    energy m u (c.chart.symm y) ≤ c.stepCost m i *
      ∫ t in Icc (lower i) (upper i), energy (m + 1) u (c.line y i t) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j : Index m => fun _ =>
    c.line_word hu (index_le j) j.2 i y hy)
  simpa only [energy, stepCost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using h

/-- Lebesgue probability measure on each coordinate interval. -/
def cellMeasure (i : Direction) : Measure ℝ :=
  volume.restrict (Icc (lower i) (upper i))

/-- The product of the coordinate measures is volume on the closed cube. -/
theorem pi_cellMeasure : Measure.pi cellMeasure = volume.restrict cell := by
  rw [cell, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

local instance cellMeasureSigma (i : Direction) : SigmaFinite (cellMeasure i) := by
  unfold cellMeasure
  infer_instance

/-- Nonnegative energy in reference coordinates for successive integrations. -/
def chartEnergy (m : ℕ) (u : Phase → ℝ) (y : Direction → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (energy m u (c.chart.symm y))

/-- Measurability needed for Tonelli's theorem in the iteration. -/
theorem chartEnergy_measurable (m : ℕ) (hu : ContDiff ℝ ∞ u) :
    Measurable (c.chartEnergy m u) :=
  ((continuous_energy m hu).comp c.chart.symm.continuous).measurable.ennreal_ofReal

/-- One step of marginal integration. -/
theorem chartEnergy_le (m : ℕ) (hu : ContDiff ℝ ∞ u) (i : Direction)
    (y : Direction → ℝ) (hy : y i ∈ Icc (lower i) (upper i)) :
    c.chartEnergy m u y ≤ ENNReal.ofReal (c.stepCost m i) *
      ∫⁻ t, c.chartEnergy (m + 1) u (update y i t) ∂cellMeasure i := by
  have hp : Continuous (c.line y i) := continuous_iff_continuousAt.mpr fun t =>
    (c.line_deriv y i t).continuousAt
  have hi : IntegrableOn (fun t => energy (m + 1) u (c.line y i t)) (Icc (lower i) (upper i)) :=
    ((continuous_energy _ hu).comp hp).integrableOn_Icc
  have h := ENNReal.ofReal_le_ofReal (c.line_energy m hu i y hy)
  rw [ENNReal.ofReal_mul (c.stepCost_pos m i).le,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => energy_nonneg _ _ _)] at h
  exact h

/-- Average over any set of coordinates. Each integration adds one
derivative to the energy on the right. The constant is independent
of the field and of the point in the cube. -/
theorem marginal_bound (m : ℕ) (s : Finset Direction) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → ∀ y ∈ cell,
      c.chartEnergy m u y ≤ ENNReal.ofReal C *
        lmarginal cellMeasure s (c.chartEnergy (m + s.card) u) y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, fun u _ y _ => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨C,hC,hh⟩ := ih
    refine ⟨C * c.stepCost (m + s.card) i, mul_pos hC (c.stepCost_pos _ _), ?_⟩
    intro u hu y hy
    rw [ENNReal.ofReal_mul hC.le, mul_assoc, Finset.card_insert_of_notMem hi, ← Nat.add_assoc,
      lmarginal_insert' _ (c.chartEnergy_measurable _ hu) hi]
    refine (hh u hu y hy).trans ?_
    apply mul_le_mul_right
    unfold lmarginal
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => c.chartEnergy_le _ hu i (updateFinset y s z) ?_
    simp only [updateFinset_def, hi, dite_false]
    exact ⟨hy.1 i, hy.2 i⟩

/-- Total chart energy equals the mean over the physical cube. -/
theorem chartEnergy_integral (m : ℕ) (hu : ContDiff ℝ ∞ u) :
    (∫⁻ y, c.chartEnergy m u y ∂Measure.pi cellMeasure) =
      ENNReal.ofReal (energySq c.region m u / volume.real c.region) := by
  let H := fun y => energy m u (c.chart.symm y)
  have hi : IntegrableOn H cell :=
    ((continuous_energy m hu).comp c.chart.symm.continuous).continuousOn.integrableOn_compact
      isCompact_Icc
  have he : energySq c.region m u = volume.real c.region * ∫ y in cell, H y := by
    have h := c.integral_chart H
    rw [setIntegral_congr_set domain_ae_cell, smul_eq_mul] at h
    simpa only [H, energySq, ContinuousLinearEquiv.symm_apply_apply] using h
  rw [pi_cellMeasure, he, mul_div_cancel_left₀ _ c.volume_ne_zero,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => energy_nonneg _ _ _)]
  rfl

/-- Pointwise control of the energy on the whole closed cube. -/
theorem embedding_energy (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → ∀ x ∈ c.region,
      energy m u x ≤ C * energySq c.region (m + 6) u := by
  obtain ⟨C,hC,h⟩ := c.marginal_bound m Finset.univ
  refine ⟨C / volume.real c.region, div_pos hC c.volume_pos, ?_⟩
  intro u hu x hx
  have hc : (Finset.univ : Finset Direction).card = 6 := by simp [Direction]
  have hi := h u hu (c.chart x) hx
  have hq := div_nonneg (energySq_nonneg c.region (m + 6) u) c.volume_pos.le
  rw [hc, lmarginal_univ, c.chartEnergy_integral _ hu, ← ENNReal.ofReal_mul hC.le,
    chartEnergy, c.chart.symm_apply_apply, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hq)] at hi
  exact hi.trans_eq (by ring)

/-- Sobolev embedding on a phase cube, for all words up to order m. -/
theorem embedding (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → ∀ i : Index m, ∀ x ∈ c.region,
      |mixed i.2 1 u x| ^ 2 ≤ C * energySq c.region (m + 6) u := by
  obtain ⟨C,hC,h⟩ := c.embedding_energy m
  refine ⟨C,hC,fun u hu i x hx => ?_⟩
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun j : Index m => mixed j.2 1 u x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h u hu x hx)

/-- Operator norm version of the Sobolev embedding at order m. -/
theorem embedding_fderiv (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Phase → ℝ, ContDiff ℝ ∞ u → ∀ x ∈ c.region,
      ‖iteratedFDeriv ℝ m u x‖ ^ 2 ≤ C * energySq c.region (m + 6) u := by
  obtain ⟨C,hC,h⟩ := c.embedding_energy m
  refine ⟨(6 ^ m) ^ 2 * C, by positivity, fun u hu x hx => ?_⟩
  have hi := norm_iteratedFDeriv_le_of_mixed (fun I : Word m =>
    mixed_le_sqrt_energy le_rfl I u x)
  refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (energy_nonneg _ _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u hu x hx) (sq_nonneg _)

end Landau.Galerkin.Cube
