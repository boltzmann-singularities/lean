module

public import BoltzmannBlowup.Paper
public import BoltzmannBlowup.Schwartz.Smooth
public import BoltzmannBlowup.Truncation.Derivative
public import BoltzmannBlowup.Truncation.Schwartz
public import BoltzmannBlowup.Truncation.LocalFinite
public import BoltzmannBlowup.Truncation.LocalL2

/-!
# Remark 3 and the three statements of the focusing manuscript

The same positive iteration gives the solution of Theorem 1, the losses of
Remark 2 and the family of Remark 3 (`rem:schwartz`). The results
`schwartz_solution` and `truncatedSolution_smooth` include the focusing
time. `remark_three` and `theorem_one_and_remarks` use uniform constants
in (1.5)–(1.6), `eq:moment` and `eq:truncation`. The mixed-norm divergence
is expressed by arbitrarily large finite values at all sufficiently large
cutoffs, with the literal extended limit also proved in `truncated_mixed_limit`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d R : ℝ} {a : Vel → Vel → ℝ}

/-- A Schwartz datum is represented by a Mathlib Schwartz map on phase space. -/
def IsSchwartzDatum (a : Vel → Vel → ℝ) : Prop :=
  ∃ g : SchwartzMap (Vel × Vel) ℝ, ∀ z, g z = a z.1 z.2

/-- The extra velocity decay gives a finite right side in (1.5). -/
theorem IsSchwartzDatum.finite_moment (ha : IsSchwartzDatum a) (k : Kernel) :
    supMoment k (spaceSup a) < ⊤ := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨C,hC,hb⟩ := Interpolation.polynomial_bound k g 0 5 (le_refl (0 : ℝ))
  have he : 0 < 5 - degree k := by unfold degree; linarith only [k.le_one]
  refine supMoment_lt_top_of_extra_power k he hC.le (fun x v => ?_)
  have h := hb (x,v) (x,v) (Metric.mem_closedBall_self le_rfl)
  rw [norm_iteratedFDeriv_zero, hg, Real.norm_eq_abs] at h
  rw [add_sub_cancel, Real.rpow_ofNat, le_div_iff₀ (pow_pos (bracket_pos _) _)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos (bracket_pos v) _).le).trans
    (h.trans (mul_le_of_le_one_right hC.le (profile_le_one _ _)))

/-- Global smoothness with the collision and material derivative clauses of (1.1)
at every nonnegative time, including the boundary at zero. -/
structure SmoothGlobal (k : Kernel) (f : Gas) : Prop where
  /-- Smooth jointly in time, space and velocity, relative to the closed half-space. -/
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ)
  /-- The integrals are absolutely convergent at every point. -/
  collision : ∀ t ≥ 0, ∀ x v,
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)
  /-- The equation holds along every characteristic on every finite interval. -/
  equation : ∀ T : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ y v, HasDerivWithinAt
    (fun s => f s (y + s • v) v) (collisionRhs k f t (y + t • v) v) (Icc 0 T) t

/-- The solution of Remark 3 with an admissible Schwartz datum is smooth for all time. -/
theorem schwartz_solution (ha : AdmissibleDatum k d a) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (hsch : IsSchwartzDatum a) :
    SmoothGlobal k (solutionFor k a) := by
  have hf := ha.solution hd hs
  have hc := hf.continuousOn ha hd hs
  have hM := future_supMoment_lt_top (ha.supMoment_le hd hs) (hsch.finite_moment k)
  refine ⟨?_, fun t ht x v => ⟨hf.1.gain_integrable t x v,
    hf.1.loss_integrable_of_moment hc hM ht x v⟩, fun _ _ ht =>
      hf.derivWithin_of_moment hc hM ht⟩
  obtain ⟨g,hg⟩ := hsch
  refine schwartz_smooth (g := g) (k := k) hd hs (fun x v => ?_)
    (fun t _ => hf.1.2 t) hc (fun t ht z => ?_)
  · rw [hg]
    exact ha.bound x v
  · simp only [Regular.collision, Pi.sub_apply, Regular.outgoing_eq, Regular.incoming_eq,
      Regular.moving, hg]
    exact hf.equation_initial ht z.1 z.2

/-- Every individual Gaussian truncation yields a smooth global solution. -/
theorem truncatedSolution_smooth (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (hR : 2 ≤ R) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel =>
      solutionFor k (truncatedDatum k d R) p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) :=
  (schwartz_solution (admissible_truncatedDatum k hd R) hd hs
    (truncatedDatum_schwartz k d hR)).smooth

/-- All assertions of Remark 3 for a single pair of parameters. The constants
for (1.6) are quantified outside the choice of kernel and amplitude. -/
structure RemarkThree (k : Kernel) (d C c R₀ : ℝ) : Prop where
  /-- The positive iteration defines the solution for every admissible datum. -/
  solution : ∀ a, AdmissibleDatum k d a → IsPositiveSolution k d a (solutionFor k a)
  /-- The extended inequality (1.5), allowing infinite initial moment. -/
  moment : ∀ a, AdmissibleDatum k d a →
    supMoment k (futureSup (solutionFor k a)) ≤ 2 * supMoment k (spaceSup a)
  /-- Any extra velocity power rules out growth of the frequency to infinity. -/
  extra : ∀ a, AdmissibleDatum k d a → ∀ η M : ℝ, 0 < η → 0 ≤ M →
    (∀ x v, a x v ≤ M / bracket v ^ (degree k + η)) →
    ¬ Tendsto (frequency k (solutionFor k a)) (𝓝[<] (1 : ℝ)) atTop
  /-- Exact criterion for data attaining the spatial maximum on the focusing line. -/
  criterion : ∀ a, AdmissibleDatum k d a → (∀ x v, a x v ≤ a (-v) v) →
    (Tendsto (frequency k (solutionFor k a)) (𝓝[<] (1 : ℝ)) atTop ↔
      supMoment k (spaceSup a) = ⊤)
  /-- The logarithmic threshold for two-sided comparison at large velocities. -/
  logarithmic : ∀ a, AdmissibleDatum k d a → (∀ x v, a x v ≤ a (-v) v) →
    ∀ b : ℝ, LogTailComparable k a b →
      (Tendsto (frequency k (solutionFor k a)) (𝓝[<] (1 : ℝ)) atTop ↔ b ≤ 1)
  /-- All admissible Schwartz data give classical smooth global solutions. -/
  schwartz : ∀ a, AdmissibleDatum k d a → IsSchwartzDatum a → SmoothGlobal k (solutionFor k a)
  /-- Admissibility, rapid decay and the uniform initial norm in (1.6). -/
  cutoff : ∀ R : ℝ, 2 ≤ R → AdmissibleDatum k d (truncatedDatum k d R) ∧
    IsSchwartzDatum (truncatedDatum k d R) ∧
    IntegrablePhaseSobolev (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ∧
    phaseSobolevNorm (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ≤ C * d
  /-- The derivative bound in (1.6). -/
  rate : ∀ R : ℝ, R₀ ≤ R → c * d ^ 2 * Real.log R ^ (1 / 10 : ℝ) ≤
    -deriv (fun t => solutionFor k (truncatedDatum k d R) t 0 0) 1
  /-- The local mixed norms are finite and become arbitrarily large before time one. -/
  local_loss : ∀ χ : Vel × Vel → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ z in 𝓝 (0 : Vel × Vel), χ z = 1) → ∀ s : ℝ, spatialIndex k + 3 / 2 < s →
      (∀ R : ℝ, 2 ≤ R → ∀ t ≥ 0, Integrable (spatialEnergy s
        (fun z => χ z * solutionFor k (truncatedDatum k d R) t z.1 z.2)) (volume.prod volume)) ∧
      ∀ M : ℝ, ∀ᶠ R : ℝ in atTop, ∃ t ∈ Ico (0 : ℝ) 1,
        M < mixedNorm s (fun z => χ z * solutionFor k (truncatedDatum k d R) t z.1 z.2)

/-- **Remark 3.** Uniform constants are chosen before the kernel and the data. -/
theorem remark_three :
    ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ R₀ ∧
      ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ SmallData.threshold → RemarkThree k d C c R₀ := by
  obtain ⟨C,hC,hb⟩ := truncatedDatum_phase_bound
  obtain ⟨c,hc,h⟩ := truncated_derivative_lower
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 h
  refine ⟨C,c,max 2 R₀,hC,hc,le_max_left _ _,fun k d hd hs => ?_⟩
  refine ⟨fun _ ha => ha.solution hd hs, fun _ ha => ha.supMoment_le hd hs,
    fun _ ha _ _ => ha.not_frequency_atTop_of_extra_power hd hs,
    fun _ ha => ha.frequency_atTop_iff_supMoment hd hs,
    fun _ ha hm _ => ha.frequency_atTop_iff_logTail hd hs hm,
    fun _ ha => schwartz_solution ha hd hs,
    fun R hR => ⟨admissible_truncatedDatum k hd R, truncatedDatum_schwartz k d hR,
      hb k d R hd.le hR⟩,
    fun R hR => hR₀ R ((le_max_right _ _).trans hR) k hd hs, ?_⟩
  intro χ hχ hcomp hone s horder
  have hs₀ : 0 ≤ s := by linarith only [horder, (spatial_index_bounds k).1]
  have hsm := fun (r : ℝ) (hr : 2 ≤ r) => truncatedSolution_smooth k hd hs hr
  exact ⟨fun _ hr _ ht => truncated_mixed_finite hsm hχ hcomp hs₀ hr ht,
    truncated_mixed_large_finite k hd hs hsm hχ hcomp hone horder⟩

/-- Theorem 1 and Remarks 2–3, with the identical solution operator and threshold. -/
theorem theorem_one_and_remarks :
    ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ R₀ ∧
      ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ 1 / 2 ^ 16 →
        DataConclusion k d ∧ SolutionConclusion k d (solutionFor k (datum k d)) ∧
          RemarkTwo k d (solutionFor k (datum k d)) ∧ RemarkThree k d C c R₀ := by
  obtain ⟨C,c,R₀,hC,hc,hR,h⟩ := remark_three
  exact ⟨C,c,R₀,hC,hc,hR,fun k d hd hs =>
    ⟨initialRegularity_holds k hd, focused_solution_conclusion k hd hs,
      focused_remark_two k hd hs, h k d hd hs⟩⟩

end BoltzmannBlowup
