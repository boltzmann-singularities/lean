module

public import Boltzmann.Data.Povzner.Slice

/-!
# Testing the regularised operator and removing the test cutoff

For `eq:mom` (5.1) in §5, the bounded weak identity applies directly. The uniform
bound in the test cutoff makes the scalar rate suitable for Gronwall. After
finiteness of the full moment is known, the same majorant and eventual equality
give convergence of the scalar rates.

The main results are `Slice.weak_cap`, `Slice.cap_rate_bound` and
`Slice.tendsto_cap_rate`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner.Slice
open MeasureTheory Geometry Filter Set Topology

variable {p γ j A t : ℝ} {f : Vel → Vel → ℝ} (h : Slice p γ j A t f)
  (μ : Measure ℝ) [IsFiniteMeasure μ] (d : Mode) (n : ℕ)

include h

/-- Absolute bound for a pair source by the symmetric majorant. -/
theorem cap_pair_bound {T : ℝ} (hT : 0 ≤ T) {ψ : Vel → Vel → ℝ}
    (hψ : ∀ x v, d.cap n T t x v ≤ ψ x v) (z : Pair) :
    |pairSource (radialApprox γ j) μ f (d.cap n T t) z| ≤
      majorant (radialApprox γ j) μ n f ψ z +
      majorant (radialApprox γ j) μ n f ψ (flip z) := by
  rw [pairSource, abs_mul, abs_of_nonneg (h.pair_nonneg _)]
  have hd := h.pair_nonneg z
  have hu := (angularJump_capped_bound μ n hT (d.shift z.1) z.2.1 z.2.2 (d.scale t)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hψ z.1 z.2.1) (hψ z.1 z.2.2))
      (capConst_nonneg n μ))
  apply (mul_le_mul_of_nonneg_left hu hd).trans_eq
  rw [majorant, majorant, pairDensity_flip]
  change _ = _ + capConst n μ * (pairDensity (radialApprox γ j) f z * ψ z.1 z.2.2)
  ring

/-- Measurability of the truncated pair integrand. -/
theorem measurable_cap_pair (T : ℝ) :
    Measurable (pairSource (radialApprox γ j) μ f (d.cap n T t)) :=
  measurable_pairSource μ (measurable_radial _ _) h.measurable (d.measurable_cap n T t)
    (fun _ => continuous_capped _ _ _ _)

/-- Absolute integrability of the truncated pair integrand. -/
theorem integrable_cap_pair {T : ℝ} (hT : 0 ≤ T) :
    Integrable (pairSource (radialApprox γ j) μ f (d.cap n T t)) := by
  have hi := (h.majorant_bound μ n (d.measurable_cap n T t)
    (fun _ _ => capped_nonneg _ hT _ _ _) (h.integrable_cap d n hT)).integrable
  apply (integrable_symmetric hi).mono' (h.measurable_cap_pair μ d n T).aestronglyMeasurable
  exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le
    (h.cap_pair_bound μ d n hT (fun _ _ => le_rfl) z)

/-- The absolute moment rate is bounded by the moment itself with a
constant depending on the angular and radial cutoffs only. -/
theorem cap_rate_bound {T : ℝ} (hT : 0 ≤ T) :
    |pairRate (radialApprox γ j) μ f (d.cap n T t)| ≤
      capConst n μ * (A * fixedConst p γ j * pairing f (d.cap n T t)) := by
  have hi := h.integrable_cap_pair μ d n hT
  have hm := h.majorant_bound μ n (d.measurable_cap n T t)
    (fun _ _ => capped_nonneg _ hT _ _ _) (h.integrable_cap d n hT)
  rw [pairRate, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by norm_num)).trans ?_
  exact (symmetric_le hi.abs hm.integrable
    (h.cap_pair_bound μ d n hT (fun _ _ => le_rfl))).trans hm.le

/-- Fubini form of the bounded weak identity for a phase observable.
The same assertion applies both to truncated moments and to clipped
collision invariants. -/
theorem weak_test {T : ℝ} {ψ Q : Vel → Vel → ℝ}
    (hψ : ∀ x, Continuous (ψ x)) (hT : ∀ x v, |ψ x v| ≤ T)
    (hQ : ∀ x v, Q x v = scatteringIntegral (radialApprox γ j) μ (f x) (f x) v)
    (hi : Integrable (fun z : Vel × Vel => ψ z.1 z.2 * Q z.1 z.2))
    (hp : Integrable (pairSource (radialApprox γ j) μ f ψ)) :
    pairing Q ψ = pairRate (radialApprox γ j) μ f ψ := by
  apply (integral_prod _ hi).trans
  rw [pairRate, Measure.volume_eq_prod Vel (Vel × Vel), integral_prod _ hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp.prod_right_ae] with x hx
  rw [Measure.volume_eq_prod Vel Vel, integral_prod _ hx]
  simp only [hQ]
  exact weak_bounded (measurable_radial _ _) (fun _ => radialApprox_nonneg _ h.j_pos)
    (h.measurable_at _) (h.nonneg _) (h.integrable_at _)
    (fun v => (h.frequency _ v).integrable) (fun v => (h.frequency _ v).le)
    (hψ x) (hT x)

/-- The triple integral represents the rate in the weak identity. -/
theorem weak_cap {T : ℝ} (hT : 0 ≤ T) {Q : Vel → Vel → ℝ}
    (hQ : ∀ x v, Q x v = scatteringIntegral (radialApprox γ j) μ (f x) (f x) v)
    (hi : Integrable (fun z : Vel × Vel => d.cap n T t z.1 z.2 * Q z.1 z.2)) :
    pairing Q (d.cap n T t) = pairRate (radialApprox γ j) μ f (d.cap n T t) :=
  h.weak_test μ (fun x => continuous_capped n T (d.shift x) (d.scale t))
    (fun _ _ => capped_abs_le n hT _ _ _) hQ hi (h.integrable_cap_pair μ d n hT)

omit h [IsFiniteMeasure μ] in
private theorem cap_pair_eventually (γ j t : ℝ) (f : Vel → Vel → ℝ) (z : Pair) :
    ∀ᶠ m : ℕ in atTop, pairSource (radialApprox γ j) μ f (d.cap n m t) z =
      pairSource (radialApprox γ j) μ f (d.test n t) z := by
  let M := (d.weight t z.1 z.2.1 ^ 2 + d.weight t z.1 z.2.2 ^ 2) ^ (n + 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with m hm
  exact congrArg (pairDensity (radialApprox γ j) f z * ·)
    (angularJump_capped_eq μ n (d.shift z.1) z.2.1 z.2.2 (d.scale t) hm)

omit [IsFiniteMeasure μ] in
private theorem majorant_test_pair
    (hi : Integrable (fun z : Vel × Vel => d.test n t z.1 z.2 * f z.1 z.2)) :
    Integrable (fun z => majorant (radialApprox γ j) μ n f (d.test n t) z +
        majorant (radialApprox γ j) μ n f (d.test n t) (flip z)) :=
  integrable_symmetric (h.majorant_bound μ n (d.measurable_test n t)
    (fun _ _ => power_nonneg _ _ _ _) hi).integrable

/-- Absolute integrability of the unbounded pair integrand as soon as the
moment is finite. No phase integrability of the power times Q is assumed. -/
theorem integrable_test_pair
    (hi : Integrable (fun z : Vel × Vel => d.test n t z.1 z.2 * f z.1 z.2)) :
    Integrable (pairSource (radialApprox γ j) μ f (d.test n t)) := by
  have hm := measurable_pairSource μ (measurable_radial γ j) h.measurable
    (d.measurable_test n t) (fun _ => continuous_power _ _ _)
  apply (h.majorant_test_pair μ d n hi).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  obtain ⟨m, hm⟩ := (cap_pair_eventually μ d n γ j t f z).exists
  rw [← hm, Real.norm_eq_abs]
  exact h.cap_pair_bound μ d n (Nat.cast_nonneg m) (fun _ _ => min_le_left _ _) z

/-- At fixed regularisation passing to the full moment in the pair formula
is justified by dominated convergence in all three phase variables. -/
theorem tendsto_cap_rate
    (hi : Integrable (fun z : Vel × Vel => d.test n t z.1 z.2 * f z.1 z.2)) :
    Tendsto (fun m : ℕ => pairRate (radialApprox γ j) μ f (d.cap n m t)) atTop
      (𝓝 (pairRate (radialApprox γ j) μ f (d.test n t))) := by
  unfold pairRate
  refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence _
    (fun m => (h.measurable_cap_pair μ d n m).aestronglyMeasurable)
    (h.majorant_test_pair μ d n hi) ?_ ?_)
  · intro m
    exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le
      (h.cap_pair_bound μ d n (Nat.cast_nonneg m) (fun _ _ => min_le_left _ _) z)
  · exact Eventually.of_forall fun z =>
      tendsto_const_nhds.congr' ((cap_pair_eventually μ d n γ j t f z).mono fun _ he => he.symm)

end Boltzmann.Povzner.Slice
