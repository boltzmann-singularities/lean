module

public import BoltzmannBlowup.Fluid.GaussianPulse.Domination

/-!
# The velocity integrals of the Gaussian pulse

For (3.4) and (3.5), `eq:pulse` and `eq:free`, the velocity integrals
of the sum are the sums of the packet integrals. This is proved
for all earlier times and all positions, by an integrable majorant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {ε T t d : ℝ} {n : ℕ} {S : Packets}

private theorem shell_measurable (hn : (S.P n).K₀ ≤ speed n)
    (ε T d t : ℝ) (x : Vel) : Measurable (shell ε T S d n t x) := by
  have hm := ((S.P n).A_smooth _ hn).continuous.measurable
  have hc : Measurable (chart ε T n t x) :=
    ((chart_smooth ε T n t).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hz : Measurable (fun v => ζ (‖(chart ε T n t x v).2‖ / speed n)) :=
    ζ_smooth.continuous.measurable.comp (hc.snd.norm.div_const _)
  have ht : Measurable (fun v => transverse (chart ε T n t x v).2 (chart ε T n t x v).1) := by
    unfold transverse
    fun_prop
  unfold shell profile signedPart positivePart correction gaussian shape axial
  fun_prop

/-- Uniform absolute summability against any test of at most linear growth. -/
theorem shell_majorant (hS : Slow S) (hε : 0 < ε) (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ T t x v, ∀ (C : ℝ), 0 < C →
      (velocity ε n / 2 ≤ ‖v‖ → sc n (-d) * Real.exp (-‖Y ε T t x v‖^2) ≤
         C * radius n * bracket v ^ (-(5:ℝ))) →
      |shell ε T S d n t x v| * bracket v ≤
        ((1 / ε)^3 * 2 * C) * radius n * bracket v ^ (-(4:ℝ)) := by
  filter_upwards [shell_dominated hS hε hd] with n hn
  intro T t x v C hc hu
  have hb := bracket_pos v
  have hr := radius_pos n
  by_cases hs : shell ε T S d n t x v = 0
  · rw [hs, abs_zero, zero_mul]
    positivity
  obtain ⟨hp,hv,hj⟩ := hn t T x v
  rw [abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_right
    (hj.trans (mul_le_mul_of_nonneg_left (hu (hv hs)) (by positivity))) hb.le).trans_eq ?_
  rw [Real.rpow_neg hb.le, Real.rpow_neg hb.le, Real.rpow_ofNat, Real.rpow_ofNat]
  field_simp


/-- Interchange of velocity moments with the sum, choosing the starting
index before any position or pre-focusing time. -/
theorem moment_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    {w : Vel → E} (hw : Continuous w) (hw' : ∀ v, ‖w v‖ ≤ bracket v) :
    ∀ᶠ N in atTop, ∀ t < T, ∀ x,
      HasSum (fun j : ℕ => ∫ v, shell ε T S d (N+j) t x v • w v)
        (∫ v, series ε T S d N t x v • w v) := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((admissible S).and (shell_majorant hS hε hd))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro t ht x
  obtain ⟨C,hC,hc⟩ := geometric_bound hε ht (by norm_num : (0:ℝ) < 1) (-d) ‖x‖ 5
  norm_num only [Nat.cast_ofNat, neg_mul, one_mul] at hc
  let a (j : ℕ) := (1 / ε)^3 * 2 * C * radius (N+j)
  have ha : Summable a :=
    ((summable_sc (by norm_num : (-1:ℝ) < 0)).comp_injective
      (show Function.Injective (fun j => N + j) from fun i j hij => Nat.add_left_cancel hij)).mul_left _
  have hu (j : ℕ) := h (N+j) (hN.trans (Nat.le_add_right _ _))
  have hb (j : ℕ) (v : Vel) :
      |shell ε T S d (N+j) t x v| * bracket v ≤ a j * bracket v ^ (-(4:ℝ)) :=
    (hu j).2 T t x v C hC (hc (N+j) x v le_rfl)
  refine hasSum_integral_of_dominated_convergence
    (fun j v => a j * bracket v ^ (-(4:ℝ))) ?_ ?_ ?_ ?_ ?_
  · intro j
    exact (shell_measurable (hu j).1 ε T d t x).aestronglyMeasurable.smul hw.aestronglyMeasurable
  · intro j
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hw' v) (abs_nonneg _)).trans (hb j v)
  · exact Eventually.of_forall fun v => ha.mul_right _
  · simp_rw [tsum_mul_right]
    exact (Gain.integrable_bracket (by norm_num : (3:ℝ) < 4)).const_mul _
  · filter_upwards with v
    have hs : Summable (fun j => shell ε T S d (N+j) t x v) := by
      refine Summable.of_norm_bounded (ha.mul_right (bracket v ^ (-(4:ℝ)))) fun j => ?_
      rw [Real.norm_eq_abs]
      exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_bracket v)).trans (hb j v)
    exact hs.hasSum.smul_const _

/-- Density after velocity substitution on each shell. -/
theorem rho_series (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∀ᶠ N in atTop, ∀ t < T, ∀ x,
      HasSum (fun j : ℕ => massAt (profile S d (N+j)) (clock T t (N+j))
        (sc (N+j) 1 • x)) (rho (series ε T S d N) t x) := by
  filter_upwards [moment_series hS hε T hd (w := fun _ => (1:ℝ))
    continuous_const (by simpa using one_le_bracket)] with N hn
  intro t ht x
  simp_rw [← rho_shell hε]
  simpa only [rho, mass, smul_eq_mul, mul_one] using hn t ht x

/-- Absolute convergence of the full first moment, in physical scaling. -/
theorem current_series (hS : Slow S) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    ∀ᶠ N in atTop, ∀ t < T, ∀ x,
      HasSum (fun j : ℕ => current ε (shell ε T S d (N+j)) t x)
        (current ε (series ε T S d N) t x) := by
  filter_upwards [moment_series hS hε T hd continuous_id norm_le_bracket] with N hn
  exact fun t ht x => (hn t ht x).const_smul _

end BoltzmannBlowup.Fluid.GaussianPulse
