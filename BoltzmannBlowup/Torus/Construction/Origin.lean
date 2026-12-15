module

public import BoltzmannBlowup.Torus.Construction.Lattice
public import BoltzmannBlowup.Singularity.Mechanism
public import BoltzmannBlowup.Collision.OriginBound

/-!
# The sign at zero velocity: divergence of the density at the origin

The first limit of `eq:sing` (1.3), proved in §3.4. The periodic datum
`eq:data` (1.2) dominates its `k = 0` term, the whole-space datum of the
library at γ = 0. Any solution bounded below by a multiple of the periodic
free flow therefore inherits the divergence of the whole-space density at
the focus. The gain at zero velocity stays bounded for inputs bounded by
`V⁻³`, by the one-dimensional integral of §3.4.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The periodic datum dominates the whole-space datum at γ = 0. -/
theorem wholeSpace_le_datum {d : ℝ} (hd : 0 ≤ d) (x v : Vel) :
    BoltzmannBlowup.datum κ d x v ≤ datum d x v := by
  have hA : 0 < A v := by unfold A; positivity
  have hs : Summable (fun k : Lattice => d * B v * Real.exp (-(A v * ‖x + v - lat k‖ ^ 2))) :=
    (theta_summable hA (x + v)).mul_left (d * B v)
  have hB : 0 ≤ B v := (profile_pos κ v).le
  have h0 := hs.le_tsum 0 (fun k _ => mul_nonneg (mul_nonneg hd hB) (Real.exp_pos _).le)
  have hl : lat 0 = 0 := by ext i; simp [lat]
  rw [hl, sub_zero] at h0
  exact h0

/-- The periodic free flow dominates the whole-space free flow at γ = 0. -/
theorem wholeSpace_free_le {d : ℝ} (hd : 0 ≤ d) (t : ℝ) (x v : Vel) :
    BoltzmannBlowup.free κ d t x v ≤ free d t x v :=
  wholeSpace_le_datum hd _ _

/-- The lintegral of the whole-space free flow at the origin diverges at the focus. -/
theorem wholeSpace_lintegral_atTop {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t => ∫⁻ w, ENNReal.ofReal (BoltzmannBlowup.free κ d t 0 w)) (𝓝[<] 1) (𝓝 ⊤) := by
  have hdiv : ¬ Integrable (fun w => d * profile κ w) := by
    intro hi
    apply critical_tail κ
    have he : (fun w => speed κ w * profile κ w) = fun w => d⁻¹ * (d * profile κ w) := by
      funext w
      rw [inv_mul_cancel_left₀ hd.ne']
      simp [speed, Kernel.constant]
    rw [he]
    exact hi.const_mul _
  have hnn : ∀ w, 0 ≤ d * profile κ w := fun w => (mul_pos hd (profile_pos κ w)).le
  have hm : Measurable (fun w : Vel => d * profile κ w) := by
    unfold profile bracket
    fun_prop
  have htop : (∫⁻ w, ENNReal.ofReal (d * profile κ w)) = ∞ :=
    eq_top_iff.mpr (le_of_not_gt fun h => hdiv ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).2 h⟩)
  have hmeas (t : ℝ) : Measurable (fun w => ENNReal.ofReal (BoltzmannBlowup.free κ d t 0 w)) := by
    unfold BoltzmannBlowup.free BoltzmannBlowup.datum profile width bracket
    fun_prop
  have hfat := lintegral_liminf_le' (u := 𝓝[<] (1 : ℝ))
    (f := fun t w => ENNReal.ofReal (BoltzmannBlowup.free κ d t 0 w)) (μ := volume)
    (fun t => (hmeas t).aemeasurable)
  have heq : (fun w => liminf (fun t => ENNReal.ofReal (BoltzmannBlowup.free κ d t 0 w))
      (𝓝[<] (1 : ℝ))) = fun w => ENNReal.ofReal (d * profile κ w) := by
    funext w
    refine (ENNReal.tendsto_ofReal ?_).liminf_eq
    rw [← free_at_one κ d w]
    have hcont : Continuous (fun t => BoltzmannBlowup.free κ d t 0 w) := by
      unfold BoltzmannBlowup.free BoltzmannBlowup.datum
      fun_prop
    exact hcont.continuousWithinAt
  rw [heq, htop] at hfat
  exact tendsto_of_le_liminf_of_limsup_le hfat le_top

/-- (1.3) for the density, from a lower barrier by the free flow. -/
theorem density_atTop_of_lower {f : Gas} {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hlow : ∀ t ∈ Ico (0 : ℝ) 1, ∀ w, c * free d t 0 w ≤ f t 0 w) :
    Tendsto (fun t => ∫⁻ w, ENNReal.ofReal (f t 0 w)) (𝓝[<] 1) (𝓝 ⊤) := by
  have h := ENNReal.Tendsto.const_mul (wholeSpace_lintegral_atTop hd)
    (a := ENNReal.ofReal c) (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.mul_top (by simpa using hc)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => le_top)
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  filter_upwards [hin] with t ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (wholeSpace_free_le hd.le t 0 w) hc.le).trans (hlow t ht w))

/-- The same divergence for the Bochner density, given integrability of the slices. -/
theorem density_tendsto_atTop {f : Gas} {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hlow : ∀ t ∈ Ico (0 : ℝ) 1, ∀ w, c * free d t 0 w ≤ f t 0 w)
    (hint : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (f t 0)) :
    Tendsto (fun t => ρ f t 0) (𝓝[<] 1) atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  refine (density_atTop_of_lower hd hc hlow).congr' ?_
  filter_upwards [hin] with t ht
  have hnn : 0 ≤ᵐ[volume] f t 0 := Eventually.of_forall fun w =>
    (mul_nonneg hc.le (lt_of_lt_of_le (BoltzmannBlowup.datum_pos hd κ (0 - t • w) w)
      (wholeSpace_le_datum hd.le _ _)).le).trans (hlow t ht w)
  rw [ρ, density, ofReal_integral_eq_lintegral_ofReal (hint t ht) hnn]

/-- Elementary inequality behind the cubic majorant at zero velocity. -/
private theorem cubic_le {x y r a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 1 ≤ r) (ha : 0 < a)
    (hb : 0 < b) (hxy : r * a / 2 ≤ x * y) (hbr : b ≤ r ^ 2) :
    x⁻¹ ^ 3 * y⁻¹ ^ 3 ≤ 8 * (1 / b * (1 / a ^ 3)) := by
  rw [show x⁻¹ ^ 3 * y⁻¹ ^ 3 = 1 / (x ^ 3 * y ^ 3) by field_simp,
    show 8 * (1 / b * (1 / a ^ 3)) = 8 / (b * a ^ 3) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp := pow_le_pow_left₀ (show 0 ≤ r * a / 2 by positivity) hxy 3
  have h3 : b * a ^ 3 ≤ r ^ 3 * a ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have : (r * a / 2) ^ 3 = r ^ 3 * a ^ 3 / 8 := by ring
  rw [mul_pow] at hp
  nlinarith

/-- Pointwise majorant of the cubic gain integrand at zero velocity by the
library's frame weight. -/
theorem origin_cubic_le (w : Vel) (σ : Metric.sphere (0 : Vel) 1) :
    bracket (postV 0 w σ.val) ^ (-3 : ℝ) * bracket (postW 0 w σ.val) ^ (-3 : ℝ) ≤
      8 * frameWeight σ w := by
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hp (v : Vel) : 0 < bracket v := by unfold bracket; positivity
  have h1 (v : Vel) : 1 ≤ bracket v :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb : 1 + ‖inner ℝ σ.val w‖ ^ 2 ≤ bracket w ^ 2 := by
    rw [bracket_sq, Real.norm_eq_abs, sq_abs]
    linarith only [transverse_sq w σ.val hσ, sq_nonneg ‖w - (inner ℝ σ.val w) • σ.val‖]
  set z := w - (inner ℝ σ.val w) • σ.val
  rw [Real.rpow_neg (hp _).le, Real.rpow_neg (hp _).le, Real.rpow_ofNat, Real.rpow_ofNat]
  calc _ ≤ 8 * (1 / (1 + ‖inner ℝ σ.val w‖ ^ 2) * (1 / bracket z ^ 3)) := by
        rw [← inv_pow, ← inv_pow]
        exact cubic_le (hp _) (hp _) (h1 w) (hp z) (by positivity)
          (origin_bracket_lower w σ.val hσ) hb
    _ = _ := by
      unfold frameWeight
      change _ = 8 * ((1 + ‖inner ℝ σ.val w‖ ^ 2) ^ ((-2 : ℝ) / 2) *
        (1 + ‖z‖ ^ 2) ^ ((-3 : ℝ) / 2))
      unfold bracket
      rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
        Real.rpow_div_two_eq_sqrt _ (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity),
        Real.rpow_neg (Real.sqrt_nonneg (1 + ‖z‖ ^ 2)), Real.rpow_ofNat,
        one_div, one_div]

/-- §3.4: the gain at zero velocity of two inputs bounded by `V⁻³` is finite. -/
theorem origin_gain_bound : ∃ C : ℝ, 0 < C ∧
    ∫⁻ p, ENNReal.ofReal (bracket (postV 0 p.1 p.2.val) ^ (-3 : ℝ) *
      bracket (postW 0 p.1 p.2.val) ^ (-3 : ℝ)) ∂collisionMeasure ≤ ENNReal.ofReal C := by
  set I := ∫ p : CollisionSpace, 8 * frameWeight p.2 p.1 ∂collisionMeasure
  have hI : 0 ≤ I := integral_nonneg fun p => mul_nonneg (by norm_num) (frameWeight_nonneg _ _)
  refine ⟨I + 1, by linarith, ?_⟩
  calc _ ≤ ∫⁻ p : CollisionSpace, ENNReal.ofReal (8 * frameWeight p.2 p.1) ∂collisionMeasure :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (origin_cubic_le p.1 p.2)
    _ = ENNReal.ofReal I :=
        (ofReal_integral_eq_lintegral_ofReal (frame_integrable.const_mul 8)
          (Eventually.of_forall fun p => mul_nonneg (by norm_num) (frameWeight_nonneg _ _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end BoltzmannBlowup.Torus
