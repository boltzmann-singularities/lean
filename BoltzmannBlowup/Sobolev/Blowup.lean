module

public import BoltzmannBlowup.Sobolev.Stencil
public import BoltzmannBlowup.Sobolev.Compact

/-!
# Spatial Sobolev blow-up in Remark 2, `eq:sobolev` (1.4)

The large endpoint of `eq:difference` (2.10) may vary with the velocity.
We add both squared upper bounds before integration in v. The factor τ²
cancels exactly, leaving the logarithmic growth on a ball of fixed positive
volume. The localised and unlocalised statements include finiteness at
every time before one.

Main declarations `local_sobolev_blowup`, `global_sobolev_blowup` and
`spatial_sobolev_breakdown`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannBlowup

/-- Squaring the difference lower bound and summing the endpoint
energies gives the quantitative velocity-integrated lower bound. -/
theorem integrated_stencil_estimate (k : Kernel) {η s τ L : ℝ} (a b r : ℝ)
    (hη : 0 < η) (hm : η ≤ (differenceOrder k : ℝ)) (hgap : η < s - 3 / 2)
    (hτ : 0 < τ) (hL : 0 ≤ L) {g₀ g₁ : Vel × Vel → ℝ}
    (hc₀ : Continuous g₀) (hi₀ : Integrable g₀ (volume.prod volume))
    (he₀ : Integrable (spatialEnergy s g₀) (volume.prod volume))
    (hc₁ : Continuous g₁) (hi₁ : Integrable g₁ (volume.prod volume))
    (he₁ : Integrable (spatialEnergy s g₁) (volume.prod volume))
    (hl : ∀ v ∈ Metric.ball (0 : Vel) r, τ * L ≤
      max (spatialStencil k (1 / η) τ a g₀ v) (spatialStencil k (1 / η) τ b g₁ v)) :
    volume.real (Metric.ball (0 : Vel) r) * L ^ 2 ≤
      stencilConstant k s η ^ 2 * (mixedNorm s g₀ ^ 2 + mixedNorm s g₁ ^ 2) := by
  let B := Metric.ball (0 : Vel) r
  let C := stencilConstant k s η ^ 2
  let E := fun v => C * (velocityEnergy s g₀ v + velocityEnergy s g₁ v)
  have hC : 0 ≤ C := sq_nonneg _
  have hE : ∀ v, 0 ≤ E v :=
    fun v => mul_nonneg hC (add_nonneg (velocityEnergy_nonneg _ _ v)
      (velocityEnergy_nonneg _ _ v))
  have h₀ : Integrable (velocityEnergy s g₀) := he₀.integral_prod_right
  have h₁ : Integrable (velocityEnergy s g₁) := he₁.integral_prod_right
  have hiE : Integrable E := (h₀.add h₁).const_mul C
  have hbound : ∀ᵐ v ∂volume.restrict B, L ^ 2 ≤ E v := by
    have hb : MeasurableSet B := Metric.isOpen_ball.measurableSet
    filter_upwards [ae_restrict_mem (μ := volume) hb,
      ae_restrict_of_ae (spatial_stencil_bound k a hη hm hgap hτ hc₀ hi₀ he₀),
      ae_restrict_of_ae (spatial_stencil_bound k b hη hm hgap hτ hc₁ hi₁ he₁)]
      with v hv hv₀ hv₁
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hτ)
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg hτ.le hL) (hl v hv) 2).trans ?_
    unfold E
    rcases max_choice (spatialStencil k (1 / η) τ a g₀ v)
        (spatialStencil k (1 / η) τ b g₁ v) with h | h
    · rw [h]
      exact hv₀.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (velocityEnergy_nonneg _ _ _))
          hC) (sq_nonneg _))
    · rw [h]
      exact hv₁.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (velocityEnergy_nonneg _ _ _))
          hC) (sq_nonneg _))
  calc
    _ = ∫ _ in B, L ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ v in B, E v := integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
      hiE.integrableOn hbound
    _ ≤ ∫ v, E v := setIntegral_le_integral hiE (Eventually.of_forall hE)
    _ = _ := by
      unfold E
      rw [integral_const_mul, integral_add h₀ h₁, integral_velocityEnergy he₀,
        integral_velocityEnergy he₁]

/-- The logarithm in (2.10) forces an infinite upper limit on every cutoff
which is one near the origin, provided the earlier values are finite. -/
theorem mixed_blowup_of_log_difference {k : Kernel} {f : Gas} {χ : Vel × Vel → ℝ}
    (hd : LogDifference k f) (hχ : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s)
    (hreg : ∀ t ∈ Ico (0 : ℝ) 1, Continuous (fun p : Vel × Vel => χ p * f t p.1 p.2) ∧
      Integrable (fun p => χ p * f t p.1 p.2) (volume.prod volume) ∧
      Integrable (spatialEnergy s (fun p => χ p * f t p.1 p.2)) (volume.prod volume)) :
    MixedBlowup f s χ := by
  obtain ⟨η, hη, hm, hb, hbu, _⟩ := exists_sobolev_mesh k hs
  obtain ⟨hm₁, hm₂⟩ := lt_min_iff.mp hm
  have hηp : 0 < η := by linarith only [hη, (spatial_index_bounds k).1]
  obtain ⟨A, hA, hl⟩ := hd (1 / η) hb hbu
  obtain ⟨r, hr, hr', hcut⟩ := cutoff_stencils k hχ hb
  let V := volume.real (Metric.ball (0 : Vel) r)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Vel) hr).ne' measure_ball_lt_top.ne
  let g := fun (t : ℝ) (p : Vel × Vel) => χ p * f t p.1 p.2
  refine ⟨fun t ht => (hreg t ht).2.2, ?_⟩
  intro δ hδ M
  let D := stencilConstant k s η ^ 2 * (M ^ 2 + M ^ 2)
  have hlarge := (profileScale_atTop hA).eventually (eventually_gt_atTop (max 1 (D / V)))
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < min 1 δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one hδ))
  obtain ⟨τ, ht, hsmall', hlarge', hdτ, hc⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and (hlarge.and (hl.and hcut)))).exists
  change 0 < τ at ht
  obtain ⟨ht₁, htδ⟩ := lt_min_iff.mp hsmall'
  let a := 1 - τ
  let b := 1 - τ / 2
  have ha : a ∈ Ioo (1 - δ) 1 := ⟨by unfold a; linarith, by unfold a; linarith⟩
  have hb' : b ∈ Ioo (1 - δ) 1 := ⟨by unfold b; linarith, by unfold b; linarith⟩
  have ha₀ : 0 < a := by unfold a; linarith
  have hb₀ : 0 < b := by unfold b; linarith
  have hab : a ≤ b := by unfold a b; linarith
  obtain ⟨hca, hia, hea⟩ := hreg a ⟨ha₀.le, ha.2⟩
  obtain ⟨hcb, hib, heb⟩ := hreg b ⟨hb₀.le, hb'.2⟩
  obtain ⟨hL, hD⟩ := max_lt_iff.mp hlarge'
  have hLp : 0 < profileScale A τ := zero_lt_one.trans hL
  have hq : V * profileScale A τ ^ 2 ≤
      stencilConstant k s η ^ 2 * (mixedNorm s (g a) ^ 2 + mixedNorm s (g b) ^ 2) := by
    refine integrated_stencil_estimate k a b r hηp hm₁.le hm₂ ht hLp.le
      hca hia hea hcb hib heb (fun v hv => ?_)
    rw [hc a ⟨le_rfl, hab⟩ v hv (fun p => f a p.1 p.2),
      hc b ⟨hab, le_rfl⟩ v hv (fun p => f b p.1 p.2)]
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact hdτ v (hv.le.trans hr')
  by_contra hno
  have hma : mixedNorm s (g a) ≤ M := le_of_not_gt fun h => hno ⟨a, ha, ha₀, h⟩
  have hmb : mixedNorm s (g b) ≤ M := le_of_not_gt fun h => hno ⟨b, hb', hb₀, h⟩
  have hbound : V * profileScale A τ ^ 2 ≤ D :=
    hq.trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hma 2)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hmb 2)) (sq_nonneg _))
  have hpow : profileScale A τ ≤ profileScale A τ ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hLp.le hL.le
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hpow hV.le).trans hbound))
    ((div_lt_iff₀' hV).mp hD)

/-- The localised assertion of Remark 2 for every smooth compactly supported
cutoff equal to one near the origin. -/
theorem local_sobolev_blowup {k : Kernel} {f : Gas} (hd : LogDifference k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2))
    {χ : Vel × Vel → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) : MixedBlowup f s χ := by
  have hs₀ : 0 ≤ s := by linarith only [hs, (spatial_index_bounds k).1]
  refine mixed_blowup_of_log_difference hd hone hs (fun t ht => ?_)
  exact ⟨hχ.continuous.mul (hsm t ht).continuous, cutoff_mixed_finite (hsm t ht) hχ hc hs₀⟩

/-- The unlocalised assertion, including finiteness at the fractional endpoint sγ. -/
theorem global_sobolev_blowup {k : Kernel} {f : Gas} (hd : LogDifference k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, Continuous (fun p : Vel × Vel => f t p.1 p.2))
    (hfull : ∀ t ∈ Ico (0 : ℝ) 1,
      IntegrablePhaseSobolev (sobolevIndex k) (fun p => f t p.1 p.2))
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) (hu : s ≤ sobolevIndex k) :
    MixedBlowup f s (fun _ => 1) := by
  have hs₀ : 0 ≤ s := by linarith only [hs, (spatial_index_bounds k).1]
  refine mixed_blowup_of_log_difference hd (Eventually.of_forall (fun _ => rfl)) hs
    (fun t ht => ?_)
  simp only [one_mul]
  exact ⟨hsm t ht, (hfull t ht).1,
    spatialEnergy_integrable (hsm t ht).measurable (hfull t ht) hs₀ hu⟩

/-- Both Sobolev conclusions of (1.4), together with the exact nonempty
window criterion from Remark 2. -/
def SpatialSobolevBreakdown (k : Kernel) (f : Gas) : Prop :=
  (∀ χ : Vel × Vel → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1) →
    ∀ s : ℝ, spatialIndex k + 3 / 2 < s → MixedBlowup f s χ) ∧
  (∀ s : ℝ, spatialIndex k + 3 / 2 < s → s ≤ sobolevIndex k →
    MixedBlowup f s (fun _ => 1)) ∧
  ((∃ s : ℝ, spatialIndex k + 3 / 2 < s ∧ s ≤ sobolevIndex k) ↔ 1 / 8 < k.γ)

/-- The full spatial Sobolev conclusion for the same smooth pre-focus
solution, given the logarithmic difference estimate (2.10). -/
theorem spatial_sobolev_breakdown {k : Kernel} {f : Gas} (hd : LogDifference k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2))
    (hfull : ∀ t ∈ Ico (0 : ℝ) 1,
      IntegrablePhaseSobolev (sobolevIndex k) (fun p => f t p.1 p.2)) :
    SpatialSobolevBreakdown k f :=
  ⟨fun _ hχ hc hone _ hs => local_sobolev_blowup hd hsm hχ hc hone hs,
    fun _ hs hu => global_sobolev_blowup hd (fun t ht => (hsm t ht).continuous) hfull hs hu,
    sobolev_window_iff k⟩

end BoltzmannBlowup
