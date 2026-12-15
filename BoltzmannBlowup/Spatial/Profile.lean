module

public import BoltzmannBlowup.Spatial.Expansion
public import BoltzmannBlowup.Collision.OriginBound
public import BoltzmannBlowup.Spatial.MVT
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# From frequency asymptotics to a spatial singularity

This specialises the asymptotic estimate (2.9) to velocity zero. Its
normalisation constant incorporates the amplitude, the attenuation
integral and the radial factor 1/(1−q). Continuity of the chosen
representative controls the value at all stencil points on each slab.
The uniform upper bound on the gain is negligible on the logarithmic
scale. The equation then supplies the derivative expansion with the
correct sign for either parity of the stencil.

§2.8, `eq:difference` (2.10). Main declarations `samples_near_focus`,
`expansion_of_axis_profile` and `spatial_unbounded_of_profile`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace BoltzmannBlowup

/-- The positive scale multiplying the coefficient in (2.9). -/
def profileScale (C τ : ℝ) : ℝ :=
  C * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)

/-- The growth used to dominate bounded gain, even for arbitrarily small C. -/
theorem profileScale_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (profileScale C) (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun τ : ℝ => Real.log (τ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 9 / 10)).comp h).const_mul_atTop hC

/-- The same gas translated by r along the first coordinate, so the origin
quantities of `Collision.Origin` evaluate the collision terms at r e₁. -/
def axisShift (f : Gas) (r : ℝ) : Gas :=
  fun t x v => f t (x + EuclideanSpace.single (0 : Fin 3) r) v

/-- Powered radial cutoff on the j-th line in (2.9). -/
def axisCoefficient (k : Kernel) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (1 / (1 + widthExponent k)) ^ (1 - 9 / 10 : ℝ)
  else (b / widthExponent k) ^ (1 - 9 / 10 : ℝ)

/-- Frequency profile (2.9) at v = 0 uniformly on the moving slabs. -/
def AxisFrequencyProfile (k : Kernel) (f : Gas) (C : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / spatialIndex k → ∀ η : ℝ, 0 < η →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ j ≤ differenceOrder k,
      |frequency k (axisShift f (j * τ ^ b)) t / profileScale C τ -
        axisCoefficient k b j| ≤ η

/-- Pointwise equation at v = 0 along the first axis. -/
def AxisEquation (k : Kernel) (f : Gas) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ,
    HasDerivAt (fun s => firstAxisTrace f s r)
      (originGain k (axisShift f r) t -
        firstAxisTrace f t r * frequency k (axisShift f r) t) t

/-- All finitely many sample values approach the central trace uniformly in
time. The function is only required to be continuous at the focus itself. -/
theorem samples_near_focus {u : ℝ → ℝ → ℝ}
    (hu : ContinuousAt (fun z : ℝ × ℝ => u z.1 z.2) (1, 0)) {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) (m : ℕ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ j ≤ m,
      |lineSamples u b τ j t - u 1 0| ≤ η := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hu η hη
  have hpow : Tendsto (fun τ : ℝ => τ ^ b) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun τ : ℝ => τ ^ b) := Real.continuous_rpow_const hb.le
    simpa only [Real.zero_rpow hb.ne'] using
      (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  have hm : Tendsto (fun τ : ℝ => (m : ℝ) * τ ^ b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (m : ℝ)
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  filter_upwards [hsmall, hm.eventually (gt_mem_nhds hδ), eventually_mem_nhdsWithin]
    with τ hτ hmax hp
  change 0 < τ at hp
  intro t ht j hj
  have hstep := Real.rpow_pos_of_pos hp b
  have hj' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j : ℝ) ≤ m) hstep.le
  have hz : dist (t, (j : ℝ) * τ ^ b) (1, 0) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith only [ht.1, hτ]
    · linarith only [ht.2, hδ, hp]
    · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hstep.le)]
      exact hj'.trans_lt hmax
  have h := hc hz
  rw [Real.dist_eq] at h
  exact h.le

private theorem rescale_profile {ν c L η : ℝ} (hL : 0 < L)
    (h : |ν / L - c| ≤ η) : |ν - L * c| ≤ η * L := by
  have he : ν - L * c = (ν / L - c) * L := by
    rw [sub_mul, div_mul_cancel₀ _ hL.ne', mul_comm c]
  rw [he, abs_mul, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_right h hL.le

/-- The equation and (2.9) on v = 0 imply the expansion needed for the
finite-difference argument. No a priori derivative estimate is assumed. -/
theorem expansion_of_axis_profile (k : Kernel) (f : Gas) {C M : ℝ}
    (hC : 0 < C) (hprofile : AxisFrequencyProfile k f C) (heq : AxisEquation k f)
    (hpos : 0 < firstAxisTrace f 1 0)
    (hcont : ContinuousAt (fun z : ℝ × ℝ => firstAxisTrace f z.1 z.2) (1, 0))
    (hgain : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ, |originGain k (axisShift f r) t| ≤ M) :
    SpatialExpansion k (firstAxisTrace f) := by
  intro b hb hu
  let A := (1 / (1 + widthExponent k)) ^ (1 - 9 / 10 : ℝ)
  let B := (b / widthExponent k) ^ (1 - 9 / 10 : ℝ)
  let F := firstAxisTrace f 1 0
  let δ := (A - B) / 448
  have hF : 0 < F := hpos
  have ha : 0 < widthExponent k := by linarith only [(width_range k).1]
  have hgap : B < A := (profile_cutoff_gap k hb hu).2.2
  have hB : 0 ≤ B := Real.rpow_nonneg (div_pos hb ha).le _
  have hA : A ≤ 1 := by
    unfold A
    refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
    exact (div_le_iff₀ (by linarith only [ha] : 0 < 1 + widthExponent k)).mpr
      (by linarith only [ha])
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hscale := profileScale_atTop hC
  have hg : Tendsto (fun τ => δ * F * profileScale C τ) (𝓝[>] 0) atTop :=
    hscale.const_mul_atTop (mul_pos hδ hF)
  have hv := samples_near_focus (u := firstAxisTrace f) hcont hb
    (mul_pos hδ hF) (differenceOrder k)
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  refine parallel_expansion_of_sample_control (u := firstAxisTrace f)
    hgap ((abs_of_nonneg (hB.trans hgap.le)).le.trans hA)
    ((abs_of_nonneg hB).le.trans (hgap.le.trans hA)) hF zero_lt_one ?_
  filter_upwards [hsmall, eventually_mem_nhdsWithin, hv, hprofile b hb hu δ hδ,
    hscale.eventually (eventually_ge_atTop 1), hg.eventually (eventually_ge_atTop M)]
    with τ hs ht hvalue hfreq hL hM
  change 0 < τ at ht
  have htime (s : ℝ) (hs' : s ∈ Icc (1 - τ) (1 - τ / 2)) : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hs, hs'.1], by linarith only [ht, hs'.2]⟩
  let r : ℕ → ℝ := fun j => j * τ ^ b
  let g : ℕ → ℝ → ℝ := fun j s =>
    originGain k (axisShift f (r j)) s -
      firstAxisTrace f s (r j) * frequency k (axisShift f (r j)) s
  have hsample (s : ℝ) (hs' : s ∈ Ioo (1 - τ) (1 - τ / 2)) (j : ℕ)
      (hj : j ≤ differenceOrder k) :
      SampleControl (lineSamples (firstAxisTrace f) b τ j s) (g j s) F
        (profileScale C τ) (axisCoefficient k b j) δ := by
    have hs'' : s ∈ Icc (1 - τ) (1 - τ / 2) := ⟨hs'.1.le, hs'.2.le⟩
    have hL' : 0 < profileScale C τ := zero_lt_one.trans_le hL
    refine ⟨frequency k (axisShift f (r j)) s, originGain k (axisShift f (r j)) s,
      rfl, ?_, ?_, ?_⟩
    · exact (hvalue s hs'' j hj).trans (by linarith only [mul_pos hδ hF])
    · exact (rescale_profile hL' (hfreq s hs'' j hj)).trans
        (by linarith only [mul_pos hδ hL'])
    · exact (hgain s (htime s hs'') (r j)).trans (by rw [← mul_assoc]; exact hM)
  refine ⟨profileScale C τ, hL, g, fun j _ s hs' => heq s (htime s hs') (r j), ?_, ?_⟩
  · exact fun s hs' => hsample s hs' 0 (Nat.zero_le _)
  · intro s hs' j hj hj'
    have h := hsample s hs' j hj'
    rw [axisCoefficient, ite_eq_right hj.ne'] at h
    exact h

/-- The prescribed stencil derivative diverges near the focus once
(2.9) and the indicated regularity and pointwise estimates hold.
The static integrability theorem used for (1.3) controls the gain
at all points of this stencil. -/
theorem spatial_unbounded_of_profile (k : Kernel) (f : Gas) {C d : ℝ}
    (hC : 0 < C) (hprofile : AxisFrequencyProfile k f C) (heq : AxisEquation k f)
    (hpos : 0 < firstAxisTrace f 1 0)
    (hcont : ContinuousAt (fun z : ℝ × ℝ => firstAxisTrace f z.1 z.2) (1, 0))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0))
    (hub : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Vel, Measurable (f t x) ∧
      (∀ w, 0 ≤ f t x w) ∧ (∀ w, f t x w ≤ 2 * d * profile k w)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| := by
  refine spatial_unbounded_of_smooth k f
    (expansion_of_axis_profile k f (M := (2*d)^2 *
      ∫ z, gainIntegrand k (profile k) z ∂collisionMeasure)
      hC hprofile heq hpos hcont ?_) hs
  intro t ht r
  obtain ⟨hm, hn, hu⟩ := hub t ht (0 + EuclideanSpace.single (0 : Fin 3) r)
  have hp : 0 ≤ originGain k (axisShift f r) t := by
    unfold originGain
    apply integral_nonneg
    intro z
    exact mul_nonneg (speed_nonneg k z.1) (mul_nonneg (hn _) (hn _))
  rw [abs_of_nonneg hp]
  exact (origin_gain_bound k (axisShift f r) (t := t) (d := d) (static_gain_integrable k) hm hn hu).2

end BoltzmannBlowup
