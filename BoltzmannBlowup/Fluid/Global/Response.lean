module

public import BoltzmannBlowup.Fluid.Global.Series
public import BoltzmannBlowup.Fluid.Global.Slab
public import BoltzmannBlowup.Fluid.GainCompact.Bilinear
public import BoltzmannBlowup.Fluid.Renormalized.FatouSlice

/-!
# Convergence of the full collision integral

Remark 4 (`sec:conclude`). The velocity gain is bilinear on L¹. For almost
every space-time point, summability of the velocity errors therefore
passes to the gains. This avoids needing any uniform square bound on
the spatial densities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open GainCompact

/-- A summable sequence of velocity errors gives both mass convergence
and almost everywhere convergence of the signed collision response. -/
theorem velocity_limit {f : ℕ → Vel → ℝ} {g : Vel → ℝ} (hi : ∀ i, Integrable (f i))
    (hg : Integrable g) (hs : Summable (fun i => ∫ v, |f i v - g v|)) :
    Tendsto (fun i => mass (f i)) atTop (𝓝 (mass g)) ∧
    ∀ᵐ v, Tendsto (fun i => Q (f i) (f i) v) atTop (𝓝 (Q g g v)) := by
  have ht : Passage.Strong volume f g := ⟨hi,hg,hs.tendsto_atTop_zero⟩
  refine ⟨ht.integral,?_⟩
  obtain ⟨C,hC⟩ := hs.tendsto_atTop_zero.bddAbove_range
  let L := max C 0 + ∫ v, |g v|
  have hg' : (∫ v, |g v|) ≤ L := le_add_of_nonneg_left (le_max_right _ _)
  have hf' (i) : (∫ v, |f i v|) ≤ L := by
    have hq := ((hi i).sub hg).abs
    refine (integral_mono (hi i).abs (hq.add hg.abs) (fun v => ?_)).trans ?_
    · change |f i v| ≤ |f i v - g v| + |g v|
      simpa only [sub_zero] using abs_sub_le (f i v) (g v) 0
    rw [integral_add' hq hg.abs]
    exact add_le_add ((hC (mem_range_self i)).trans (le_max_left _ _)) le_rfl
  have hu : Summable (fun i => ∫ v, |Qplus (f i) (f i) v - Qplus g g v|) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun i => gain_lipschitz_of_mass (hi i) hg (hf' _) hg') (hs.mul_left (2*L))
  have ha := ae_summable (fun i => ((hi i).sub hg).abs) (fun _ _ => abs_nonneg _) hs
  have hb := ae_summable (fun i =>
    ((integrable_gain (hi i) (hi i)).sub (integrable_gain hg hg)).abs)
    (fun _ _ => abs_nonneg _) hu

  filter_upwards [ha,hb] with v h₁ h₂
  have ht₁ : Tendsto (fun i => f i v) atTop (𝓝 (g v)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact h₁.tendsto_atTop_zero
  have ht₂ : Tendsto (fun i => Qplus (f i) (f i) v) atTop (𝓝 (Qplus g g v)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact h₂.tendsto_atTop_zero
  simp only [Mild.Q_self]
  exact ht₂.sub (ht₁.mul ht.integral)

/-- The sequence realizing the pointwise collision limit may be chosen
independently of the time interval. -/
theorem Approximation.response {ε : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ}
    {F : ℕ → Gas} {G : Gas} (h : Approximation ε f a F) (hl : Limit f F G) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CollisionLimit (F ∘ σ) G := by
  obtain ⟨σ,hσ,hs⟩ := h.summable_velocity hl
  have he (U : ℝ) (hU : 0 ≤ U) : ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x,
      Tendsto (fun i => rho (F (σ i)) t x) atTop (𝓝 (rho G t x)) ∧
      ∀ᵐ v, Tendsto (fun i => Q (F (σ i) t x) (F (σ i) t x) v) atTop (𝓝 (Q (G t x) (G t x) v)) := by
    filter_upwards [hs U hU,ae_restrict_mem measurableSet_Icc] with t ht hT
    filter_upwards [ht,Passage.collision_of_entropy (h.limit_slice hl hT.1)] with x hx hi
    exact velocity_limit (fun i => (h.velocity (σ i) hT.1 x).integrable) hi.1 hx
  exact ⟨σ,hσ,fun U hU => (he U hU).mono fun _ ht => ht.mono fun _ hx => hx.1,
    fun U hU => (he U hU).mono fun _ ht => ht.mono fun _ hx => hx.2⟩

end Global

end BoltzmannBlowup.Fluid
