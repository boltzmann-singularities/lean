module

public import BoltzmannBlowup.Fluid.FocusTrace.Endpoint

/-!
# Joint divergence at the isolated singularity

At fixed ε, the mild phase density is continuous through the focus.
Fatou's inequality then gives more than the central divergence in
`th:main` (iv). Along every approach in space and time up to T, the
moments which are infinite at the single exceptional point go to
infinity through finite values.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

variable {T U ε B : ℝ} {j : ℕ} {b : Bool} {F : Gas}

/-- Approach to the point (T,0) through the closed physical slab with
that single point removed. -/
def approach (T : ℝ) : Filter (ℝ × Vel) :=
  𝓝[{z : ℝ × Vel | z.1 ∈ Icc 0 T ∧ (z.1 ≠ T ∨ z.2 ≠ 0)}] (T,0)

private theorem fatou_infinite {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Vel → ℝ} {g : Vel → ℝ}
    (hi : ∀ᶠ i in l, Integrable (f i) ∧ ∀ v, 0 ≤ f i v)
    (hc : ∀ v, Tendsto (fun i => f i v) l (𝓝 (g v)))
    (ht : (∫⁻ v, ENNReal.ofReal (g v)) = ⊤) : Tendsto (fun i => ∫ v, f i v) l atTop := by
  classical
  by_cases hl : l.NeBot
  swap
  · rw [not_neBot.mp hl]
    exact tendsto_bot
  let q (i : ι) := if Integrable (f i) then f i else (0 : Vel → ℝ)
  have hq (i : ι) : Integrable (q i) := by
    by_cases h : Integrable (f i)
    · simpa only [q,ite_eq_left h] using h
    simp only [q,ite_eq_right h,integrable_zero]
  have hlim (v : Vel) : liminf (fun i => ENNReal.ofReal (q i v)) l = ENNReal.ofReal (g v) := by
    refine (ENNReal.tendsto_ofReal ((hc v).congr' ?_)).liminf_eq
    filter_upwards [hi] with i h using (by simp only [q,ite_eq_left h.1])
  have hle := lintegral_liminf_le' (μ := volume) (u := l)
    (f := fun i v => ENNReal.ofReal (q i v))
    (fun i => (hq i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  simp_rw [hlim,ht] at hle
  refine tendsto_atTop.mpr fun M => ?_
  by_contra hf
  have hfreq : ∃ᶠ i in l, ¬ M ≤ ∫ v, f i v := not_eventually.mp hf
  have hlower : ∃ᶠ i in l, (∫⁻ v, ENNReal.ofReal (q i v)) ≤ ENNReal.ofReal M := by
    refine (hfreq.and_eventually hi).mono ?_
    rintro i ⟨h,hf,hp⟩
    simp only [q,ite_eq_left hf]
    rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall hp)]
    exact ENNReal.ofReal_le_ofReal (le_of_not_ge h)
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (hle.trans (liminf_le_of_frequently_le' hlower)))

/-- An infinite endpoint moment forces joint divergence through the
punctured space-time slab. -/
theorem Observed.divergence (h : Observed T b F) (hT : 0 ≤ T) (hU : T ≤ U)
    (hf : Mild.Solution ε T U B F) (hp : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ F t x v)
    (hj : j ≤ 1) (hs : 0 < growth (Pulse.densityPower b) j) :
    Tendsto (fun z : ℝ × Vel => ∫ v, weighted j F z.1 z.2 v) (approach T) atTop := by
  unfold approach
  refine fatou_infinite ?_ ?_ (h.terminal j hs)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨h.finite _ hz.1 _ hz.2 _ hj,fun v =>
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (hp z.1 hz.1 z.2 v)⟩
  intro v
  have hcont : ContinuousOn (fun z : ℝ × Vel => weighted j F z.1 z.2 v)
      (Icc 0 T ×ˢ univ) := by
    have hh : ContinuousOn (fun z : ℝ × Vel => F z.1 z.2 v) (Icc 0 T ×ˢ univ) :=
      hf.continuous.comp (f := fun z : ℝ × Vel => (z.1,z.2,v)) (by fun_prop)
        (fun z hz => ⟨⟨hz.1.1,hz.1.2.trans hU⟩,trivial⟩)
    exact continuousOn_const.mul hh
  exact (hcont (T,0) ⟨⟨hT,le_rfl⟩,trivial⟩).mono fun _ hz => ⟨hz.1,trivial⟩

/-- Joint divergence of the density in the concentrating case. -/
theorem Observed.density_diverges (h : Observed T false F) (hT : 0 ≤ T) (hU : T ≤ U)
    (hf : Mild.Solution ε T U B F) (hp : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ F t x v) :
    Tendsto (Function.uncurry (rho F)) (approach T) atTop := by
  change Tendsto (fun z : ℝ × Vel => ∫ v, F z.1 z.2 v) (approach T) atTop
  simpa only [weighted,pow_zero,one_mul] using
    h.divergence hT hU hf hp (show 0 ≤ 1 by norm_num) (by norm_num [growth,Pulse.densityPower])

/-- Joint divergence of the absolute first moment in both cases. -/
theorem Observed.speed_diverges (h : Observed T b F) (hT : 0 ≤ T) (hU : T ≤ U)
    (hf : Mild.Solution ε T U B F) (hp : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ F t x v) :
    Tendsto (fun z : ℝ × Vel => ∫ v, ‖v‖ * F z.1 z.2 v) (approach T) atTop := by
  simpa only [weighted,pow_one] using h.divergence hT hU hf hp le_rfl (first_growth b)

end BoltzmannBlowup.Fluid.FocusTrace
