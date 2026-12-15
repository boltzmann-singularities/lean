module

public import BoltzmannBlowup.Torus.Conservation.Continuity
public import BoltzmannBlowup.Torus.Global.Continuation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary facts about the slab solution

Consequences of the sandwich `eq:sandwich` (2.8) recorded in `slabSol_spec`:
the profile bound `f ≤ C ε B(V)` of `theo:main`, the density bound
`ρ_f ≲ ε K(t)` off the focusing time, the divergence of the density at the
origin, the initial value, strict positivity and a uniform sup bound
`f ≤ C ε` on `[0,2]`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- `f ≤ C ε B(V)` on `[0,2]`, with `C` independent of the amplitude. -/
theorem slab_profile : ∃ C : ℝ, ∀ d : ℝ, 0 < d → d ≤ ε₁ →
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, slabSol d t x v ≤ C * d * B v := by
  obtain ⟨C, hC, hW⟩ := W_le_B
  refine ⟨2 * C, fun d hd hds t ht x v => ?_⟩
  have h1 := ((slabSol_spec hd hds).2.2.2.2 t ht x v).2.1
  calc slabSol d t x v ≤ 2 * d * W t x v := h1
    _ ≤ 2 * d * (C * B v) := mul_le_mul_of_nonneg_left (hW t x v) (by positivity)
    _ = 2 * C * d * B v := by ring

/-- `ρ_f ≤ C ε K(t)` off the focusing time. -/
theorem slab_density {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x,
      ρ (slabSol d) t x ≤ M t ∧ ∫⁻ w, ENNReal.ofReal (slabSol d t x w) ≤ ENNReal.ofReal (M t) := by
  obtain ⟨C, hC, hden⟩ := density_estimate
  obtain ⟨hb, -, -, -, hbd⟩ := slabSol_spec hd hds
  refine ⟨fun t => 2 * d * C * K t, (K_integrableOn.const_mul (2 * d * C)), fun t ht h1 x => ?_⟩
  have hlin : ∫⁻ w, ENNReal.ofReal (slabSol d t x w) ≤ ENNReal.ofReal (2 * d * C * K t) := by
    calc ∫⁻ w, ENNReal.ofReal (slabSol d t x w)
        ≤ ∫⁻ w, ENNReal.ofReal (2 * d) * ENNReal.ofReal (W t x w) :=
          lintegral_mono fun w => by
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hbd t ht x w).2.1
      _ = ENNReal.ofReal (2 * d) * ∫⁻ w, ENNReal.ofReal (W t x w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * d) * ENNReal.ofReal (C * K t) := by gcongr; exact hden t ht h1 x
      _ = ENNReal.ofReal (2 * d * C * K t) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (2 * d)]
  refine ⟨?_, hlin⟩
  have hm : Measurable (slabSol d t x) :=
    hb.comp (by fun_prop : Measurable (fun w : Vel => (t, x, w)))
  rw [ρ, density, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun w => (hbd t ht x w).1) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by have := K_nonneg t; positivity) hlin

/-- The density at the origin tends to `+∞` as `t ↑ 1`. -/
theorem slab_density_atTop {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    Tendsto (fun t => ρ (slabSol d) t 0) (𝓝[<] 1) atTop := by
  obtain ⟨-, -, -, -, hbd⟩ := slabSol_spec hd hds
  have hball := slabSol_wball hd hds
  refine density_tendsto_atTop hd (Real.exp_pos (-(Cs * d))) (fun t ht w => ?_) (fun t ht => ?_)
  · exact (hbd t ⟨ht.1, by linarith [ht.2]⟩ 0 w).2.2.1
  · have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
    exact (W_slice_integrable ht2 (ne_of_lt ht.2) 0).const_mul (2 * d) |>.mono'
      ((hball.1.comp (show Measurable (fun w : Vel => (t, (0 : Vel), w)) by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hball.2 t 0 w).1]
        exact (hball.2 t 0 w).2)

/-- The slab solution takes the datum at time zero. -/
theorem slabSol_zero {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (x v : Vel) :
    slabSol d 0 x v = datum d x v := by
  obtain ⟨-, hfix, -⟩ := slabSol_spec hd hds
  rw [← hfix, slabMap_eq _ _ (show (0 : ℝ) ∈ Icc 0 2 by norm_num)]
  simp [attenuation, integratedGain]

/-- Strict positivity on `[0,2]`. -/
theorem slab_pos {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 < slabSol d t x v :=
  fun _ ht x v => slabSol_pos hd hds ht x v

/-- The uniform bound `f ≤ C ε` on `[0,2]`. -/
theorem slab_le_const : ∃ C : ℝ, ∀ d : ℝ, 0 < d → d ≤ ε₁ → ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
    slabSol d t x v ≤ C * d := by
  obtain ⟨C, hC, hW⟩ := W_bounded
  refine ⟨2 * C, fun d hd hds t ht x v => ?_⟩
  have h1 := ((slabSol_spec hd hds).2.2.2.2 t ht x v).2.1
  nlinarith [hW t x v]

end BoltzmannBlowup.Torus
