module

public import BoltzmannSoft.Plane.Angular.Lebesgue
public import BoltzmannSoft.Plane.Main

/-!
# Remark 4 for the supplied planar scattering density

The dimension-two remark after §2.6 gives `eq:loss` (1.3) for the
planar version of `eq:be` (1.1). The result
`planarFocusingStatement_ae` assumes only unit angular integral and
almost everywhere nonnegativity at one axis. A compact approximation
gives a Borel representative. Rotation and antipodal symmetry transfer
the gain to the original density, so the mild equation holds on every
free line for the same solution.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace BoltzmannSoft.Plane

/-- The planar mild equation on a free line for the raw, possibly
unsymmetrised, density b. The velocity integrals must converge absolutely
at almost every time and the gain and loss are separately integrable. -/
def RawMildLine (k : Kernel) (d T : ℝ) (b : ℝ → ℝ) (f : Gas) (y v : Vel) : Prop :=
  (∀ᵐ s ∂volume.restrict (Icc 0 T),
    Integrable (rawGainFactor k.γ b (f s (y + s • v)) v) collisionMeasure ∧
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f s (y + s • v) w)) ∧
  IntegrableOn (fun s => rawGain k.γ b f s (y + s • v) v) (Icc 0 T) ∧
  IntegrableOn (fun s => f s (y + s • v) v * loss k f s (y + s • v) v) (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, f t (y + t • v) v =
    datum k d y v + ∫ s in Icc 0 t, rawGain k.γ b f s (y + s • v) v -
      f s (y + s • v) v * loss k f s (y + s • v) v

/-- Absolute integrability and the mild identity pass between the two
forms of the planar collision operator. -/
theorem rawMildLine_iff (k : Kernel) {e : Dir} {b : ℝ → ℝ}
    (hb : b =ᵐ[scattering.map (axialCosine e)] k.angular.density) (d T : ℝ)
    (f : Gas) (y v : Vel) :
    RawMildLine k d T b f y v ↔ MildCharacteristic k d T f (y, v) := by
  simp only [RawMildLine, rawGainFactor_integrable_iff k hb, rawGain_eq_gain k hb]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.velocity, h.gain_time, h.loss_time, h.equation⟩⟩

/-- **Remark 4.** A single normalised circular integral, together with
almost everywhere nonnegativity on that circle, is sufficient for the
planar construction. The mild equation uses b itself, and for γ > −1
the same solution continues to every future time. -/
theorem planarFocusingStatement_ae
    (γ : ℝ) (hγ : -2 < γ) (hneg : γ < 0) (T : ℝ) (hT : 1 < T) :
    0 < amplitudeThreshold γ T ∧
    (-1 < γ → ∀ U : ℝ, amplitudeThreshold γ T = amplitudeThreshold γ U) ∧
    ∀ (e : Dir) (b : ℝ → ℝ), (∀ᵐ σ ∂scattering, 0 ≤ b ⟪e.val, σ.val⟫) →
      (∫ σ, b ⟪e.val, σ.val⟫ ∂scattering) = 1 →
    ∃ B : AngularKernel, b =ᵐ[scattering.map (axialCosine e)] B.density ∧
      ∀ d : ℝ, 0 < d → d ≤ amplitudeThreshold γ T →
        let k := parameters hγ hneg T B
        Icc 0 T ⊆ solutionTimes k ∧ (-1 < γ → solutionTimes k = Ici 0) ∧
        (∀ x v, 0 < datum k d x v) ∧
        AnalyticOnNhd ℝ (fun z : Vel × Vel => datum k d z.1 z.2) univ ∧
        ∃ f, FocusingSolution k d f ∧
          ∀ L : ℝ, inTime k L → ∀ y v : Vel, RawMildLine k d L b f y v := by
  obtain ⟨hε, hg, h⟩ := planarFocusingStatement_holds γ hγ hneg T hT
  refine ⟨hε, hg, fun e b hn hb => ?_⟩
  obtain ⟨B, hB⟩ := angular_representative e (b := b) hn hb
  refine ⟨B, hB, fun d hd hs => ?_⟩
  let k := parameters hγ hneg T B
  obtain ⟨ht, hu, hp, ha, _⟩ := h B d hd hs
  exact ⟨ht, hu, hp, ha, focused k d, focused_solution k hd hs, fun L hL y v =>
    (rawMildLine_iff k hB d L _ y v).mpr
      ((focused_fixedPoint k hd hs).characteristic_global L (y, v) hL)⟩

end BoltzmannSoft.Plane
