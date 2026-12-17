module

public import Landau.Conventions
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Change of variables along free characteristics

The spatial shear of §2 and §4.1, `eq:g` (2.1), preserves the product
Lebesgue measure. `measurePreserving_flight_shear` and
`integral_flight_shear` adapt the argument of
`BoltzmannBlowup.Conservation.Transport` (focusing, 7d12bcb).
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

/-- Phase space translation by free transport, as a measurable equivalence. -/
def flightShear (t : ℝ) : Phase ≃ᵐ Phase where
  toFun z := (z.1 + t • z.2, z.2)
  invFun z := (z.1 - t • z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by change Measurable (fun z : Phase => (z.1 + t • z.2, z.2)); fun_prop
  measurable_invFun := by change Measurable (fun z : Phase => (z.1 - t • z.2, z.2)); fun_prop

/-- Free transport preserves phase volume for every real time. -/
theorem measurePreserving_flight_shear (t : ℝ) :
    MeasurePreserving (fun z : Phase => (z.1 + t • z.2, z.2))
      (volume.prod volume) (volume.prod volume) := by
  have hi : MeasurePreserving (@id Vel) volume volume := ⟨measurable_id, Measure.map_id⟩
  have hs : MeasurePreserving (@Prod.swap Vel Vel) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h := hi.skew_product (μc := (volume : Measure Vel)) (μd := volume)
    (g := fun v x => x + t • v) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ (fun v => map_add_right_eq_self volume (t • v)))
  exact hs.comp (h.comp hs)

/-- An integral over the initial position of a characteristic can be taken
over its final position instead. This is valid even before integrability
has been proved. -/
theorem integral_flight_shear (t : ℝ) (F : Phase → ℝ) :
    (∫ z : Phase, F (z.1 + t • z.2, z.2) ∂volume.prod volume) =
    ∫ z, F z ∂volume.prod volume :=
  (measurePreserving_flight_shear t).integral_comp (flightShear t).measurableEmbedding F

/-- The analogous identity for nonnegative extended integrals. -/
theorem lintegral_flight_shear (t : ℝ) (F : Phase → ENNReal) :
    (∫⁻ z : Phase, F (z.1 + t • z.2, z.2) ∂volume.prod volume) =
    ∫⁻ z, F z ∂volume.prod volume :=
  (measurePreserving_flight_shear t).lintegral_comp_emb (flightShear t).measurableEmbedding F

/-- The same shear as a continuous linear map, used for differentiation. -/
def shearCLM (s : ℝ) : Phase →L[ℝ] Phase :=
  let π₁ := ContinuousLinearMap.fst ℝ Vel Vel
  let π₂ := ContinuousLinearMap.snd ℝ Vel Vel
  (π₁ + s • π₂).prod π₂

/-- Evaluation of the shear on a phase vector. -/
@[simp] theorem shearCLM_apply (s : ℝ) (z : Phase) :
    shearCLM s z = (z.1 + s • z.2, z.2) := rfl

/-- The phase norm is the maximum of the two Euclidean norms. -/
theorem norm_shearCLM_apply_le (s : ℝ) (z : Phase) :
    ‖shearCLM s z‖ ≤ (1 + |s|) * ‖z‖ := by
  rw [shearCLM_apply, Prod.norm_def, add_mul, one_mul]
  refine max_le ((norm_add_le _ _).trans ?_) ((norm_snd_le z).trans ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (norm_fst_le z) (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg s))
  · exact le_add_of_nonneg_right (by positivity)

/-- Uniform control of the derivative of a shear. -/
theorem norm_shearCLM_le (s : ℝ) : ‖shearCLM s‖ ≤ 1 + |s| :=
  (shearCLM s).opNorm_le_bound (by positivity) (norm_shearCLM_apply_le s)

end Landau
