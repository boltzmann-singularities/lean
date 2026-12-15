module

public import BoltzmannBlowup.Fluid.Current.Velocity
public import BoltzmannBlowup.Fluid.Current.Pairing
public import BoltzmannBlowup.Fluid.Current.Matching

/-!
# Profile matching and the density derivative estimate

This completes the velocity moment argument in §6 (`eq:match`,
`eq:rho`). The theorem `comparison` gives both bounds directly from
the regularity, attenuation and integrated estimates. The current
used in the proof is the entire velocity moment, without applying
a projection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Perturb

/-- The gradient comparison constant depends only on ε and the
coefficient controlling the two pieces of the derivative error. -/
theorem uniform_gradient (ε : ℝ) {C : ℝ} (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ {T : ℝ} {F H : Gas},
      (∀ i t, t ∈ Ico 0 T → Control ε T t (defect ε T H F i t) C) →
      (∀ t ∈ Ico 0 T, Slice F t) → (∀ t ∈ Ico 0 T, Slice H t) →
      (∀ t ∈ Ico 0 T, MemLp (current ε F t) 6 volume) →
      (∀ t ∈ Ico 0 T, MemX (current ε H t)) → ∀ t ∈ Ico 0 T,
        MemX (current ε F t - leading ε T t • current ε H t) ∧
        gradNorm (current ε F t - leading ε T t • current ε H t) ≤ D := by
  obtain ⟨B, hB, hb⟩ := controlled_moment ε hC
  refine ⟨3 * B, by positivity, fun {T F H} hd hf hh hs hm t ht => ?_⟩
  let E := current ε F t - leading ε T t • current ε H t
  have hE : ContDiff ℝ ∞ E :=
    ((hf t ht).current_smooth ε).sub (contDiff_const.smul (hm t ht).1)
  have h₁ : MemLp E 6 volume := (hs t ht).sub ((hm t ht).2.1.const_smul _)
  have h₂ (i : Fin 3) : MemLp (spatialDerivative i E) 2 volume ∧
      (eLpNorm (spatialDerivative i E) 2 volume).toReal ≤ B := by
    refine hb T t _ _ (hd i t ht) (defect_measurable (hf t ht) (hh t ht) ε T i) ?_
      (fun x => current_defect (hf t ht) (hh t ht) ε T x i)
    exact (hE.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨⟨hE, h₁, fun i => (h₂ i).1⟩, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, B := Finset.sum_le_sum fun i _ => (h₂ i).2
    _ = 3 * B := by simp

/-- Uniform gradient estimate for the difference of the full current
and the free current with its homogeneous compensation factor. -/
theorem gradient_estimate {ε T C : ℝ} {F H : Gas}
    (hC : 0 < C) (hd : ∀ i t, t ∈ Ico 0 T → Control ε T t (defect ε T H F i t) C)
    (hf : ∀ t ∈ Ico 0 T, Slice F t) (hh : ∀ t ∈ Ico 0 T, Slice H t)
    (hs : ∀ t ∈ Ico 0 T, MemLp (current ε F t) 6 volume)
    (hm : ∀ t ∈ Ico 0 T, MemX (current ε H t)) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T,
      MemX (current ε F t - leading ε T t • current ε H t) ∧
      gradNorm (current ε F t - leading ε T t • current ε H t) ≤ D := by
  obtain ⟨D,hD,he⟩ := uniform_gradient ε hC
  exact ⟨D,hD,he hd hf hh hs hm⟩

/-- The comparison needs only the pointwise pulse bounds, the moment
slices, current membership and the free matching limit. -/
theorem comparison_of_free {ε T U V B c δ a : ℝ} {u : Field} {b : Bool}
    {G : ℝ → Gas} {H F : Gas} (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hV : T ≤ V)
    (hB : 0 ≤ B) (hu : Profile T u) (hg : Regular.RegularFamily ε V G)
    (ha : a ∈ Regular.parameters ε) (hh : Pulse.Bounds ε T δ b H)
    (h₂ : ∀ t ∈ Ico 0 T, Slice H t) (hmem : ∀ t ∈ Ico 0 T, MemX (current ε H t))
    (hlim : Tendsto (fun t => xNorm (rescale (ell T t) (current ε H t - u t))) (𝓝[<] T) (𝓝 0))
    (hm : Mild.Perturbation ε T U B c δ b (G a) H F) (hf : Classical.Regularity ε T F)
    (ho : Perturb.Output ε T (G a) H F)
    (hi : Moments.Integrated T (G a) (Mild.remainder ε T (G a) H F)) :
    Output ε T u H F := by
  have h₁ : ∀ t ∈ Ico 0 T, Slice F t := fun _ ht => classical_slice hf ht
  obtain ⟨C, hC, hd⟩ := defect_control hg ha hV ho hi
  obtain ⟨D, hD, he⟩ := gradient_estimate hC hd h₁ h₂
    (fun t ht => current_six hε ht hU hB hh hm hi (h₁ t ht))
    hmem
  refine ⟨?_, ⟨D, hD, fun t ht => (he t ht).2⟩,
    matching_of_free hT hu hmem hlim he, fun t ht => (h₁ t ht).rho_smooth,
    density_estimate hε hT h₁ h₂ hC hd⟩
  intro t ht
  have h := (he t ht).1.add ((hmem t ht).smul (leading ε T t))
  rwa [sub_add_cancel] at h

/-- The full, unprojected current matches the prescribed profile, and
the gradient of the compensated density error obeys (6.2). -/
theorem comparison : Comparison := by
  intro ε T U V B c δ a u d G H F hε hT hU hV hB _ hu hg ha hh hm hf ho hi
  exact comparison_of_free hε hT hU hV hB hu hg ha hh.toBounds
    (fun _ ht => pulse_slice hh ht.2) (fun _ ht => hh.current_mem _ ht.2) hh.matching hm hf ho hi

end BoltzmannBlowup.Fluid.Current
