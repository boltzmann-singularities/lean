module

public import BoltzmannBlowup.Fluid.Current.Incoming
public import BoltzmannBlowup.Fluid.UniformMoment.Basic

/-!
# Uniform cost of the current and density errors

For (6.1)–(6.2), `eq:error` and `eq:rho`, fix the coefficients before the
temperature amplitude and before either cutoff of the pulse series.
The estimates hold also on a finite sum containing no shells.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Current

open Perturb

/-- Current and density estimates with a common constant for (6.1)–(6.2). -/
structure Estimates (ε T C : ℝ) (H F : Gas) : Prop where
  /-- The current of the gas takes values in the energy space on each earlier slice. -/
  mem : ∀ t ∈ Ico 0 T, MemX (current ε F t)
  /-- The derivative of the current error is uniformly controlled. -/
  gradient : ∀ t ∈ Ico 0 T,
    gradNorm (current ε F t - leading ε T t • current ε H t) ≤ C
  /-- The rescaled cost in the full Euclidean gradient norm. -/
  error : ∀ t ∈ Ico 0 T,
    MatrixNorm.full (Rough.classical (rescale (ell T t)
      (current ε F t - leading ε T t • current ε H t))) ≤ C * Real.sqrt (ell T t)
  /-- The weak time singularity of the density error. -/
  density : ∀ t ∈ Ico 0 T, ∀ x i,
    |fderiv ℝ (rho F t - leading ε T t • rho H t) x (axis i)| ≤
      C * timeScale T t ^ (-(1 : ℝ) / 16)

variable {ε T U B K D : ℝ} {G : ℝ → Gas}

/-- Choose the constant from the regular family and the common derivative
and moment estimates. There is no dependence on the particular gas. -/
theorem estimates (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hg : Regular.RegularFamily ε U G) (hK : 0 < K) (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ {a B c δ : ℝ} {b : Bool} {H F : Gas},
      a ∈ Regular.parameters ε → 0 ≤ B → Pulse.Bounds ε T δ b H → Free ε T H →
      Mild.Perturbation ε T U B c δ b (G a) H F → Classical.Regularity ε T F →
      UniformPerturb.Bounds ε T K (G a) H F → UniformMoment.Bounds ε T U D (G a) H F →
      Estimates ε T C H F := by
  obtain ⟨L,hL,hl⟩ := uniform_defect hg hU hD hK hK
  obtain ⟨R,hR,hr⟩ := uniform_gradient ε hL
  obtain ⟨A,hA,ha⟩ := density_control hε hT hL
  obtain ⟨P,hP,hp⟩ := rescaled_error hR
  refine ⟨R+A+P,by positivity,fun {a B c δ b H F} hb hB hH hh hm hf ho hi => ?_⟩
  have hd := hl hb ho.output (fun t ht => (hi.integrated t ht).2.2) ho.remainder_bound ho.error
  have h₁ (t) (ht : t ∈ Ico 0 T) := classical_slice hf ht
  have he := hr hd h₁ hh.slice
    (fun t ht => current_six hε ht hU hB hH hm hi.toIntegrated (h₁ t ht)) hh.mem
  refine ⟨fun t ht => ?_,fun t ht => (he t ht).2.trans (by linarith),
    fun t ht => ?_,fun t ht x i => ?_⟩
  · have hm' := (he t ht).1.add ((hh.mem t ht).smul (leading ε T t))
    rwa [sub_add_cancel] at hm'
  · have hs : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    obtain ⟨hs₁,hs₂⟩ := hp hs (he t ht).1 (he t ht).2
    exact hs₁.trans (hs₂.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
  · rw [rho_defect (h₁ t ht) (hh.slice t ht)]
    exact (ha t ht _ (hd i t ht) x).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Gain.timeScale_pos ht.2.ne).le _))

end BoltzmannBlowup.Fluid.Current
