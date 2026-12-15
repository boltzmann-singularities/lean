module

public import BoltzmannBlowup.Fluid.GapEnergy.Bootstrap
public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveView

/-!
# Uniform velocity bounds by H² embedding

For `sec:regular` §2.2 the spatial embedding initially gives an estimate
at almost every position. Continuous dependence of the integrand on
position implies lower semicontinuity of the squared velocity norm,
so the same bound holds at every position, including the origin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

variable {ε S T B D t c : ℝ} {e g a w r : Gas}

/-- The exact spatial energy bounds every velocity slice of the given
smooth representative. -/
theorem slice (he : Controlled S e B) (ht : t ∈ Icc 0 S) (x : Vel) :
    SquareBound volume (e t x) (H2.pointConstant * E e t ^ 2) := by
  have hl : ([] : List (Fin 3)).length ≤ 6 := by decide
  have h (x : Vel) := he.square_slice hl ht x
  refine ⟨(h x).meas,(h x).int,?_⟩
  have hbound := (derivatives_represents he ht).velocity_bound
  rw [(derivatives_valid he ht).graph_norm] at hbound
  have hd : ∀ᵐ y, (∫ v, e t y v ^ 2) ≤ H2.pointConstant * E e t ^ 2 :=
    hbound.mono fun _ hy => hy.le
  by_contra! hgt
  have hlow := lower_square (μ := volume) (f := e t) (D := univ)
    (fun v => (he.smooth t ht v).continuous.continuousOn) (fun y _ => (h y).int)
    (mem_univ x) (sub_pos.mpr hgt)
  rw [nhdsWithin_univ] at hlow
  obtain ⟨y,hy,hm⟩ := mem_closure_iff_nhds.mp ((volume.dense_of_ae hd) x) _ hlow
  exact hm.not_gt (by simpa only [mem_ofPred_eq,sub_sub_cancel] using hy)

/-- Coefficient of the squared error for a fixed time horizon, spectral gap,
profile bound, and Taylor bound per derivative. -/
def factor (S c B D : ℝ) : ℝ :=
  stability S c (energyCoefficient B) (Fintype.card H2.Index * D)

/-- A bound on the squared velocity norm of the exact fluctuation. -/
def uniform (B : ℝ) : ℝ := 2 * (H2.pointConstant +
  H2.pointConstant * (Fintype.card H2.Index * B))

/-- Positivity of the comparison coefficient. -/
theorem factor_pos (S c B : ℝ) (hD : 0 ≤ D) : 0 < factor S c B D :=
  stability_pos _ _ _ (by positivity)

/-- Nonnegativity of the uniform bound. -/
theorem uniform_nonneg (hB : 0 ≤ B) : 0 ≤ uniform B := by
  have := H2.pointConstant_nonneg
  unfold uniform
  positivity

/-- The bootstrap condition holds for every sufficiently small positive ε. -/
theorem factor_small (S c B D : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), factor S c B D * ε ^ 2 ≤ 1 := by
  have h : Tendsto (fun ε => factor S c B D * ε ^ 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (he.pow 2).const_mul (factor S c B D)
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h₁ => h₁.le

/-- A priori estimates on every subinterval of classical existence.
The preliminary smoothness constants of the gas do not enter the result. -/
theorem Profile.estimates (h : Profile ε S B a w r) (hε : 0 < ε)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c) (hgap : Gap c)
    (hT : T ≤ S) (hg : Fluctuation ε T g) (hi : InitialError (D * ε^2) (g 0) (a 0))
    (hs : factor S c B D * ε ^ 2 ≤ 1) (ht : t ∈ Icc 0 T) :
    E (g - a) t ^ 2 ≤ factor S c B D * ε ^ 2 ∧
      ∀ x, SquareBound volume (g t x) (uniform B) ∧
        SquareBound volume (fun v => g t x v - a t x v)
          (H2.pointConstant * factor S c B D * ε ^ 2) := by
  have h' := h.mono hT
  have hi' := initial_bound hi
  have he := (h'.differential hgap hε hg).gronwall hε hc (energyCoefficient_pos B)
    (show 0 ≤ Fintype.card H2.Index * D from by positivity) hT hi' hs t ht
  refine ⟨he,fun x => ?_⟩
  obtain ⟨_,hf⟩ := hg.controlled
  have hp := H2.pointConstant_nonneg
  have hw := (slice (hf.sub h'.coeff) ht x).widen
    (mul_le_mul_of_nonneg_left he hp)
  refine ⟨?_,hw.widen (mul_assoc _ _ _).symm.le⟩
  have hA := pow_le_pow_left₀ (show 0 ≤ E a t from length_nonneg _)
    (E_bound h'.coeff ht) 2
  rw [Real.sq_sqrt (by positivity)] at hA
  have hv := (slice h'.coeff ht x).widen (mul_le_mul_of_nonneg_left hA hp)
  have hx := hw.widen (mul_le_of_le_one_right hp hs)
  simpa only [uniform,Pi.sub_apply,sub_add_cancel] using hx.add hv

end BoltzmannBlowup.Fluid.GapEnergy
