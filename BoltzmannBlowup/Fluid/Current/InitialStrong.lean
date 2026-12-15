module

public import BoltzmannBlowup.Fluid.Current.InitialEnergy

/-!
# Strong convergence of the initial velocity moments

For Remark 4 of `sec:conclude`, the entropy matching of part (i) in
`th:main` and the convergence in compact tests imply strong initial
L² preparation. We prove this first for the square-root perturbation
in `GlobalFamily.initial_strong`, then for the linear momentum in
`GlobalFamily.initial_velocity`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open LerayEntropy

variable {e : ℕ → ℝ} {F G : ℕ → Gas} {T : ℝ} {u : Field}

private theorem mode_pairing (hT : 0 < T) (hu : NS T u) {f : Phase → ℝ}
    (hf : MemLp f 2 (volume.prod volume)) :
    4 * (∫ z, f z * initialMode u z ∂volume.prod volume) =
      ∑ j : Fin 3, ∫ x, u 0 x j * momentum (fun v => f (x,v)) j := by
  have hi (j : Fin 3) (_hj : j ∈ Finset.univ) :
      Integrable (fun z => f z * (u 0 z.1 j * (2 * sqrtM z.2 * z.2 j)))
        (volume.prod volume) :=
    hf.integrable_mul (phase_tensor (initial_component hT hu j).2.2 (momentum_mem j))
  have h (z : Phase) : 4 * (f z * initialMode u z) =
      ∑ j : Fin 3, f z * (u 0 z.1 j * (2 * sqrtM z.2 * z.2 j)) := by
    rw [mul_left_comm, mode_sum, Finset.mul_sum]
  rw [← integral_const_mul]
  simp_rw [h]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentum_pairing hf (initial_component hT hu i).2.2 i]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

/-- The cross term with the initial mode receives exactly the fluid
kinetic energy required for sharpness in the entropy estimate. -/
theorem GlobalFamily.initial_pairing (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) :
    Tendsto (fun n => 4 * (∫ z, fluct (e n) (G n) 0 z.1 z.2 * initialMode u z
      ∂volume.prod volume)) atTop (𝓝 (∫ x, ‖u 0 x‖^2)) := by
  have hlim (j : Fin 3) : Tendsto
      (fun n => ∫ x, u 0 x j * momentum (fluct (e n) (G n) 0 x) j)
      atTop (𝓝 (∫ x, u 0 x j ^ 2)) := by
    obtain ⟨hc,hk,_⟩ := initial_component hT hu j
    simpa only [sq] using hF.initial_momentum hT hu hc hk j
  obtain ⟨_, _, ha⟩ := hF.family hT
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (f := fun i x => u 0 x i ^ 2)
    (fun i _ => (initial_component hT hu i).2.2.integrable_sq)]
  exact (tendsto_finsetSum Finset.univ (fun j _ => hlim j)).congr
    (fun n => (mode_pairing hT hu (ha.fluct_slice n le_rfl).memLp).symm)

/-- Strong phase L² convergence of the initial square-root fluctuations. -/
theorem GlobalFamily.initial_strong (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) :
    Tendsto (fun n => ∫ z, (fluct (e n) (G n) 0 z.1 z.2 - initialMode u z)^2
      ∂volume.prod volume) atTop (𝓝 0) := by
  let C := ∫ z, cubicWeight u z ∂volume.prod volume
  let E := ∫ x, ‖u 0 x‖^2
  have hc := ((hF.entropy hT).add ((hF.small.const_mul 64).mul_const C))
  have hh := ((hc.sub (hF.initial_pairing hT hu)).add_const (2 * (E/4))).const_mul 2
  rw [show 2 * ((E/2 + 64*0*C - E) + 2 * (E/4)) = 0 by ring] at hh
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hh
  have h := initial_budget hT hu (hF.global_solution n 0 le_rfl)
  dsimp only [Function.uncurry] at h
  rw [mode_energy hT hu] at h
  unfold E C
  linarith only [h]

private theorem mode_momentum (w : Vel) (j : Fin 3) :
    momentum (tangentMode w) j = w j := by
  have h (v : Vel) : 2 * sqrtM v * tangentMode w v * v j =
      ⟪v,w⟫ * ⟪v, axis j⟫ * M v := by
    rw [tangentMode, Expansion.inner_axis, ← sqrtM_sq]
    ring
  simp_rw [momentum, h, integral_inner_mul_inner_mul_M, Expansion.inner_axis]

private theorem momentum_sub {f g : Vel → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (j : Fin 3) :
    momentum (f - g) j = momentum f j - momentum g j := by
  have hi {k : Vel → ℝ} (hk : MemLp k 2 volume) :
      Integrable (fun v => 2 * sqrtM v * k v * v j) :=
    ((momentum_mem j).integrable_mul hk).congr (.of_forall fun _ => mul_right_comm _ _ _)
  simp_rw [momentum, Pi.sub_apply, mul_sub, sub_mul]
  exact integral_sub (hi hf) (hi hg)

/-- The strong initial convergence holds for each coordinate of the
square-root velocity, with the original fluid initial datum. -/
theorem GlobalFamily.initial_velocity (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (j : Fin 3) :
    Tendsto (fun n => ∫ x, (momentum (fluct (e n) (G n) 0 x) j - u 0 x j)^2)
      atTop (𝓝 0) := by
  have hh := (hF.initial_strong hT hu).const_mul 4
  rw [mul_zero] at hh
  obtain ⟨_, _, ha⟩ := hF.family hT
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hh
  have hd := (ha.fluct_slice n le_rfl).memLp
  have hr := mode_mem hT hu
  have h₁ : Integrable (fun x => (momentum (fluct (e n) (G n) 0 x) j - u 0 x j)^2) :=
    ((hF.momentum_mem hT n le_rfl j).sub (initial_component hT hu j).2.2).integrable_sq
  have h₂ : Integrable (fun z => (fluct (e n) (G n) 0 z.1 z.2 - initialMode u z)^2)
      (volume.prod volume) := (hd.sub hr).integrable_sq
  rw [integral_prod _ h₂, ← integral_const_mul]
  refine integral_mono_ae h₁ (h₂.integral_prod_left.const_mul 4) ?_
  filter_upwards [phase_slice hd, phase_slice hr] with x hx hy
  change MemLp (fluct (e n) (G n) 0 x) 2 volume at hx
  change MemLp (tangentMode (u 0 x)) 2 volume at hy
  have h := momentum_lower (hx.sub hy)
  have hh' := Finset.single_le_sum (f := fun i =>
    momentum (fluct (e n) (G n) 0 x - tangentMode (u 0 x)) i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [momentum_sub hx hy, mode_momentum] at hh'
  refine hh'.trans ?_
  change _ ≤ 4 * ∫ v, (fluct (e n) (G n) 0 x - tangentMode (u 0 x)) v ^ 2
  linarith only [h]

end BoltzmannBlowup.Fluid
