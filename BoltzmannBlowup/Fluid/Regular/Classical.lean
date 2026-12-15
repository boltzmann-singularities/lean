module

public import BoltzmannBlowup.Fluid.Regular.TimeRegularity
public import BoltzmannBlowup.Fluid.Regular.Spatial

/-!
# Classical regular solutions with spatial decay

For the background of `sec:regular`, the derivative bounds of the
material equation give all physical phase jets, and the characteristic
equation upgrades them to joint smoothness. The algebraic bound in
`eq:background` follows from rapid decay of the perturbation.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S B : ℝ} {d : Gas}

/-- The full physical gas has all phase derivatives with uniform
velocity decay. -/
theorem Sample.physical_jets_of_core (q : Sample ε S B d) (hp : DataCore ε d)
    (hε : 0 < ε) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    PhysicalJets S (fun t => Function.uncurry (physical ε q.H t)) := by
  have hf := hp.physical_diffs hε hB hS
  have hr : Rapid (fun z => 1+‖z.2‖) S (fun q : Sample ε S B d =>
      fun t => Function.uncurry (physical ε q.H t)) := physical_velocity ε S hB d
  refine ⟨fun l => ⟨(hf.mixed l).cont q,fun k => ?_⟩,fun l h t ht z => ?_⟩
  · obtain ⟨A,hA,ha⟩ := hr.mixed velocity_weight hf l k
    exact ⟨A,hA,ha q⟩
  · exact (((hf.mixed l).differentiable q ht z).lineDifferentiableAt
      (v := h)).hasLineDerivAt

/-- Physical jets for data bounded below by a Maxwellian. -/
theorem Sample.physical_jets (q : Sample ε S B d) (hp : Prepared ε d)
    (hε : 0 < ε) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    PhysicalJets S (fun t => Function.uncurry (physical ε q.H t)) :=
  q.physical_jets_of_core hp.core hε hB hS

/-- The physical equation, expressed with relative velocity averages. -/
theorem Sample.characteristic (q : Sample ε S B d) :
    Characteristic ε S (fun t => Function.uncurry (physical ε q.H t)) := by
  intro t ht y v
  rw [signed_eq]
  exact q.mild.physical_flow ht y v

/-- Every bounded prepared solution is jointly smooth through the two
time endpoints of a nondegenerate existence interval. -/
theorem Sample.smooth_of_core (q : Sample ε S B d) (hp : DataCore ε d)
    (hε : 0 < ε) (hB : 0 ≤ B) (hS : 0 < S) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => physical ε q.H p.1 p.2.1 p.2.2)
      (Icc 0 S ×ˢ univ) :=
  q.characteristic.smooth (q.physical_jets_of_core hp hε hB hS.le) hS

/-- Joint smoothness for data bounded below by a Maxwellian. -/
theorem Sample.smooth (q : Sample ε S B d) (hp : Prepared ε d)
    (hε : 0 < ε) (hB : 0 ≤ B) (hS : 0 < S) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => physical ε q.H p.1 p.2.1 p.2.2)
      (Icc 0 S ×ˢ univ) :=
  q.smooth_of_core hp.core hε hB hS

/-- The velocity bracket is controlled by the linear radius. -/
theorem bracket_le_linear (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  nlinarith only [bracket_sq v,bracket_pos v,norm_nonneg v]

/-- A useful comparison between separated weights and phase radius. -/
theorem separated_weight (x v : Vel) :
    bracket x * bracket v ^ (8:ℕ) ≤ (1+‖(x,v)‖)^9 := by
  have hx := (bracket_le_linear x).trans (add_le_add_right (norm_fst_le (x,v)) 1)
  have hv := (bracket_le_linear v).trans (add_le_add_right (norm_snd_le (x,v)) 1)
  rw [show (9:ℕ) = 8+1 from rfl,pow_succ (1+‖(x,v)‖) 8,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (bracket_pos _).le hv _) hx (bracket_pos _).le
    (by positivity)

/-- Uniform spatial estimate on the regular background, as used in
the integration of the subsequent fast flights. -/
theorem DataCore.spatial (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ x v,
      |physical ε q.H t x v - M v| ≤ C * (bracket x)⁻¹ * bracket v ^ (-(8:ℝ)) := by
  obtain ⟨A,hA,ha⟩ := hp.physical_decay hε hB hS 9
  refine ⟨A+1,by positivity,fun q t ht x v => ?_⟩
  rw [Real.rpow_neg (bracket_pos _).le,Real.rpow_ofNat,mul_assoc,← mul_inv,
    ← div_eq_mul_inv,le_div_iff₀ (mul_pos (bracket_pos _) (pow_pos (bracket_pos _) _)),
    mul_comm]
  exact (mul_le_mul_of_nonneg_right (separated_weight x v) (abs_nonneg _)).trans
    ((ha q t ht (x,v)).trans (le_add_of_nonneg_right zero_le_one))

/-- Spatial decay for data bounded below by a Maxwellian. -/
theorem Prepared.spatial (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ x v,
      |physical ε q.H t x v - M v| ≤ C * (bracket x)⁻¹ * bracket v ^ (-(8:ℝ)) :=
  hp.core.spatial hε hB hS

end BoltzmannBlowup.Fluid.Regular
