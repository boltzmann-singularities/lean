module

public import BoltzmannBlowup.Fluid.Regular.Interpolation
public import BoltzmannBlowup.Fluid.Regular.Decay

/-!
# Spatial regularity for the fluctuation estimate

Combining phase regularity, rapid decay, and the characteristic identity
gives precisely the hypotheses for the energy argument in `sec:regular`.
In addition to the fluctuation we record the physical density estimates
used in `eq:background`.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Regular

/-- Embed a coordinate word in the list of phase directions. -/
def spatialWord (l : List (Fin 3)) : List Phase := l.map (fun i => (axis i,0))

/-- Spatial coordinate differentiation is a special case of phase
differentiation with a fixed velocity. -/
theorem SmoothBounds.xJet_eq {ι : Type*} {S : ℝ} {F : ι → Material}
    (hf : SmoothBounds S F) (i : ι) {t : ℝ} (ht : t ∈ Icc 0 S)
    (l : List (Fin 3)) (x v : Vel) :
    xJet l (Function.curry (F i t)) x v =
      InitialChain.mixed (F i t) (spatialWord l) (x,v) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    let f := InitialChain.mixed (F i t) (spatialWord l)
    have hd : DifferentiableAt ℝ f (x,v) :=
      (hf.mixed (spatialWord l)).differentiable i ht (x,v)
    have hx : (fun y => xJet l (Function.curry (F i t)) y v) = f ∘ (fun y => (y,v)) :=
      funext ih
    have hc := hd.hasFDerivAt.comp (f := fun y => (y,v)) x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
    change fderiv ℝ (fun y => xJet l (Function.curry (F i t)) y v) x (axis j) =
      lineDeriv ℝ f (x,v) (axis j,0)
    rw [hx,hc.fderiv,hd.lineDeriv_eq_fderiv]
    rfl

variable {ε S B : ℝ} {d : Gas}

/-- Uniform difference bounds for the scaled fluctuation in physical coordinates. -/
theorem DataCore.fluctuation_diffs (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    SmoothBounds S (fun q : Sample ε S B d => fun t =>
      Function.uncurry (fluctuation ε q.H t)) :=
  (((hp.material_diffs hB S).shear hε hS).sub (equilibrium_diffs _ _)).const_mul ε⁻¹

/-- Fluctuation differences for data bounded below by a Maxwellian. -/
theorem Prepared.fluctuation_diffs (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    SmoothBounds S (fun q : Sample ε S B d => fun t =>
      Function.uncurry (fluctuation ε q.H t)) :=
  hp.core.fluctuation_diffs hε hB hS

/-- Uniform difference bounds for the unscaled density. -/
theorem DataCore.physical_diffs (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    SmoothBounds S (fun q : Sample ε S B d => fun t =>
      Function.uncurry (physical ε q.H t)) :=
  (equilibrium_diffs _ _).mul ((hp.material_diffs hB S).shear hε hS)

/-- Physical differences for data bounded below by a Maxwellian. -/
theorem Prepared.physical_diffs (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    SmoothBounds S (fun q : Sample ε S B d => fun t =>
      Function.uncurry (physical ε q.H t)) :=
  hp.core.physical_diffs hε hB hS

/-- Uniform difference bounds after subtracting equilibrium. -/
theorem DataCore.physical_sub_diffs (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    SmoothBounds S (fun q : Sample ε S B d => fun t z =>
      physical ε q.H t z.1 z.2 - M z.2) := by
  have h := hp.physical_diffs hε hB hS
  have hg := h.sub ((equilibrium_diffs _ _).mul (equilibrium_diffs _ _))
  simp only [equilibrium,← sq,sqrtM_sq] at hg
  exact hg

/-- Equilibrium-subtracted differences with a Maxwellian lower bound. -/
theorem Prepared.physical_sub_diffs (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    SmoothBounds S (fun q : Sample ε S B d => fun t z =>
      physical ε q.H t z.1 z.2 - M z.2) :=
  hp.core.physical_sub_diffs hε hB hS

/-- Every bounded material solution with the prepared data gives a
regular fluctuation in the class used by the comparison estimate. -/
theorem DataCore.fluctuation_regular (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (q : Sample ε S B d) :
    Fluctuation ε S (fluctuation ε q.H) := by
  have hf := hp.fluctuation_diffs hε hB hS
  have hr : Rapid (fun z => 1+‖z‖) S (fun q : Sample ε S B d =>
      fun t => Function.uncurry (fluctuation ε q.H t)) := hp.fluctuation_decay hε hB hS
  refine ⟨fun _ ht => hf.smooth q ht,fun l => ?_,fun l k => ?_,
    fun _ ht => q.mild.fluctuation_flow hε ht⟩
  · exact ((hf.mixed (spatialWord l)).cont q).congr
      (fun p hp => hf.xJet_eq q hp.1 l p.2.1 p.2.2)
  · obtain ⟨A,hA,ha⟩ := hr.mixed phase_weight hf (spatialWord l) k
    refine ⟨A,hA,fun t ht z => ?_⟩
    have he : xJet l (fluctuation ε q.H t) z.1 z.2 =
        InitialChain.mixed (Function.uncurry (fluctuation ε q.H t)) (spatialWord l) z :=
      hf.xJet_eq q ht l z.1 z.2
    rw [he]
    exact ha q t ht z

/-- Regularity for the energy comparison with a Maxwellian lower bound. -/
theorem Prepared.fluctuation_regular (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (q : Sample ε S B d) :
    Fluctuation ε S (fluctuation ε q.H) :=
  hp.core.fluctuation_regular hε hB hS q

/-- Uniform rapid velocity decay of every phase derivative of the full gas. -/
theorem DataCore.physical_velocity_jets (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      bracket z.2 ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (physical ε q.H t)) z‖ ≤ C := by
  have hr : Rapid (fun z => 1+‖z.2‖) S (fun q : Sample ε S B d =>
      fun t => Function.uncurry (physical ε q.H t)) := physical_velocity ε S hB d
  obtain ⟨A,hA,ha⟩ := hr.iterated velocity_weight (hp.physical_diffs hε hB hS) n k
  refine ⟨A,hA,fun q t ht z => le_trans ?_ (ha q t ht z)⟩
  have hb : bracket z.2 ≤ 1+‖z.2‖ := by
    nlinarith only [bracket_sq z.2,bracket_pos z.2,norm_nonneg z.2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le hb k) (norm_nonneg _)

/-- Rapid decay of physical derivatives with a Maxwellian lower bound. -/
theorem Prepared.physical_velocity_jets (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      bracket z.2 ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (physical ε q.H t)) z‖ ≤ C :=
  hp.core.physical_velocity_jets hε hB hS n k

/-- Full phase decay for all derivatives of the departure from equilibrium. -/
theorem DataCore.physical_decay_jets (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖) ^ k * ‖iteratedFDeriv ℝ n (fun w => physical ε q.H t w.1 w.2 - M w.2) z‖ ≤ C := by
  have hr : Rapid (fun z => 1+‖z‖) S (fun q : Sample ε S B d =>
      fun t z => physical ε q.H t z.1 z.2 - M z.2) := hp.physical_decay hε hB hS
  exact hr.iterated phase_weight (hp.physical_sub_diffs hε hB hS) n k

/-- Rapid decay of the perturbation jets with a Maxwellian lower bound. -/
theorem Prepared.physical_decay_jets (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖) ^ k * ‖iteratedFDeriv ℝ n (fun w => physical ε q.H t w.1 w.2 - M w.2) z‖ ≤ C :=
  hp.core.physical_decay_jets hε hB hS n k

end BoltzmannBlowup.Fluid.Regular
