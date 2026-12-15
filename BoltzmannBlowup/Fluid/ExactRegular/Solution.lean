module

public import BoltzmannBlowup.Fluid.ExactRegular.Basic
public import BoltzmannBlowup.Fluid.Regular.Global

/-!
# Smooth evolution of strictly positive thermal data

The continuation argument in `sec:regular` only uses positivity
of the initial quotient. We recover the Gaussian lower bound in
`eq:background` by propagating the actual lower envelope through
the loss term. This includes the cooler local Maxwellians.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular

variable {ε S B : ℝ} {d : Gas} {H : ℝ → Material}

/-- Strict positivity is preserved on dividing the physical initial datum
by the square root of the Maxwellian. -/
theorem PositiveData.core (hp : PositiveData ε d) : DataCore ε d := by
  obtain ⟨c,C,hc,_,hl⟩ := hp.lower
  refine ⟨hp.cont,hp.smooth,hp.decay,fun a ha z => ?_⟩
  refine pos_of_mul_pos_right ?_ (sqrtM_pos z.2).le
  rw [start,mul_add,← sq,sqrtM_sq,mul_left_comm (sqrtM _) ε,← mul_assoc]
  exact (mul_pos hc (Real.exp_pos _)).trans_le (hl a ha _ _)

/-- The uniform loss bound lowers the prefactor of the initial Gaussian.
One constant suffices for both the lower exponent and the upper bound. -/
theorem PositiveData.gaussian (hp : PositiveData ε d) (he : Evolution ε S B d H) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
      c * Real.exp (-C * bracket v ^ 2) ≤ physical ε (H a) t x v ∧
      physical ε (H a) t x v ≤ C * sqrtM v := by
  obtain ⟨c,C,hc,hC,hl⟩ := hp.lower
  obtain ⟨b,K,hb,hK,hh⟩ := he.physical_bounds
    (L := fun v => c * Real.exp (-C * bracket v ^ 2)) (fun v => by positivity) hl
  refine ⟨b*c,max C K,by positivity,by positivity,fun a ha t ht x v => ?_⟩
  obtain ⟨h₁,h₂⟩ := hh a ha t ht x v
  refine ⟨le_trans ?_ h₁,h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sqrtM_pos _).le)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _))) (by positivity)

/-- Transferring the uniform material estimates to the physical density. -/
theorem PositiveData.regularGas (hp : PositiveData ε d) (he : Evolution ε S B d H)
    (hε : 0 < ε) (hS : 0 < S) : RegularGas ε S (fun a => physical ε (H a)) := by
  have hb := he.nonneg
  have hd := hp.core
  refine ⟨fun a ha => (he.sample a ha).smooth_of_core hd hε hb hS,
    fun a ha _ ht => (hd.physical_diffs hε hb hS.le).smooth (he.sample a ha) ht,
    fun a ha _ ht => (he.mild a ha).physical_flow ht, hp.gaussian he,?_,?_,?_,?_,
    he.dependence_all hd hε hS.le⟩
  · obtain ⟨_,_,hc,_,h⟩ := hp.gaussian he
    exact fun a ha t ht x v => (mul_pos hc (Real.exp_pos _)).trans_le (h a ha t ht x v).1
  · intro n k
    obtain ⟨A,hA,ha⟩ := hd.physical_velocity_jets hε hb hS.le n k
    exact ⟨A,hA,fun a hm => ha (he.sample a hm)⟩
  · intro n k
    obtain ⟨A,hA,ha⟩ := hd.physical_decay_jets hε hb hS.le n k
    exact ⟨A,hA,fun a hm => ha (he.sample a hm)⟩
  · obtain ⟨A,hA,ha⟩ := hd.spatial hε hb hS.le
    exact ⟨A,hA,fun a hm => ha (he.sample a hm)⟩

end BoltzmannBlowup.Fluid.Thermal
