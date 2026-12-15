module

public import BoltzmannBlowup.Fluid.Regular.Background
public import BoltzmannBlowup.Fluid.Regular.Conversion
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Uniform prepared solutions and the equilibrium weight

For the smoothness and decay assertions of `sec:regular`, estimates apply
to all bounded characteristic solutions with the prepared data on a
given time interval. We keep the dependence on the scalar parameter in
the index of this family. The equilibrium weight has velocity decay of
arbitrary order even after phase differentiation.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Regular

/-- A bounded solution of the untruncated problem with prepared initial
fluctuation and a parameter in the specified range. -/
structure Sample (ε S B : ℝ) (d : Gas) where
  /-- Temperature parameter. -/
  a : ℝ
  /-- The parameter lies in the preparation interval. -/
  parameter : a ∈ parameters ε
  /-- The quotient by the square root Maxwellian along the free lines. -/
  H : Material
  /-- The integral equation and uniform bound. -/
  mild : Mild ε S B (start ε (d a)) H

/-- The equilibrium value in the material quotient. -/
def equilibrium (z : Phase) := sqrtM z.2

/-- Equilibrium is smooth on phase space. -/
theorem equilibrium_smooth : ContDiff ℝ ∞ equilibrium := contDiff_sqrtM.comp contDiff_snd

/-- Gaussian decay after arbitrarily many velocity derivatives. -/
theorem sqrtM_derivative_bound (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ n sqrtM v‖ ≤ C := by
  obtain ⟨g,hg⟩ := schwartz_sqrtM
  let A := SchwartzMap.seminorm ℝ 0 n g
  let B := SchwartzMap.seminorm ℝ k n g
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  refine ⟨2^k * (A+B), by positivity, fun v => ?_⟩
  rw [← show (g : Vel → ℝ) = sqrtM from funext hg]
  rcases le_total ‖v‖ 1 with hv|hv
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ((SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g n v).trans (le_add_of_nonneg_right hB))
      (norm_nonneg _) (by positivity)
  · have h : (1 + ‖v‖)^k ≤ 2^k * ‖v‖^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((SchwartzMap.le_seminorm ℝ k n g v).trans
      (le_add_of_nonneg_left hA)) (by positivity)

/-- Gaussian decay of the equilibrium phase derivatives. -/
theorem equilibrium_derivative_bound (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      (1 + ‖z.2‖) ^ k * ‖iteratedFDeriv ℝ n equilibrium z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := sqrtM_derivative_bound n k
  let L := ContinuousLinearMap.snd ℝ Vel Vel
  refine ⟨C,hC,fun z => ?_⟩
  change _ * ‖iteratedFDeriv ℝ n (sqrtM ∘ L) z‖ ≤ C
  rw [L.iteratedFDeriv_comp_right contDiff_sqrtM z (by simp)]
  refine le_trans ?_ (h z.2)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := (iteratedFDeriv ℝ n sqrtM (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => L)
  simp only [L,ContinuousLinearMap.norm_snd,Finset.prod_const_one,mul_one] at hb
  exact hb

/-- Pointwise decay of the square root Maxwellian. -/
theorem sqrtM_decay (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (1 + ‖v‖) ^ k * |sqrtM v| ≤ C := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using sqrtM_derivative_bound 0 k

variable {ε S B : ℝ} {d : Gas}

/-- Regular initial fluctuations with a positive physical density.
Only strict positivity is needed for the truncated evolution. The
quantitative lower bound may be chosen separately. -/
structure DataCore (ε : ℝ) (d : Gas) : Prop where
  /-- Joint dependence on the temperature parameter and phase point. -/
  cont : ContinuousOn (fun p : ℝ × Phase => d p.1 p.2.1 p.2.2) (parameters ε ×ˢ univ)
  /-- Smooth phase dependence at each parameter. -/
  smooth : ∀ a ∈ parameters ε, ContDiff ℝ ∞ (Function.uncurry (d a))
  /-- Uniform rapid decay of all phase derivatives. -/
  decay : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ z : Phase,
    (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (d a)) z‖ ≤ C
  /-- Positivity after division by the square root Maxwellian. -/
  positive : ∀ a ∈ parameters ε, ∀ z, 0 < start ε (d a) z

/-- Lower Maxwellian condition after conjugation. -/
theorem Prepared.start_lower (hp : Prepared ε d) {a : ℝ} (ha : a ∈ parameters ε)
    (z : Phase) : sqrtM z.2 / 2 ≤ start ε (d a) z := by
  apply le_of_mul_le_mul_left _ (sqrtM_pos z.2)
  rw [start,mul_add,← mul_div_assoc,← sq,sqrtM_sq,mul_left_comm (sqrtM _) ε,
    ← mul_assoc]
  exact hp.lower a ha z.1 z.2

/-- A Maxwellian lower bound gives the strict positivity needed by the evolution. -/
theorem Prepared.core (hp : Prepared ε d) : DataCore ε d :=
  ⟨hp.cont,hp.smooth,hp.decay,fun _ ha z =>
    (div_pos (sqrtM_pos z.2) (by norm_num : (0:ℝ)<2)).trans_le (hp.start_lower ha z)⟩

/-- The prepared initial perturbations have uniform phase decay. -/
theorem DataCore.value_bound (hp : DataCore ε d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ z : Phase,
      (1 + ‖z‖) ^ k * |d a z.1 z.2| ≤ C := by
  simpa only [parameters,norm_iteratedFDeriv_zero,Function.uncurry,Real.norm_eq_abs]
    using hp.decay 0 k

/-- Phase weights for the preparation with a Maxwellian lower bound. -/
theorem Prepared.value_bound (hp : Prepared ε d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ z : Phase,
      (1 + ‖z‖) ^ k * |d a z.1 z.2| ≤ C :=
  hp.core.value_bound k

/-- Uniform bound for the initial quotient. -/
theorem DataCore.start_bound (hp : DataCore ε d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ parameters ε, ∀ z, |start ε (d a) z| ≤ C := by
  obtain ⟨A,hA,ha⟩ := hp.value_bound 0
  obtain ⟨M,hM,hm⟩ := sqrtM_bound
  refine ⟨M + |ε| * A,by positivity,fun a h z => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hm _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using ha a h z) (abs_nonneg _)

/-- Uniform quotient bound for the preparation with a Maxwellian lower bound. -/
theorem Prepared.start_bound (hp : Prepared ε d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ parameters ε, ∀ z, |start ε (d a) z| ≤ C :=
  hp.core.start_bound

/-- Continuity of the initial quotient including its parameter. -/
theorem DataCore.start_cont (hp : DataCore ε d) :
    ContinuousOn (Function.uncurry (fun a => start ε (d a))) (parameters ε ×ˢ univ) :=
  (continuous_sqrtM.comp continuous_snd.snd).continuousOn.add (continuousOn_const.mul hp.cont)

/-- Joint continuity for the preparation with a Maxwellian lower bound. -/
theorem Prepared.start_cont (hp : Prepared ε d) :
    ContinuousOn (Function.uncurry (fun a => start ε (d a))) (parameters ε ×ˢ univ) :=
  hp.core.start_cont

end BoltzmannBlowup.Fluid.Regular
