module

public import BoltzmannBlowup.Fluid.Regular.WeightedProduct

/-!
# Rapid decay of the material perturbation

We propagate each polynomial phase weight by truncation and the uniform
source estimate of §2 (`sec:regular`). Passing back to physical coordinates
gives the required spatial decay in `eq:background`, as well as the
decay used to justify the energy identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S B : ℝ} {d : Gas}

/-- All polynomial weights hold for the perturbation in material
coordinates, uniformly over the prepared family. -/
theorem DataCore.material_decay (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (S : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z,
      (1+‖z‖)^k * |q.H t z - equilibrium z| ≤ C := by
  obtain ⟨K,hK,hk⟩ := weighted_source hε hB S k
  obtain ⟨A,hA,ha⟩ := hp.value_bound k
  obtain ⟨R,hR,hr⟩ := sqrtM_bound
  let L := ε*A
  have hL : 0 ≤ L := mul_nonneg hε.le hA
  refine ⟨(2*L+0) * Real.exp (2*K*S),by positivity,fun q => ?_⟩
  have h (N : ℝ) (hN : 0 ≤ N) :
      ∀ t ∈ Icc 0 S, ∀ z, cutWeight k N z * |q.H t z - equilibrium z| ≤
        (2*L+0) * Real.exp (2*K*S) := by
    refine absorb_bound (F := fun t z => cutWeight k N z * |q.H t z - equilibrium z|)
      hL le_rfl hK ⟨N*(B+R),by positivity,?_⟩ ?_
    · intro t ht z
      exact mul_le_mul (min_le_right ..) ((abs_sub _ _).trans
        (add_le_add (q.mild.bound t ht z) (hr z.2))) (abs_nonneg _) hN
    intro D hD hd t ht z
    have h₀ : cutWeight k N z * |ε * d q.a z.1 z.2| ≤ L := by
      rw [abs_mul,abs_of_pos hε,mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_left ..)
        (abs_nonneg _)).trans (ha _ q.parameter z)) hε.le
    have he : q.H t z - equilibrium z = ε * d q.a z.1 z.2 +
        ∫ s in Icc 0 t, source ε s (q.H s) z := by
      rw [q.mild.equation t ht z,start,equilibrium]
      ring
    rw [he,add_zero]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (cutWeight_nonneg hN k z)).trans ?_
    rw [mul_add]
    refine add_le_add h₀ ?_
    rw [← abs_of_nonneg (cutWeight_nonneg hN k z),← abs_mul,← integral_const_mul]
    refine integral_exp_bound hD ht.1 (fun s hs => ?_)
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    rw [abs_mul,abs_of_nonneg (cutWeight_nonneg hN k z)]
    exact hk N hN s hs' _ _ (q.mild.bound s hs') (hd s hs') z
  intro t ht z
  simpa only [cutWeight,min_self] using h ((1+‖z‖)^k) (by positivity) t ht z

/-- Material phase decay for the preparation bounded below by a Maxwellian. -/
theorem Prepared.material_decay (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (S : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z,
      (1+‖z‖)^k * |q.H t z - equilibrium z| ≤ C :=
  hp.core.material_decay hε hB S k

/-- Rapid phase decay of the quotient after removing the equilibrium,
in physical coordinates. -/
theorem DataCore.quotient_decay (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖)^k * |quotient ε q.H t z.1 z.2 - equilibrium z| ≤ C := by
  obtain ⟨A,hA,ha⟩ := hp.material_decay hε hB S k
  have := shearBound_pos hε hS
  refine ⟨shearBound ε S ^ k * A,by positivity,fun q t ht z => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) (radius_le_back hε ht z) k) (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha q t ht (back ε t z)) (by positivity)

/-- Physical quotient decay for data bounded below by a Maxwellian. -/
theorem Prepared.quotient_decay (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖)^k * |quotient ε q.H t z.1 z.2 - equilibrium z| ≤ C :=
  hp.core.quotient_decay hε hB hS k

/-- Physical phase decay of the scaled fluctuation. -/
theorem DataCore.fluctuation_decay (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖)^k * |fluctuation ε q.H t z.1 z.2| ≤ C := by
  obtain ⟨A,hA,ha⟩ := hp.quotient_decay hε hB hS k
  refine ⟨|ε⁻¹| * A, by positivity, fun q t ht z => ?_⟩
  rw [fluctuation,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ha q t ht z) (abs_nonneg _)

/-- Fluctuation decay for data bounded below by a Maxwellian. -/
theorem Prepared.fluctuation_decay (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖)^k * |fluctuation ε q.H t z.1 z.2| ≤ C :=
  hp.core.fluctuation_decay hε hB hS k

/-- Phase decay of the physical density minus the equilibrium. -/
theorem DataCore.physical_decay (hp : DataCore ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖)^k * |physical ε q.H t z.1 z.2 - M z.2| ≤ C := by
  obtain ⟨A,hA,ha⟩ := hp.quotient_decay hε hB hS k
  obtain ⟨R,hR,hr⟩ := sqrtM_bound
  refine ⟨R*A,by positivity,fun q t ht z => ?_⟩
  rw [physical,← sqrtM_sq,sq,← mul_sub,abs_mul,mul_left_comm]
  exact mul_le_mul (hr _) (ha q t ht z) (by positivity) hR.le

/-- Physical density decay for data bounded below by a Maxwellian. -/
theorem Prepared.physical_decay (hp : Prepared ε d) (hε : 0 < ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z‖)^k * |physical ε q.H t z.1 z.2 - M z.2| ≤ C :=
  hp.core.physical_decay hε hB hS k

/-- Uniform velocity bounds of every order for the full density, without
any spatial weight on its nonzero equilibrium part. -/
theorem physical_velocity (ε S : ℝ) (hB : 0 ≤ B) (d : Gas) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Sample ε S B d, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      (1+‖z.2‖)^k * |physical ε q.H t z.1 z.2| ≤ C := by
  obtain ⟨A,hA,ha⟩ := sqrtM_decay k
  refine ⟨A*B,by positivity,fun q t ht z => ?_⟩
  rw [physical,abs_mul,← mul_assoc]
  exact mul_le_mul (ha _) (q.mild.bound t ht _) (abs_nonneg _) hA

end BoltzmannBlowup.Fluid.Regular
