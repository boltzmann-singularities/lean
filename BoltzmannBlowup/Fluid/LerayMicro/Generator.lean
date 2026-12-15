module

public import BoltzmannBlowup.Fluid.LerayMicro.Observed

/-!
# The acoustic generator in the four static balances

For Remark 4 (`sec:conclude`), the singular pressure and velocity
terms in the fluxes give precisely the pairing with the divergence
and the accelerated gradient. The remaining terms have uniformly
bounded absolute integrals on each slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Acoustic

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic LerayFlight MomentBalance
open Pressure (D)

/-- Spatial integrand of the pairing with the acoustic generator. -/
def generator (H : Gas) (φ : Potential) (V : Probe) (z : ST) :=
  pressure H z.1 z.2 * divergence V z.2 +
    ∑ i, velocity H z.1 z.2 i * drive φ i z.2

/-- The two singular linear parts give the full acoustic generator. -/
theorem decomposition (ε : ℝ) (G : Gas) (φ : Potential) (V : Probe) (z : ST) :
    total ε G φ V z = ε⁻¹ * generator (fluct ε G) φ V z + error ε G φ V z := by
  simp only [total,rhs,error,Spectral.energyError,Spectral.coordError,generator,
    LerayFlight.divergence,drive,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,delta,div_eq_mul_inv]
  norm_num
  ring

variable {U C t a b : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas}
  {φ : Potential} {V : Probe}

/-- The spatial integral of the generator equals the pairing with
the transformed tests on each time slice. -/
theorem generator_slice (h : LerayEntropy.Family e F C)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) (n : ℕ) (ht : 0 ≤ t) :
    let H := fluct (e n) (F n)
    (∫ x, generator H φ V (t,x)) =
      LerayFlight.pairing (pressure H) (velocity H) t (divergence V) (drive φ) := by
  intro H
  obtain ⟨_,_,hb⟩ := h.acoustic_energy.2.2
  obtain ⟨hp,hu⟩ := hb n t ht
  have hi := (divergence_good hv).mul_int hp
  have hj (i) (_ : i ∈ Finset.univ) := (hφ.drive i).mul_int (hu i)
  simp only [generator,LerayFlight.pairing]
  rw [integral_add hi (integrable_finsetSum _ hj),integral_finsetSum _ hj]

/-- The rescaled generator is integrable on every subinterval and
its integral is the time integral of the corresponding pairing. -/
theorem generator_interval (h : LerayEntropy.Family e F C) (hU : 0 < U)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) (n : ℕ)
    (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) :
    let H := fluct (e n) (F n)
    let g := fun z => (e n)⁻¹ * generator H φ V z
    Integrable g (interval a b) ∧
    (∫ z, g z ∂interval a b) =
      (e n)⁻¹ * ∫ t in Icc a b,
        LerayFlight.pairing (pressure H) (velocity H) t (divergence V) (drive φ) := by
  intro H g
  have ht := total_int h hU hφ hv n
  have he := (error_bound h hU hφ hv).int n
  have hi : Integrable g (interval a b) := by
    refine ((ht.sub he).mono_measure (interval_le ha hb)).congr (ae_of_all _ fun z => ?_)
    rw [Pi.sub_apply,decomposition,add_sub_cancel_right]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  change (∫ x, (e n)⁻¹ * generator H φ V (t,x)) = _
  rw [integral_const_mul]
  exact congrArg ((e n)⁻¹ * ·) (generator_slice h hφ hv n (ha.1.trans ht'.1))

/-- Split the exact subinterval balance into the singular coupling
and a single integrable remainder. -/
theorem observed_eq (h : LerayEntropy.Family e F C) (hU : 0 < U)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) (n : ℕ)
    (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) (hab : a ≤ b) :
    let H := fluct (e n) (F n)
    observed (e n) (F n) b φ V - observed (e n) (F n) a φ V =
      (e n)⁻¹ * (∫ t in Icc a b,
        LerayFlight.pairing (pressure H) (velocity H) t (divergence V) (drive φ)) +
        ∫ z, error (e n) (F n) φ V z ∂interval a b := by
  intro H
  obtain ⟨hi,he⟩ := generator_interval h hU hφ hv n ha hb
  have hj := ((error_bound h hU hφ hv).int n).mono_measure (interval_le ha hb)
  rw [observed_balance h hU hφ hv n ha hb hab]
  simp_rw [decomposition]
  rw [integral_add hi hj,he]

end BoltzmannBlowup.Fluid.LerayMicro.Acoustic
