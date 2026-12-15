module

public import BoltzmannBlowup.Fluid.Spectral.Recover
public import BoltzmannBlowup.Fluid.Spectral.Projection

/-!
# Exact null space of the Maxwell collision form

Remark 4 after `sec:conclude`. For a square-integrable representative
with zero collision energy, divide by the positive Gaussian factor.
Fubini supplies a direction for the fixed-direction identity. The
recovered polynomial, after multiplication by the Gaussian, belongs
to the range of the macroscopic projection.
The main declarations are `exists_fixed` and `rigidity`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (beforePair afterPair collisionVolume)

variable {f g : Vel → ℝ}

/-- The classical velocity function associated to an unweighted representative. -/
def relative (f : Vel → ℝ) (v : Vel) : ℝ := f v / sqrtM v

/-- Gaussian division preserves local integrability of an L² velocity function. -/
theorem relative_local (hf : MemLp f 2 volume) : LocallyIntegrable (relative f) volume := by
  have hc : Continuous (fun v => (sqrtM v)⁻¹) :=
    continuous_sqrtM.inv₀ fun v => (sqrtM_pos v).ne'
  unfold relative
  simp only [div_eq_mul_inv]
  exact (hf.locallyIntegrable (by norm_num)).mul_continuous hc

private theorem sum_eq (f : Vel → ℝ) (q : Vel × Vel) :
    sum f q = (relative f q.1 + relative f q.2) * (sqrtM q.1 * sqrtM q.2) := by
  have h₁ := (sqrtM_pos q.1).ne'
  have h₂ := (sqrtM_pos q.2).ne'
  unfold sum relative
  field_simp

/-- At zero collision difference the two classical sums agree. -/
theorem relative_eq {p : Vel × CollisionSpace} (h : jump f p = 0) :
    relative f (afterPair p).1 + relative f (afterPair p).2 =
      relative f p.1 + relative f p.2.1 := by
  have he := sub_eq_zero.mp h
  rw [sum_eq,sum_eq] at he
  have hs : sqrtM (afterPair p).1 * sqrtM (afterPair p).2 = sqrtM p.1 * sqrtM p.2.1 :=
    Regular.sqrtM_pair _ _
  rw [hs] at he
  exact mul_right_cancel₀ (mul_pos (sqrtM_pos _) (sqrtM_pos _)).ne' he

/-- A single scattering direction for the almost everywhere collision law. -/
theorem exists_fixed (hf : MemLp f 2 volume) (hz : dirichlet f = 0) :
    ∃ σ : Vel, Fixed σ (relative f) := by
  have h : ∀ᵐ p ∂collisionVolume, jump f p = 0 := by
    have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (jump_memLp hf).integrable_sq).mp hz
    filter_upwards [he] with p hp
    exact sq_eq_zero_iff.mp hp
  have hp : MeasurePreserving
      (fun z : ↥(Metric.sphere (0 : Vel) 1) × Vel × Vel => (z.2.1,z.2.2,z.1))
      (scattering.prod (volume.prod volume)) collisionVolume :=
    (measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel)
      scattering).comp Measure.measurePreserving_swap
  have he : ∀ᵐ σ ∂scattering, ∀ᵐ q : Vel × Vel ∂volume.prod volume,
      jump f (q.1,q.2,σ) = 0 :=
    Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)
  obtain ⟨σ,hσ⟩ := he.exists
  refine ⟨σ.val, ?_⟩
  filter_upwards [hσ] with q hq
  exact relative_eq (p := (q.1,q.2,σ)) hq

/-- The macroscopic coefficients are independent of null-set choices. -/
theorem P_congr (h : f =ᵐ[volume] g) : P f = P g := by
  ext v
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (· * basis i v) (integral_congr_ae (h.mono fun w hw => congrArg (basis i w * ·) hw))

/-- The zero set of the collision form is the span of the five basis functions. -/
theorem rigidity (hm : Measurable f) (hf : MemLp f 2 volume)
    (hz : dirichlet f = 0) : f =ᵐ[volume] P f := by
  obtain ⟨_,h⟩ := exists_fixed hf hz
  obtain ⟨c,hc⟩ := h.modes (hm.div continuous_sqrtM.measurable) (relative_local hf)
  have he : f =ᵐ[volume] (fun v => ∑ i, c i * basis i v) := by
    filter_upwards [hc] with v hv
    obtain h' := (div_eq_iff (sqrtM_pos v).ne').mp hv
    simpa only [basis_eq, Finset.sum_mul, mul_assoc] using h'
  rw [P_congr he,P_fixed]
  exact he

end BoltzmannBlowup.Fluid.Spectral
