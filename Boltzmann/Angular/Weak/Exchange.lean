module

public import Boltzmann.Angular.Weak.Slab
public import Boltzmann.Angular.Weak.Truncation
public import Boltzmann.Collision.Weak

/-!
# Pre-postcollisional exchange and passage to the angular limit

Section 5. The original scattering integral converges against the
velocity observable, while on the exchanged side the azimuthal
cancellation controls the test increment. Equality of the two limits
holds for almost every time and position.

Section 5 (`sec:limit`). See `Symmetric.Bounds.exchange` and
`Symmetric.Bounds.integral_source`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Filter Topology Geometry Uniqueness

variable {p γ s t K M : ℝ} {N : Bool} {A : AngularLaw s N}
  {g : Vel → ℝ} {x : Vel} {φ : Test} {d : Vel → Vel → ℝ} {f : Gas}

/-- For a finite angular restriction the two pair symmetries supply
the factor 1/2 in the tested collision integral. -/
theorem Bounds.exchange_restricted (h : Bounds φ M) (A : AngularLaw s N)
    (hg : Profile p t x K g)
    (hi : Integrable (fun y : Vel × Vel => pairCost p γ t x y.1 y.2) (volume.prod volume))
    {b : ℝ} (hb : 0 < b) :
    (∫ v, slice φ t x v * scatteringIntegral (fun r => r ^ γ)
      (A.μ.restrict (Icc b 1)) g g v) =
      (1/2 : ℝ) * ∫ y, increment γ (A.μ.restrict (Icc b 1)) g
        (slice φ t x) y ∂(volume.prod volume) := by
  have : IsFiniteMeasure (A.μ.restrict (Icc b 1)) :=
    isFiniteMeasure_restrict.mpr (A.finite_outer_closed hb).ne
  have hj := h.integrable_increment (A := A) hg
    (Measure.restrict_le_self (s := Icc b 1)) hi
  rw [integral_prod _ hj]
  exact weak_of_integrable_pair (a := fun r => r ^ γ) (by fun_prop) hg.continuous.measurable
    (integrable_rate hg hi) (h.continuous t x) (fun v => h.value (t,x,v))

/-- Symmetric identity on a slice with finite pair majorant. -/
theorem Bounds.exchange (h : Bounds φ M) (hp : Parameters p γ s N)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (hg : ∀ v, RegularProfile N p t x v K g)
    (hq : ∀ v, HasCollision γ A.μ g v (collision γ A.μ g g v))
    (hi : Integrable (fun y : Vel × Vel => pairCost p γ t x y.1 y.2) (volume.prod volume)) :
    (∫ v, collision γ A.μ g g v * slice φ t x v) =
      (1/2 : ℝ) * ∫ y, increment γ A.μ g (slice φ t x) y ∂(volume.prod volume) := by
  simp_rw [mul_comm (collision γ A.μ g g _) (slice φ t x _)]
  apply tendsto_nhds_unique (h.tendsto_scattering hp ht ht' hg hq)
  apply (tendsto_const_nhds.mul (h.tendsto_increment A (hg 0).toProfile hi)).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (h.exchange_restricted A (hg 0).toProfile hi hb).symm

/-- Equality of the local distributional source pairing and the symmetric
spacetime integral. The latter is absolutely convergent after taking the
azimuthal average. -/
theorem Bounds.integral_source (h : Bounds φ M) (hp : Parameters p γ s N)
    (hf : Solves γ A.μ d f)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, RegularProfile N p t x v K (f t x))
    (hi : IntegrableOn (fun z => source γ A.μ f z.1 z.2.1 z.2.2 * φ z) openSlab) :
    (∫ z in openSlab, source γ A.μ f z.1 z.2.1 z.2.2 * φ z) =
      (1/2 : ℝ) * ∫ z, density γ A.μ f φ z ∂pairMeasure := by
  have : SFinite A.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  have hj := h.integrable_density hp hf (K := K)
    (fun t ht x => (hg t ht x 0).toProfile) (le_refl A.μ)
  unfold pairMeasure at hj ⊢
  rw [integral_slab hi, integral_prod _ hj, ← integral_const_mul]
  apply integral_congr_ae
  have hcost := integrable_cost hp
  unfold pairMeasure at hcost
  filter_upwards [ae_time, hcost.prod_right_ae] with z hz hs
  exact h.exchange hp hz.1 hz.2 (hg _ hz.1 z.2)
    (fun v => (hf.classical _ hz.1 hz.2 z.2 v).collision) hs

end Boltzmann.Symmetric
