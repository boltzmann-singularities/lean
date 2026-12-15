module

public import BoltzmannBlowup.Fluid.LerayFlight.Force
public import BoltzmannBlowup.Fluid.LerayAveraging.Basic

/-!
# Column integrals after transport

To integrate the source bound for Remark 4 (`sec:conclude`), only the
fluctuation term costs the volume of a velocity ball. For the collision
rate, the integral over the observed velocity is already part of the
entropy-production bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Metric LerayEntropy Energy Averaging

local notation "flow" => Renormalized.flight

variable {R ε W t C : ℝ} {F : Gas}

/-- The product of two velocity balls for position and velocity. -/
abbrev square (R : ℝ) := (BV R).prod (BV R)

/-- Finite volume of a single velocity ball. -/
def ballSize (R : ℝ) := (BV R).real univ

/-- A measure restricted to two balls is dominated by full phase volume. -/
theorem square_le (R : ℝ) : square R ≤ volume.prod volume :=
  Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self

/-- A shear with unrestricted initial and final positions preserves
the product of spatial Lebesgue measure and restricted velocity volume. -/
theorem preserve_ball (ε u R : ℝ) :
    MeasurePreserving (flow ε u) (volume.prod (BV R)) (volume.prod (BV R)) := by
  have he : (volume : Measure Vel).prod (BV R) =
      (volume.prod volume).restrict (univ ×ˢ closedBall (0 : Vel) R) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [he]
  exact (preserve ε u).restrict_preimage (MeasurableSet.univ.prod measurableSet_closedBall)

/-- An integrable nonnegative density contributes no more to the
transported box than to the full phase space. -/
theorem whole_shift {f : Phase → ℝ} (hi : Integrable f (volume.prod volume))
    (hn : ∀ᵐ z ∂volume.prod volume, 0 ≤ f z) (ε u R : ℝ) :
    Integrable (fun z => f (flow ε u z)) (square R) ∧
      (∫ z, f (flow ε u z) ∂square R) ≤ ∫ z, f z ∂volume.prod volume := by
  have h := (preserve ε u).integrable_comp_of_integrable hi
  refine ⟨h.mono_measure (square_le R),?_⟩
  exact (integral_mono_measure (square_le R) ((preserve ε u).quasiMeasurePreserving.ae hn) h)
    |>.trans_eq (integral_flight_shear (u/ε) f)

/-- The integral over a transported box of the entropy at time t
is controlled by the global entropy at the same time. -/
theorem entropy_shift (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (u R : ℝ) :
    Integrable (fun z => entropyTerm z.2 (F t (flow ε u z).1 z.2)) (square R) ∧
      (∫ z, entropyTerm z.2 (F t (flow ε u z).1 z.2) ∂square R) ≤ entropy (F t) := by
  refine whole_shift (h.entropy_law.finite t ht) ?_ ε u R
  filter_upwards [h.nonnegative _ ht] with z hz
  exact (sq_nonneg _).trans (sqrt_entropy _ hz)

/-- The column of the squared rate costs no additional factor. -/
theorem rate_shift (hr : RateInt ε F t) (u R : ℝ) :
    Integrable (fun z => rateColumn ε F t (flow ε u z)) (square R) ∧
      (∫ z, rateColumn ε F t (flow ε u z) ∂square R) ≤ rateEnergy ε F t := by
  have ha := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel)
    collisionMeasure
  let g (p : Vel × LerayEntropy.Pair) := rate ε F t p.1 p.2 ^ 2
  have hi := ha.integrable_comp_of_integrable (g := g) hr
  have hc : Integrable (rateColumn ε F t) (volume.prod volume) := hi.integral_prod_left
  have he : (∫ z, rateColumn ε F t z ∂volume.prod volume) = rateEnergy ε F t :=
    (integral_prod _ hi).symm.trans (ha.integral_comp (MeasurableEquiv.measurableEmbedding _) g)
  rw [← he]
  exact whole_shift hc (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) ε u R

/-- The fluctuation column is independent of the observed velocity
before transport. Integrating over this velocity costs one ball volume. -/
theorem fluct_shift (hf : SquareBound (volume.prod volume)
    (Function.uncurry (fluct ε F t)) C) (u R : ℝ) :
    Integrable (fun z => fluctColumn ε F t (flow ε u z).1) (square R) ∧
      (∫ z, fluctColumn ε F t (flow ε u z).1 ∂square R) ≤ ballSize R * C := by
  let f (z : Phase) := fluctColumn ε F t z.1
  have hi : Integrable f (volume.prod (BV R)) := hf.int.integral_prod_left.comp_fst _
  have hp := preserve_ball ε u R
  have hh := hp.integrable_comp_of_integrable hi
  have hm : square R ≤ volume.prod (BV R) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  refine ⟨hh.mono_measure hm,?_⟩
  have hn : 0 ≤ᵐ[volume.prod (BV R)] f ∘ flow ε u :=
    ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _
  refine (integral_mono_measure hm hn hh).trans ?_
  change (∫ z, f (flow ε u z) ∂volume.prod (BV R)) ≤ _
  rw [hp.integral_comp (flightShear (u/ε)).measurableEmbedding f,integral_prod_symm _ hi]
  simp only [f,fluctColumn,integral_const,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact (integral_prod _ hf.int).symm.trans_le hf.le


end BoltzmannBlowup.Fluid.LerayFlight
