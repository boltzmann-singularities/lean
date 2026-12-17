module

public import Boltzmann.Data.Line
public import Boltzmann.Data.Transport

/-!
# The characteristic identity implies the distributional equation

In §5, `eq:boltz` (1.1), the change of variables x = y + tv preserves phase volume
on the time slab. We combine this fact with one-dimensional integration by parts
for the mild solution on each line. The theorem `distributional_of_characteristic`
applies for every integrable source.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set
open scoped ContDiff

/-- The joint change between characteristic coordinates and physical coordinates. -/
def slabFlight : ℝ × Vel × Vel ≃ᵐ ℝ × Vel × Vel where
  toFun z := (z.1, z.2.1 + z.1 • z.2.2, z.2.2)
  invFun z := (z.1, z.2.1 - z.1 • z.2.2, z.2.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × Vel × Vel => (z.1, z.2.1 + z.1 • z.2.2, z.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × Vel × Vel => (z.1, z.2.1 - z.1 • z.2.2, z.2.2))
    fun_prop

/-- Free flight at the time coordinate preserves spacetime volume on the slab. -/
theorem measurePreserving_slabFlight :
    MeasurePreserving slabFlight ((volume.restrict (Ioo (0 : ℝ) 2)).prod volume)
      (volume.restrict openSlab) := by
  rw [openSlab, Measure.volume_eq_prod ℝ (Vel × Vel), ← Measure.restrict_prod_eq_prod_univ]
  exact (MeasurePreserving.id _).skew_product
    (g := fun (t : ℝ) (z : Vel × Vel) => (z.1 + t • z.2, z.2))
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun t => (measurePreserving_flight_shear t).map_eq)

/-- The transport derivative of a smooth test is continuous. -/
theorem continuous_transportTest {φ : ℝ × Vel × Vel → ℝ} (hc : ContDiff ℝ ∞ φ) :
    Continuous (transportTest φ) :=
  (hc.continuous_fderiv (by simp)).clm_apply (g := fun z : ℝ × Vel × Vel => ((1 : ℝ), z.2.2, (0 : Vel))) (by fun_prop)

/-- A transport derivative cannot enlarge the support of a compactly supported test. -/
theorem compactSupport_transportTest {φ : ℝ × Vel × Vel → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (transportTest φ) := by
  apply (hc.fderiv ℝ).mono
  intro z hz
  exact fun he => hz (by rw [transportTest, he]; rfl)

/-- The mild identity with an integrable density and source gives a
distributional solution on the open slab. The source may be singular
on the slice t = 1. -/
theorem distributional_of_characteristic {f Q : Gas}
    (hf : IntegrableOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) openSlab)
    (hQ : IntegrableOn (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2) openSlab)
    (hid : CharacteristicIdentity f Q) : Distributional f Q := by
  intro φ hc hcompact hs
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuous hc.continuous
  have ht := continuous_transportTest hc
  obtain ⟨C, hC⟩ := (compactSupport_transportTest hcompact).exists_bound_of_continuous ht
  have hL := hf.integrable.mul_bdd ht.aestronglyMeasurable (Eventually.of_forall hC)
  have hR := hQ.integrable.mul_bdd hc.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  refine ⟨hL, hR, ?_⟩
  have hMP := measurePreserving_slabFlight
  have hS := hMP.integrable_comp_of_integrable hQ.integrable
  have hL' := hMP.integrable_comp_of_integrable hL
  have hR' := hMP.integrable_comp_of_integrable hR
  rw [← hMP.integral_comp slabFlight.measurableEmbedding
      (fun z => f z.1 z.2.1 z.2.2 * transportTest φ z),
    ← hMP.integral_comp slabFlight.measurableEmbedding (fun z => Q z.1 z.2.1 z.2.2 * φ z)]
  refine Eq.trans (congrArg₂ (· + ·) (integral_prod_symm _ hL') (integral_prod_symm _ hR')) ?_
  refine (integral_add hL'.integral_prod_right hR'.integral_prod_right).symm.trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [hS.prod_left_ae] with z hz
  exact distributional_line hid hc hs z.1 z.2 hz

end Boltzmann
