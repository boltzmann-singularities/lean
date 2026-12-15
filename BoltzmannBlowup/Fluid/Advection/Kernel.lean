module

public import BoltzmannBlowup.Fluid.Advection.Slices
public import BoltzmannBlowup.Fluid.Energy.Collision

/-!
# Gaussian propagation for the temperature

The heat kernel of diffusivity three in §2 (`sec:regular`) is a
translated Gaussian average. `heat_word` commutes it with spatial
derivatives, and `heat_square` proves its L² contraction property.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

open Energy (SquareBound)

/-- Standard deviation of the free heat kernel. -/
def spread (t : ℝ) : ℝ := Real.sqrt (6 * t)

/-- A Gaussian average at an arbitrary spatial scale. -/
def mean (a : ℝ) (f : Vel → ℝ) (x : Vel) :=
  ∫ y, f (x + a • y) * M y

/-- The homogeneous heat propagator at diffusivity three. -/
def heat (t : ℝ) (f : Vel → ℝ) := mean (spread t) f

variable {f : Vel → ℝ} {t B : ℝ}

/-- The spatial scale is continuous even at zero. -/
theorem spread_continuous : Continuous spread := by unfold spread; fun_prop

/-- The initial value is attained pointwise. -/
theorem heat_zero (f : Vel → ℝ) : heat 0 f = f := by
  funext x
  simp [heat,mean,spread,integral_const_mul,integral_M]

/-- Control of every derivative of the integrand of the Gaussian average. -/
theorem mean_control (hf : Slice f) (a : ℝ) :
    Controlled volume (fun y x => f (x + a • y) * M y) := by
  refine ⟨ae_of_all _ fun y => ?_,fun x => ?_,fun l => ?_⟩
  · exact (hf.smooth.comp (contDiff_id.add contDiff_const)).mul contDiff_const
  · exact ((hf.smooth.continuous.comp (show Continuous (fun y : Vel => x + a • y)
      by fun_prop)).mul continuous_M).aestronglyMeasurable
  · obtain ⟨B,_,hb⟩ := hf.bound l
    refine ⟨fun y => M y * B,integrable_M.mul_const B,ae_of_all _ fun y x => ?_⟩
    have hd : ContDiff ℝ ∞ (fun z => f (z + a • y)) :=
      hf.smooth.comp (show ContDiff ℝ ∞ (fun z : Vel => z + a • y) by fun_prop)
    simp_rw [mul_comm _ (M y)]
    rw [Expansion.coordinate_scale hd,hf.translate,abs_mul,abs_of_pos (M_pos y)]
    exact mul_le_mul_of_nonneg_left (hb _) (M_pos y).le

/-- Integrability at each position. -/
theorem heat_integrable (hf : Slice f) (t : ℝ) (x : Vel) :
    Integrable (fun y => f (x + spread t • y) * M y) :=
  (mean_control hf _).integrable x

/-- Every spatial derivative passes through the Gaussian integral. -/
theorem heat_word (hf : Slice f) (t : ℝ) (l : List Idx) :
    xDeriv l (heat t f) = heat t (xDeriv l f) := by
  funext x
  unfold heat mean
  rw [(mean_control hf (spread t)).formula]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hd : ContDiff ℝ ∞ (fun z => f (z + spread t • y)) := hf.smooth.comp
    (show ContDiff ℝ ∞ (fun z : Vel => z + spread t • y) by fun_prop)
  simp_rw [mul_comm _ (M y)]
  rw [Expansion.coordinate_scale hd,hf.translate]

/-- The Gaussian average contracts the supremum norm. -/
theorem heat_bound (hb : ∀ y, |f y| ≤ B) (t : ℝ) (x : Vel) :
    |heat t f x| ≤ B := by
  rw [← Real.norm_eq_abs,heat,mean]
  refine (norm_integral_le_of_norm_le (integrable_M.const_mul B)
    (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (M_pos y)]
    exact mul_le_mul_of_nonneg_right (hb _) (M_pos y).le
  · rw [integral_const_mul,integral_M,mul_one]

/-- Smooth bounded functions retain their derivative bounds under heat propagation. -/
theorem heat_slice (hf : Slice f) (t : ℝ) : Slice (heat t f) where
  smooth := (mean_control hf _).contDiff
  bound l := by
    obtain ⟨B,hB,hb⟩ := hf.bound l
    rw [heat_word hf]
    exact ⟨B,hB,heat_bound hb t⟩

/-- Partial Gaussian integration after a measure-preserving shear contracts L². -/
theorem heat_square (hf : SquareBound volume f B) (t : ℝ) :
    SquareBound volume (heat t f) B := by
  let T (z : Vel × Vel) := (z.1 + spread t • z.2,z.2)
  have hp : MeasurePreserving T (volume.prod volume) (volume.prod volume) := by
    have h := (MeasurePreserving.id (volume : Measure Vel)).skew_product
      (μc := (volume : Measure Vel)) (μd := volume)
      (g := fun y x => x + spread t • y) (by unfold Function.uncurry; fun_prop)
      (.of_forall fun y => (measurePreserving_add_right volume (spread t • y)).map_eq)
    exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)
  have hh := Energy.unit_sqrtM.project ((hf.tensor Energy.unit_sqrtM).comp hp)
  rw [mul_one] at hh
  have he (x y : Vel) : sqrtM y * (f (x + spread t • y) * sqrtM y) =
      f (x + spread t • y) * M y := by
    rw [mul_left_comm,← sq,sqrtM_sq]
  unfold heat mean
  simpa only [T,he] using hh

/-- Joint continuity of the heat average along a continuous family of
fields, with independently varying initial and elapsed times. -/
theorem heat_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {E : Set X} {S : ℝ} {g : Scalar} {r s : X → ℝ} {x : X → Vel}
    (hg : Bounded S g) (hr : ContinuousOn r E) (hs : ContinuousOn s E)
    (hx : ContinuousOn x E) (hm : MapsTo s E (Icc 0 S)) :
    ContinuousOn (fun a => heat (r a) (g (s a)) (x a)) E := by
  obtain ⟨B,_,hb⟩ := (hg.bound []).sup
  refine continuousOn_of_dominated
    (F := fun a y => g (s a) (x a + spread (r a) • y) * M y)
    (fun a ha => (heat_integrable (bounded_slice hg (hm ha)) _ _).aestronglyMeasurable)
    (fun a ha => ae_of_all _ fun y => ?_) (integrable_M.const_mul B)
    (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (M_pos y)]
    exact mul_le_mul_of_nonneg_right (hb () _ (hm ha) _) (M_pos y).le
  · have hc := hs.prodMk (hx.add ((spread_continuous.comp_continuousOn hr).smul
      (continuousOn_const (c := y))))
    exact (((hg.bound []).cont ()).comp hc (fun _ ha => ⟨hm ha,trivial⟩)).mul continuousOn_const

end BoltzmannBlowup.Fluid.Thermal.Advection
