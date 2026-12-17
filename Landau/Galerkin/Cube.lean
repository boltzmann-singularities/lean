module

public import Landau.Data.Coordinates
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Phase cubes and the unit torus

For the Fourier–Galerkin approximation in §3.1, a continuous linear
chart identifies a large closed box in phase space with the centred
unit cube. Its boundary is null for six-dimensional Lebesgue measure.
The normalized torus integral therefore pulls back to the box integral
divided by the volume of the box.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped ContDiff ENNReal

namespace Landau.Galerkin

/-- The probability Haar measure used by Mathlib for torus Fourier analysis. -/
local instance cubeCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance : Measure.IsAddHaarMeasure (volume : Measure Phase) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- A phase box, including its choice of linear coordinates and scale. -/
structure Cube where
  /-- Change of variables sending the box onto the centred unit cube. -/
  chart : Phase ≃L[ℝ] (Direction → ℝ)

namespace Cube

/-- Lower corner of the reference cube. -/
def lower : Direction → ℝ := fun _ => -(1 / 2 : ℝ)

/-- Upper corner of the reference cube. -/
def upper : Direction → ℝ := fun i => lower i + 1

/-- The closed reference cube. -/
def cell : Set (Direction → ℝ) := Icc lower upper

/-- Half-open fundamental domain of the torus. -/
def domain : Set (Direction → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (lower i) (lower i + 1)}

/-- The phase box in the original $(y,v)$ coordinates. -/
def region (c : Cube) : Set Phase := c.chart ⁻¹' cell

/-- Quotient by the period lattice of the cube. -/
def toTorus (c : Cube) (q : Phase) : UnitAddTorus Direction :=
  fun i => (c.chart q i : UnitAddCircle)

variable (c : Cube)

/-- Smoothness of the chart on the entire phase space. -/
theorem contDiff_chart : ContDiff ℝ ∞ c.chart := c.chart.contDiff

/-- The map to the quotient is continuous, including on the faces. -/
theorem continuous_toTorus : Continuous c.toTorus := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply i).comp c.chart.continuous)

/-- Closed phase cubes are compact. -/
theorem compact : IsCompact c.region :=
  c.chart.toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- The phase cube is Lebesgue measurable. -/
theorem measurableSet_region : MeasurableSet c.region := c.compact.measurableSet

/-- All strict coordinate inequalities imply membership in the interior. -/
theorem mem_interior {q : Phase} (hq : ∀ i, |c.chart q i| < 1 / 2) :
    q ∈ interior c.region := by
  have h : ∀ᶠ p in 𝓝 q, ∀ i, |c.chart p i| < 1 / 2 := by
    refine eventually_all.mpr fun i => ?_
    have hi : Continuous (fun p => |c.chart p i|) :=
      ((continuous_apply i).comp c.chart.continuous).abs
    exact (hi.tendsto q).eventually (gt_mem_nhds (hq i))
  refine mem_interior_iff_mem_nhds.mpr (h.mono fun p hp => ?_)
  exact ⟨fun i => (abs_lt.mp (hp i)).1.le, fun i => by
    change c.chart p i ≤ -(1 / 2 : ℝ) + 1
    linarith [(abs_lt.mp (hp i)).2]⟩

/-- The centre is an interior point. -/
theorem zero_mem_interior : (0 : Phase) ∈ interior c.region :=
  c.mem_interior (fun i => by simp)

/-- Positivity of the real volume used in the Fourier normalisation. -/
theorem volume_pos : 0 < volume.real c.region :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0, c.zero_mem_interior⟩).ne'
    c.compact.measure_ne_top

/-- The Fourier normalisation has a nonzero denominator. -/
theorem volume_ne_zero : volume.real c.region ≠ 0 := c.volume_pos.ne'

/-- Ordinary coordinate cube with a common dilation in all six directions. -/
def scaled (a : ℝ) (ha : 0 < a) : Cube where
  chart := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q i => a * phaseCoord q i
      invFun := fun r => (WithLp.toLp 2 (fun i => r (true, i) / a),
        WithLp.toLp 2 (fun i => r (false, i) / a))
      left_inv := by
        intro q
        ext i <;> simp [phaseCoord, ha.ne']
      right_inv := by
        intro r
        funext d
        rcases d with ⟨b,i⟩
        cases b <;> simp [phaseCoord] <;> field_simp
      map_add' := by
        intro p q
        funext d
        rcases d with ⟨b,i⟩
        cases b <;> simp [phaseCoord, mul_add]
      map_smul' := by
        intro r q
        funext d
        rcases d with ⟨b,i⟩
        cases b <;> simp [phaseCoord, mul_left_comm] }

/-- One choice of the phase cube works for a whole compact set of supports. -/
theorem exists_containing {K : Set Phase} (hK : IsCompact K) :
    ∃ c : Cube, K ⊆ interior c.region := by
  obtain ⟨R,hR,h⟩ := hK.isBounded.exists_pos_norm_lt
  refine ⟨scaled (2 * R)⁻¹ (by positivity), fun q hq => mem_interior _ fun i => ?_⟩
  change |(2 * R)⁻¹ * phaseCoord q i| < 1 / 2
  have hi : |phaseCoord q i| < R := (norm_phaseCoord_le q i).trans_lt (h q hq)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * R)⁻¹), inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- The centred unit cube has volume one. -/
theorem volume_cell : volume cell = 1 := by
  simp [cell, Real.volume_Icc_pi, upper]

/-- The half-open parameter domain and closed cube differ only on null faces. -/
theorem domain_ae_cell : domain =ᵐ[volume] cell := by
  have he : domain = univ.pi (fun i => Ioc (lower i) (upper i)) := by
    ext x
    simp [domain, upper]
  rw [he, cell, volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc

/-- The linear Jacobian on the whole chart is the volume of its unit cell. -/
theorem map_chart : (volume : Measure Phase).map c.chart =
    volume c.region • (volume : Measure (Direction → ℝ)) := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ≥0∞, (volume : Measure Phase).map c.chart =
      a • (volume : Measure (Direction → ℝ)) :=
    ⟨Measure.addHaarScalarFactor ((volume : Measure Phase).map c.chart) volume,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hv : volume c.region = a := by
    rw [region, ← Measure.map_apply c.chart.continuous.measurable
      (show MeasurableSet cell from measurableSet_Icc), ha,
      smul_apply, volume_cell, smul_eq_mul, mul_one]
  exact ha.trans (by rw [hv])

/-- Change of variables to the half-open representative box. This identity
also holds for functions that are only specified pointwise. -/
theorem integral_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Direction → ℝ) → E) :
    (∫ q in c.region, f (c.chart q)) = volume.real c.region • ∫ x in domain, f x := by
  have he : (∫ x in cell, f x ∂(volume : Measure Phase).map c.chart) =
      ∫ q in c.region, f (c.chart q) :=
    setIntegral_map_equiv c.chart.toHomeomorph.toMeasurableEquiv f cell
  rw [← he, c.map_chart, Measure.restrict_smul, integral_smul_measure,
    setIntegral_congr_set domain_ae_cell]
  rfl

/-- Pullback of normalized torus integrals, for arbitrary real normed spaces. -/
theorem integral_torus_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus Direction → E) :
    (∫ q in c.region, f (c.toTorus q)) =
      volume.real c.region • ∫ x : UnitAddTorus Direction, f x := by
  rw [UnitAddTorus.integral_preimage f lower]
  exact c.integral_chart (fun x => f (fun i => (x i : UnitAddCircle)))

/-- Complex Fourier integrals on the phase box. -/
theorem integral_torus (f : UnitAddTorus Direction → ℂ) :
    (∫ q in c.region, f (c.toTorus q)) =
      (volume.real c.region : ℂ) * ∫ x : UnitAddTorus Direction, f x := by
  simpa only [Complex.real_smul] using c.integral_torus_smul f

/-- Real Fourier integrals on the phase box. -/
theorem integral_torus_real (f : UnitAddTorus Direction → ℝ) :
    (∫ q in c.region, f (c.toTorus q)) =
      volume.real c.region * ∫ x : UnitAddTorus Direction, f x :=
  c.integral_torus_smul f

/-- Pick the representative in the half-open box. -/
def fromTorus (x : UnitAddTorus Direction) : Phase :=
  c.chart.symm (UnitAddTorus.measurableEquivPiIoc lower x).1

/-- Measurability of the representative selected in the box. -/
theorem measurable_fromTorus : Measurable c.fromTorus :=
  c.chart.symm.continuous.measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc lower).measurable)

/-- The chosen representatives lie in the closed phase cube. -/
theorem fromTorus_mem (x : UnitAddTorus Direction) : c.fromTorus x ∈ c.region := by
  have h := (UnitAddTorus.measurableEquivPiIoc lower x).2
  rw [region, mem_preimage, fromTorus, c.chart.apply_symm_apply]
  exact ⟨fun i => (h i).1.le, fun i => (h i).2⟩

/-- Projecting a chosen representative recovers the original torus point. -/
@[simp] theorem toTorus_fromTorus (x : UnitAddTorus Direction) :
    c.toTorus (c.fromTorus x) = x := by
  unfold toTorus fromTorus
  rw [c.chart.apply_symm_apply]
  exact (UnitAddTorus.measurableEquivPiIoc lower).symm_apply_apply x

/-- In the other direction the inverse identity holds in the half-open cube. -/
theorem fromTorus_toTorus_of_mem {q : Phase} (hq : c.chart q ∈ domain) :
    c.fromTorus (c.toTorus q) = q := by
  let e := UnitAddTorus.measurableEquivPiIoc lower
  let p : {x : Direction → ℝ // ∀ i, x i ∈ Ioc (lower i) (lower i + 1)} := ⟨c.chart q, hq⟩
  change c.chart.symm (e (e.symm p)).1 = q
  rw [e.apply_symm_apply]
  exact c.chart.symm_apply_apply q

/-- The faces not included among the representatives have zero volume. -/
theorem chart_mem_domain_ae : ∀ᵐ q ∂volume.restrict c.region, c.chart q ∈ domain := by
  have h : ∀ᵐ x ∂(volume : Measure Phase).map c.chart, x ∈ domain ↔ x ∈ cell := by
    rw [c.map_chart]
    exact Measure.ae_smul_measure domain_ae_cell _
  have hp := ae_of_ae_map c.chart.continuous.measurable.aemeasurable h
  filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem c.measurableSet_region] with q h₁ h₂
  exact h₁.mpr h₂

/-- Almost every point in the phase cube is its own chosen representative. -/
theorem fromTorus_toTorus_ae : ∀ᵐ q ∂volume.restrict c.region, c.fromTorus (c.toTorus q) = q :=
  c.chart_mem_domain_ae.mono fun _ hq => c.fromTorus_toTorus_of_mem hq

/-- A continuous box datum has a square-integrable representative on the
torus even when the values on opposite faces do not agree. -/
theorem exists_torus_rep (f : Phase → ℝ) (hf : Continuous f) :
    ∃ g : UnitAddTorus Direction → ℂ, MemLp g 2 ∧
      ∀ᵐ q ∂volume.restrict c.region, g (c.toTorus q) = (f q : ℂ) := by
  obtain ⟨M,hM⟩ := c.compact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨fun x => (f (c.fromTorus x) : ℂ), ?_, ?_⟩
  · refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
      (hf.measurable.comp c.measurable_fromTorus)).aestronglyMeasurable M
      (Eventually.of_forall fun x => ?_)
    simpa using hM _ (c.fromTorus_mem x)
  · filter_upwards [c.fromTorus_toTorus_ae] with q hq
    exact congrArg (fun p => (f p : ℂ)) hq

end Cube
end Landau.Galerkin
