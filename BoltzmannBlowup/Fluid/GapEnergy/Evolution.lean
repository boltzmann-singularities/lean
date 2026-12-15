module

public import BoltzmannBlowup.Fluid.GapEnergy.Thermal
public import BoltzmannBlowup.Fluid.ExactRegular.Solution
public import BoltzmannBlowup.Fluid.ExactRegular.Moments

/-!
# Existence and continuation by the second-order gap estimate

For `sec:regular` we now use the H² estimate to continue the smoothly
prepared solution on the whole interval, uniformly in the parameter.
The characteristic construction is the usual one for the regular gas.
The comparison and continuation bounds come from `Profile.estimates`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

/-- Squared H² error coefficient, taking account of both Taylor remainders. -/
def errorFactor (S c B D V : ℝ) : ℝ := factor S c B (2 * (D + V))

/-- The leading mode omits the first corrector. Its squared velocity error
is bounded by this coefficient times ε². -/
def leadingFactor (S c B D V : ℝ) : ℝ :=
  2 * (H2.pointConstant * errorFactor S c B D V + V) + 1

/-- A physical solution and its actual fluctuation satisfy the printed
differential inequality and the bootstrap conclusion at each amplitude. -/
def Realized (ε S c C L : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) (G : ℝ → Gas) : Prop :=
  ∀ a ∈ parameters ε, ∃ g : Gas, Fluctuation ε S g ∧
    (∀ t x v, G a t x v = M v + ε * sqrtM v * g t x v) ∧
    let e := g - Thermal.Profile.approximation ε S U p θ a
    Differential ε S c C e ∧ ∀ t ∈ Icc 0 S, E e t ≤ L * ε

variable {ε S T B V D c t a : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {d g : Gas}

/-- Positivity of the error coefficient for the corrected expansion. -/
theorem errorFactor_pos (S c B : ℝ) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    0 < errorFactor S c B D V := factor_pos _ _ _ (by positivity)

/-- Positivity of the coefficient for the uncorrected leading mode. -/
theorem leadingFactor_pos (S c B : ℝ) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    0 < leadingFactor S c B D V := by
  have := errorFactor_pos S c B hD hV
  have := H2.pointConstant_nonneg
  unfold leadingFactor
  positivity

/-- Uniform estimates for any smooth solution of the thermal initial
value problem, on any initial subinterval. -/
theorem ThermalBounds.compare (h : ThermalBounds S B V U p θ)
    (hu : HydroSolution S U p) (hh : Thermal.Heat S U θ)
    (hc : 0 < c) (hgap : Gap c) (hD : 0 ≤ D)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hs : errorFactor S c B D V * ε^2 ≤ 1)
    (hp : Thermal.PositiveData ε d) (ha : a ∈ parameters ε)
    (hi : Thermal.SmallInitial (D * ε^2) (d a) (Thermal.leading U θ a 0))
    (hT : T ∈ Icc 0 S) (hg : Fluctuation ε T g) (h₀ : g 0 = d a)
    (ht : t ∈ Icc 0 T) :
    E (g - Thermal.Profile.approximation ε S U p θ a) t ≤
      Real.sqrt (errorFactor S c B D V) * ε ∧
    ∀ x, SquareBound volume (g t x) (uniform B) ∧
      SquareBound volume (fun v => g t x v - Thermal.leading U θ a t x v)
        (leadingFactor S c B D V * ε^2) := by
  have ha' := (Expansion.amplitude_small hε.1 hε.2 ha).1
  have hr := h.profile ε hε a ha'
  have hI := Thermal.SmallInitial.comparison ha (hT.1.trans hT.2) hu hh hp hr.coeff hi
    (h.initial ε hε a ha')
  rw [← h₀] at hI
  have hV := h.diff_nonneg
  obtain ⟨hE,hx⟩ := hr.estimates hε.1 h.nonneg
    (show 0 ≤ 2 * (D + V) from by positivity) hc hgap hT.2 hg hI hs ht
  refine ⟨?_,fun x => ?_⟩
  · have hε' := hε.1
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (errorFactor_pos S c B hD hV).le]
    exact hE
  · obtain ⟨hg',he⟩ := hx x
    have hA := h.slice ε hε a ha' t (Icc_subset_Icc le_rfl hT.2 ht) x
    refine ⟨hg',?_⟩
    have hl : 2 * (H2.pointConstant * factor S c B (2 * (D + V)) * ε^2 + V * ε^2) ≤
        leadingFactor S c B D V * ε^2 := by
      unfold leadingFactor errorFactor
      linarith only [sq_nonneg ε]
    simpa only [sub_add_sub_cancel] using (he.add hA).widen hl

/-- The H² bootstrap removes the truncation in the classical construction. -/
theorem ThermalBounds.uniform_control (h : ThermalBounds S B V U p θ)
    (hu : HydroSolution S U p) (hh : Thermal.Heat S U θ)
    (hc : 0 < c) (hgap : Gap c) (hD : 0 ≤ D)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hs : errorFactor S c B D V * ε^2 ≤ 1)
    (hp : Thermal.PositiveData ε d)
    (hi : ∀ a ∈ parameters ε, Thermal.SmallInitial (D * ε^2) (d a) (Thermal.leading U θ a 0)) :
    UniformControl ε S (uniform B) d := by
  intro T hT K hK q t ht x
  have hg := hp.core.fluctuation_regular hε.1 hK hT.1 q
  have h₀ := fluctuation_initial hε.1 (q.mild.initial hT.1)
  have hb := ((h.compare hu hh hc hgap hD hε hs hp q.parameter (hi _ q.parameter)
    hT hg h₀ ht).2 x).1
  exact ⟨hb.int,hb.le⟩

/-- Continuation and (2.1) for the exact thermal expansion. We retain
the relation between the physical solution and its H² differential inequality. -/
theorem ThermalBounds.evolution (h : ThermalBounds S B V U p θ)
    (hS : 0 < S) (hu : HydroSolution S U p) (hh : Thermal.Heat S U θ)
    (hc : 0 < c) (hgap : Gap c) (hD : 0 ≤ D) :
    ∃ K > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ d, Thermal.PositiveData ε d →
    (∀ a ∈ parameters ε, Thermal.SmallInitial (D * ε^2) (d a) (Thermal.leading U θ a 0)) →
    ∃ G, Thermal.RegularGas ε S G ∧
      Realized ε S c (energyCoefficient B) (Real.sqrt (errorFactor S c B D V)) U p θ G ∧
      (∀ a ∈ parameters ε, ∀ x v, G a 0 x v = M v + ε * sqrtM v * d a x v) ∧
      (∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x,
        ‖current ε (G a) t x - U t x‖ +
          ε⁻¹ * |rho (G a) t x - 1 + ε * (a * θ t x)| ≤ K * ε) := by
  obtain ⟨K,hK,hk⟩ := Thermal.thermal_moment_bound
    (leadingFactor_pos S c B hD h.diff_nonneg)
  refine ⟨K,hK,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,factor_small S c B (2 * (D + V))]
    with ε hε hs d hp hi
  obtain ⟨_,H,he⟩ := hp.core.evolution hε.1 (uniform_nonneg h.nonneg)
    (h.uniform_control hu hh hc hgap hD hε hs hp hi)
  have hreg (a) (ha : a ∈ parameters ε) : Fluctuation ε S (fluctuation ε (H a)) :=
    hp.core.fluctuation_regular hε.1 he.nonneg hS.le (he.sample a ha)
  have hcomp (a) (ha : a ∈ parameters ε) (t) (ht : t ∈ Icc 0 S) :=
    h.compare hu hh hc hgap hD hε hs hp ha (hi a ha) ⟨hS.le,le_rfl⟩
      (hreg a ha) (he.initial hε.1 hS.le a ha) ht
  refine ⟨_,hp.regularGas he hε.1 hS,?_,he.physical_initial hε.1 hS.le,?_⟩
  · intro a ha
    exact ⟨_,hreg a ha,physical_expand hε.1 (H a),
      h.differential hgap hε (Expansion.amplitude_small hε.1 hε.2 ha).1 le_rfl (hreg a ha),
      fun t ht => (hcomp a ha t ht).1⟩
  · intro a ha t ht x
    obtain ⟨hg,hd⟩ := (hcomp a ha t ht).2 x
    exact hk (u := U t x) (θ := a * θ t x) hε.1 ((he.mild a ha).fluctuation_cont ht x)
      hg hd (physical_expand hε.1 (H a) t x)

end BoltzmannBlowup.Fluid.GapEnergy
