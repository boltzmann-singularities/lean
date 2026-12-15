module

public import BoltzmannBlowup.Fluid.GapEnergy.Embedding
public import BoltzmannBlowup.Fluid.HeatExpansion.Main

/-!
# The gap estimate for the transported heat expansion

This instantiates the §2.2 inequality in `sec:regular` with the actual
coefficients and residuals of the two-term expansion. It holds uniformly
over all amplitudes of absolute value at most one, including the range
|a| ≤ √ε used in `eq:approx`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

/-- The numerical expression for the error agrees with the two-term
decomposition g − g₀ − εg₁ at every space, time and velocity point. -/
theorem error_eq (ε S : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) (a : ℝ) (g : Gas)
    (t : ℝ) (x v : Vel) :
    let P := Thermal.Profile.value S U p θ a t x
    (g - Thermal.Profile.approximation ε S U p θ a) t x v =
      g t x v - P.g₀ v - ε * P.g₁ v := by
  simp only [Pi.sub_apply,Thermal.Profile.approximation,Thermal.Profile.Point.profile_eq,
    sub_add_eq_sub_sub]

/-- Uniform bounds for the expansion and the exact residual equation. -/
structure ThermalBounds (S B V : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) : Prop where
  /-- Bound on squared spatial derivatives of coefficients and residuals. -/
  nonneg : 0 ≤ B
  /-- Bound for the squared difference from the leading mode, divided by ε². -/
  diff_nonneg : 0 ≤ V
  /-- Both coefficients have the same spatial regularity. -/
  coeff : ∀ a : ℝ, |a| ≤ 1 →
    let P := Thermal.Profile.value S U p θ a
    Controlled S (fun t x => (P t x).g₀) B ∧ Controlled S (fun t x => (P t x).g₁) B
  /-- The expansion solves the transport equation with the printed residuals. -/
  profile : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ a : ℝ, |a| ≤ 1 →
    let P := Thermal.Profile.value S U p θ a
    Profile ε S B (Thermal.Profile.approximation ε S U p θ a)
      (fun t x => (P t x).residualZero) (fun t x => (P t x).residualOne)
  /-- Removing the corrector costs order ε in every initial derivative. -/
  initial : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ a : ℝ, |a| ≤ 1 →
    Thermal.SmallInitial (V * ε ^ 2) (Thermal.Profile.approximation ε S U p θ a 0)
      (Thermal.leading U θ a 0)
  /-- Removing it at a fixed position also costs order ε. -/
  slice : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ a : ℝ, |a| ≤ 1 → ∀ t ∈ Icc 0 S, ∀ x,
    SquareBound volume
      (fun v => Thermal.Profile.approximation ε S U p θ a t x v -
        Thermal.leading U θ a t x v) (V * ε ^ 2)

variable {ε S T B V c a t : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {g : Gas}

/-- The conditions on both fluid fields supply all the needed bounds. -/
theorem thermal_bounds (hS : 0 ≤ S) (hu : HydroSolution S U p) (hh : Thermal.Heat S U θ) :
    ∃ B V, ThermalBounds S B V U p θ := by
  obtain ⟨A,V,hA,hV,hb⟩ := Thermal.corrected_uniform hS hu hh
  obtain ⟨B,hB,hr⟩ := Thermal.Profile.uniform hu hh
  have h₁ := le_add_of_nonneg_right (a := A) hB
  have h₂ := le_add_of_nonneg_left (a := B) hA
  refine ⟨A+B,V,add_nonneg hA hB,hV,fun a ha => ?_,fun ε hε a ha => ?_,
    fun ε hε a ha => (hb ε hε a ha).2.1,fun ε hε a ha => (hb ε hε a ha).2.2⟩
  · obtain ⟨h₀,hg,_⟩ := hr a ha
    exact ⟨h₀.widen h₂,hg.widen h₂⟩
  · obtain ⟨_,_,h₀,hg,hz⟩ := hr a ha
    exact ⟨(hb ε hε a ha).1.1.widen h₁,h₀.widen h₂,hg.widen h₂,
      fun t ht i x => hz t ht i.val x,fun _ ht => Thermal.Profile.residual hu hh hε.1 a ht⟩

/-- Uniform H² bounds for the two coefficients g₀ and g₁ and the actual
residuals R₀ and R₁. No power of ε has been absorbed in these bounds. -/
theorem ThermalBounds.norms (h : ThermalBounds S B V U p θ) (ha : |a| ≤ 1)
    (ht : t ∈ Icc 0 S) :
    let P := Thermal.Profile.value S U p θ a
    let K := Real.sqrt (Fintype.card H2.Index * B)
    E (fun t x => (P t x).g₀) t ≤ K ∧ E (fun t x => (P t x).g₁) t ≤ K ∧
    E (fun t x => (P t x).residualZero) t ≤ K ∧
    E (fun t x => (P t x).residualOne) t ≤ K := by
  obtain ⟨h₀,h₁⟩ := h.coeff a ha
  have hr := h.profile 1 ⟨zero_lt_one,le_rfl⟩ a ha
  exact ⟨E_bound h₀ ht,E_bound h₁ ht,E_bound hr.leading ht,E_bound hr.next ht⟩

/-- The differential inequality for the actual thermal profile on any
shorter existence interval. -/
theorem ThermalBounds.differential (h : ThermalBounds S B V U p θ) (hgap : Gap c)
    (hε : ε ∈ Ioc (0:ℝ) 1) (ha : |a| ≤ 1) (hT : T ≤ S) (hg : Fluctuation ε T g) :
    Differential ε T c (energyCoefficient B) (g - Thermal.Profile.approximation ε S U p θ a) :=
  ((h.profile ε hε a ha).mono hT).differential hgap hε.1 hg

/-- Uniform positive gap and comparison constants for the second-order
energy inequality of §2.2, without requiring a small error. -/
theorem thermal_differential (hS : 0 ≤ S) (hu : HydroSolution S U p)
    (hh : Thermal.Heat S U θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Gap c ∧
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ a : ℝ, |a| ≤ 1 → ∀ T ≤ S, ∀ g, Fluctuation ε T g →
        Differential ε T c C (g - Thermal.Profile.approximation ε S U p θ a) := by
  obtain ⟨c,hc,hgap⟩ := velocity_gap
  obtain ⟨B,_,hb⟩ := thermal_bounds hS hu hh
  exact ⟨c,energyCoefficient B,hc,energyCoefficient_pos B,hgap,
    fun _ hε _ ha _ hT _ hg => hb.differential hgap hε ha hT hg⟩

end BoltzmannBlowup.Fluid.GapEnergy
