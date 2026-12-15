module

public import BoltzmannBlowup.Fluid.GapEnergy.Identification
public import BoltzmannBlowup.Fluid.Thermal.Approximation

/-!
# Exact Maxwellian preparation via the spatial spectral-gap argument

The supplementary proof of §2.2 (`sec:regular`) gives the same prepared
solution statement and `eq:approx` as the collision-form proof. It also
records the differential inequality and spatial error bound for the
actual smooth fluctuations. The constants are independent of amplitude
and mean free path. The main declarations are `thermal_differential`,
`approximate_with_gap`, `approximate_mild` and `approximate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GapEnergy

open BoltzmannBlowup.Fluid.Regular

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- The physical solution starting from the exact local Maxwellian
obeys (2.1) and admits fluctuations satisfying the displayed H² energy
inequality on the whole time slab with common positive constants. -/
theorem approximate_with_gap (hS : 0 < S) (hu : HydroSolution S U p)
    (hh : Thermal.Heat S U θ) (hp : Thermal.Seed (θ 0)) :
    ∃ c C L K : ℝ, 0 < c ∧ 0 < C ∧ 0 < L ∧ 0 < K ∧ Gap c ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Thermal.Prepared ε S K U θ G ∧
        Realized ε S c C L U p θ G := by
  obtain ⟨c,hc,hgap⟩ := velocity_gap
  obtain ⟨B,V,hb⟩ := thermal_bounds hS.le hu hh
  obtain ⟨D,hD,hd⟩ := Thermal.maxwell_data hS hu hh hp
  obtain ⟨P,hP,he⟩ := hb.evolution hS hu hh hc hgap hD
  obtain ⟨A,hA,ha⟩ := Thermal.maxwell_entropy hS hu hp
  obtain ⟨K,hK,hk⟩ := Thermal.maxwell_preparation hS hu hp hD
  refine ⟨c,energyCoefficient B,Real.sqrt (errorFactor S c B D V),P+A+K,hc,energyCoefficient_pos B,
    Real.sqrt_pos.2 (errorFactor_pos S c B hD hb.diff_nonneg),by positivity,hgap,?_⟩
  filter_upwards [self_mem_nhdsWithin,hd,he,ha] with ε hε hm hs ht
  have hε' : 0 < ε := hε
  obtain ⟨G,hG,hg,hi,hj⟩ := hs _ hm.1 hm.2
  have h₀ (a) (ha : a ∈ parameters ε) : G a 0 = Thermal.initial ε (U 0) (θ 0) a := by
    funext x v
    rw [hi a ha,Thermal.ExactData.reconstruct hε']
  refine ⟨G,⟨hG,h₀,fun a h t ht x => (hj a h t ht x).trans ?_,?_,?_⟩,hg⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hε'.le
  · intro a h
    rw [h₀ a h]
    exact ⟨(ht a h).1,(ht a h).2.trans (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity))⟩
  · intro a h
    have hx := hk ε hε' a (hm.2 a h)
    have hid : initialError ε U (G a) =
        initialError ε U (fun _ => Thermal.initial ε (U 0) (θ 0) a) := by
      funext x v
      simp only [initialError,h₀ a h]
    rw [hid]
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

/-- The regular preparation theorem in the same form as `Thermal.approximate`,
now using the spectral gap and exactly two spatial derivatives for stability. -/
theorem approximate (hS : 0 < S) (hu : HydroSolution S U p)
    (hh : Thermal.Heat S U θ) (hp : Thermal.Seed (θ 0)) :
    ∃ K > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Thermal.Prepared ε S K U θ G := by
  obtain ⟨_,_,_,K,_,_,_,hK,_,h⟩ := approximate_with_gap hS hu hh hp
  exact ⟨K,hK,h.mono fun _ hε => ⟨_,hε.choose_spec.1⟩⟩

/-- The same solutions are mild solutions of the H² Cauchy problem.
The norms in the energy inequality are Hilbert norms, with the actual
orthogonal projection onto the kernel of the linearised operator in X. -/
theorem approximate_mild (hS : 0 < S) (hu : HydroSolution S U p)
    (hh : Thermal.Heat S U θ) (hp : Thermal.Seed (θ 0)) :
    ∃ c C L K : ℝ, 0 < c ∧ 0 < C ∧ 0 < L ∧ 0 < K ∧ Gap c ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Thermal.Prepared ε S K U θ G ∧
        MildFamily ε S c C L U p θ G := by
  obtain ⟨c,C,L,K,hc,hC,hL,hK,hgap,h⟩ := approximate_with_gap hS hu hh hp
  obtain ⟨_,_,hb⟩ := thermal_bounds hS.le hu hh
  refine ⟨c,C,L,K,hc,hC,hL,hK,hgap,?_⟩
  filter_upwards [h,Ioc_mem_nhdsGT zero_lt_one] with ε hε he
  obtain ⟨G,hG,hr⟩ := hε
  exact ⟨G,hG,hr.mild hG.toRegularGas hb he⟩

end BoltzmannBlowup.Fluid.GapEnergy
