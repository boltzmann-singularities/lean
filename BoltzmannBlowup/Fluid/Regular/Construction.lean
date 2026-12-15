module

public import BoltzmannBlowup.Fluid.Regular.Moments
public import BoltzmannBlowup.Fluid.Regular.InitialIntegral
public import BoltzmannBlowup.Fluid.Regular.Weights
public import BoltzmannBlowup.Fluid.Regular.Through
public import BoltzmannBlowup.Fluid.Expansion.Approximation

/-!
# The regular Boltzmann family along a smooth fluid trajectory

The construction of `sec:regular` gives a positive classical gas over a
common interval extending beyond the chosen focus time. The leading
velocity is the viscosity-two trajectory. The thermally perturbed data
provide opposite density signs and preserve the entropy and weighted
preparation limits. The main result is `background`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S T B δ R L : ℝ} {U : Field} {ψ : Vel → ℝ}
    {p : ℝ → Vel → ℝ} {H : ℝ → Material}

/-- The initial slice of the physical gas is the explicitly prepared density. -/
theorem Evolution.initialDensity_eq
    (he : Evolution ε S B (Expansion.datum ε (U 0) ψ) H)
    (hε : 0 < ε) (hS : 0 ≤ S) (a : ℝ) (ha : a ∈ parameters ε) :
    physical ε (H a) 0 = initialDensity ε (U 0) ψ a := by
  funext x v
  rw [he.physical_initial hε hS a ha,Regular.initialDensity_eq]

private theorem Evolution.toBackground
    (he : Evolution ε S B (Expansion.datum ε (U 0) ψ) H)
    (hε : 0 < ε) (hS : 0 < S) (hT : T ∈ Icc 0 S)
    (hp : Prepared ε (Expansion.datum ε (U 0) ψ))
    (hs : SeedBounds (U 0) ψ R L) (hψ : ψ 0 = 1)
    (hi : ∀ a ∈ parameters ε, InitialBounds ε δ (U 0) ψ a)
    (hm : SignedMoments ε S U ψ (fun a => physical ε (H a)))
    (hsmall : ε * Real.sqrt ε / 2 + ε * Real.sqrt ε ≤ δ ∧ Real.sqrt ε / 2 ≤ δ) :
    Background ε T S δ U (fun a => physical ε (H a)) := by
  have hgap : 0 < ε * Real.sqrt ε / 2 := by positivity
  refine ⟨he.regularFamily hp hε hS,⟨R,hs.radius,?_⟩,?_,?_,
    hm.approx hε hs.thermal hsmall,(lt_add_of_pos_right 1 hgap).trans_le (hm.above hT hψ),
    (hm.below hT hψ).trans_lt (sub_lt_self 1 hgap)⟩
  · intro a ha x v hx
    rw [he.initialDensity_eq hε hS.le a ha]
    exact initialDensity_outside (hs.outside x hx).1 (hs.outside x hx).2 ε a v
  · intro a ha
    rw [he.initialDensity_eq hε hS.le a ha]
    exact ⟨(hi a ha).entropy_int,(hi a ha).entropy_le⟩
  · intro a ha
    have hdev : initialError ε U (physical ε (H a)) = initialDeviation ε (U 0) ψ a := by
      funext x v
      rw [initialError,he.initialDensity_eq hε hS.le a ha,initialDeviation]
    rw [hdev]
    exact ⟨(hi a ha).initial_int,(hi a ha).initial_le⟩

private theorem continuous_initial (hS : 0 ≤ S) (hU : HydroSolution S U p) :
    Continuous (U 0) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => ((hU.velocity i).smooth 0 ⟨le_rfl,hS⟩).continuous)

/-- The quadratic preparation admits the stronger Maxwellian lower bound
and explicit opposite margins at the two endpoints. -/
theorem quadratic_background (hT : 0 < T) (hS : T < S)
    (hU : HydroSolution S U p) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Background ε T S δ U G ∧
      (∃ c > (0:ℝ), ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
        c * M v ≤ G a t x v) ∧
      1 + ε * Real.sqrt ε / 2 ≤ rho (G (-Real.sqrt ε)) T 0 ∧
      rho (G (Real.sqrt ε)) T 0 ≤ 1 - ε * Real.sqrt ε / 2 := by
  have hs := hT.trans hS
  obtain ⟨A,hA,ha⟩ := Expansion.approximation hs hU
  obtain ⟨C,hC,hc⟩ := Energy.comparison S A hs.le hA
  obtain ⟨K,hK,hk⟩ := exists_momentBound
  obtain ⟨η,hη,hacc⟩ := eventually_accurate hC hK
  obtain ⟨V,ψ,hV,hψ,hb,hcψ,hsψ,happ⟩ := ha η hη
  obtain ⟨R,L,hseed⟩ := seed_bounds (continuous_initial hs.le hU) hU.compact
    hcψ.continuous hsψ hb
  filter_upwards [self_mem_nhdsWithin,happ,hacc V hV,hseed.eventually_initial hδ,
    eventually_moments_small hδ] with ε hε hdata had hi hsmall
  have h : ApproximateData ε S A V η U ψ (Expansion.datum ε (U 0) ψ) :=
    ⟨hV,hη,hdata.1,hdata.2⟩
  obtain ⟨B,H,he⟩ := h.evolution hε hC hc had.1
  have hm := h.moments hε hc hk had he
  have ht : T ∈ Icc 0 S := ⟨hT.le,hS.le⟩
  obtain ⟨c,_,hc',_,hl⟩ := he.gaussian h.prepared
  exact ⟨_,he.toBackground hε hs ht h.prepared hseed hψ hi hm hsmall,
    ⟨c,hc',fun a ha t htm x v => (hl a ha t htm x v).1⟩,hm.above ht hψ,hm.below ht hψ⟩

/-- A regular background on a closed interval extending through the focus,
with both signs of the terminal density and uniform control over the entire
preparation range. The positive quadratic initial correction and static
thermal cutoff suffice for every sufficiently small Knudsen number. -/
theorem background (hT : 0 < T) (hS : T < S) (hU : HydroSolution S U p) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Background ε T S δ U G := by
  filter_upwards [quadratic_background hT hS hU hδ] with ε h
  obtain ⟨G,hG,_⟩ := h
  exact ⟨G,hG⟩

end BoltzmannBlowup.Fluid.Regular
