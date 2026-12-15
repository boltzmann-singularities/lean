module

public import BoltzmannBlowup.Fluid.ExactRegular.Main
public import BoltzmannBlowup.Fluid.ExactRegular.Tail
public import BoltzmannBlowup.Fluid.HeatExpansion.Approximation
public import BoltzmannBlowup.Fluid.ExactData.Main
public import BoltzmannBlowup.Fluid.MaxwellEntropy.Preparation

/-!
# The regular solution with the manuscript's Maxwellian preparation

Estimate (2.1), `eq:approx`. The estimates hold uniformly from the initial
time to the right endpoint, including all admissible density parameters.
The datum uses the transported temperature with diffusivity three. The
preparation estimates are stated for the initial values of this same gas.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular

variable {T S ε C a δ : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {ψ : Vel → ℝ} {G : ℝ → Gas}

/-- The regular family of §2 with exact density, mean and temperature at
time zero. The constant is independent of ε and of the parameter a. -/
structure Prepared (ε S C : ℝ) (U : Field) (θ : ℝ → Vel → ℝ) (G : ℝ → Gas) : Prop
    extends RegularGas ε S G where
  /-- The shifted and dilated Maxwellian, with no truncation in velocity. -/
  initial_eq : ∀ a ∈ parameters ε, G a 0 = initial ε (U 0) (θ 0) a
  /-- Pointwise form of (2.1) for every time and position. -/
  estimate : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x,
    ‖current ε (G a) t x - U t x‖ +
      ε⁻¹ * |rho (G a) t x - 1 + ε * (a * θ t x)| ≤ C * ε
  /-- Relative entropy preparation for the smooth data. -/
  entropy_bound : ∀ a ∈ parameters ε,
    Integrable (fun z : Phase => entropyTerm z.2 (G a 0 z.1 z.2)) (volume.prod volume) ∧
    |(ε^2)⁻¹ * entropy (G a 0) - (∫ x, ‖U 0 x‖^2) / 2| ≤ C * (a^2 + ε * |a|)
  /-- The weighted first order preparation, including finiteness. -/
  deviation : ∀ a ∈ parameters ε,
    Integrable (phaseWeight 2 (initialError ε U (G a))) (volume.prod volume) ∧
    phaseNorm 2 (initialError ε U (G a)) ≤ C * (ε + |a|)

/-- Exact thermal preparation and velocity-integral closeness for a single family. -/
theorem approximate_near (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ)
    (hp : Seed (θ 0)) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Prepared ε S C U θ G ∧ Near ε S C G := by
  obtain ⟨B,V,hB,hV,hc⟩ := corrected hS hu h
  obtain ⟨D,hD,hd⟩ := maxwell_data hS hu h hp
  obtain ⟨L,hL,hl⟩ := exact_evolution_near hS hB hV hD hu h
  obtain ⟨A,hA,ha⟩ := maxwell_entropy hS hu hp
  obtain ⟨K,hK,hk⟩ := maxwell_preparation hS hu hp hD
  refine ⟨L+A+K, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc, hd, hl, ha] with ε he hr hm hs ht
  have hε : 0 < ε := he
  obtain ⟨F,hf,hi,hj,hnear⟩ := hs _ hm.1 hm.2 hr
  have h₀ (a) (h : a ∈ parameters ε) : F a 0 = initial ε (U 0) (θ 0) a := by
    funext x v
    rw [hi a h, ExactData.reconstruct hε]
  refine ⟨F,?_,hnear.mono hε.le (by linarith)⟩
  refine ⟨hf,h₀,fun a h t ht x => (hj a h t ht x).trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hε.le
  · intro a h
    rw [h₀ a h]
    exact ⟨(ht a h).1,(ht a h).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  · intro a h
    have hh := hk ε hε a (hm.2 a h)
    have hid : initialError ε U (F a) =
        initialError ε U (fun _ => initial ε (U 0) (θ 0) a) := by
      funext x v
      simp only [initialError, h₀ a h]
    rw [hid]
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

/-- Existence and estimate (2.1) for the exact initial distribution in §2. -/
theorem approximate (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ)
    (hp : Seed (θ 0)) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G, Prepared ε S C U θ G := by
  obtain ⟨C,hC,hc⟩ := approximate_near hS hu h hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with ε hε
  obtain ⟨G,hg,_⟩ := hε
  exact ⟨G,hg⟩

end BoltzmannBlowup.Fluid.Thermal
