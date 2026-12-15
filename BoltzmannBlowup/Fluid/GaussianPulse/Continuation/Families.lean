module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Result

/-!
# Simultaneous selection with the exact Gaussian data

For Theorem 1 (`th:main`), `Selection.families` chooses all three
families once. The witnesses in `SelectedDatum` record the initial
Maxwellian and the unmodified pulse (3.4) in `eq:datum` (5.1).
The projection `Selection.conclusion` uses the common preparation
estimates without passing to a subsequence.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Parabolic Pulse
open BoltzmannBlowup.Fluid.Regular

/-- The choices in (5.1) for the specified gas, including all upper
truncations of the same pulse. -/
structure SelectedDatum (ε T : ℝ) (u : Field) (ψ : Vel → ℝ) (P : Packets)
    (n : ℕ) (R : ℝ → Gas) (b : Bool) (F : Gas) (a δ : ℝ) (N : ℕ) : Prop where
  /-- Admissible thermal amplitude. -/
  parameter : a ∈ parameters ε
  /-- Pulse tolerance in the diagonal construction. -/
  tolerance : δ ∈ Ioo (0:ℝ) (accuracy n)
  /-- The starting indices tend to infinity. -/
  cutoff : n ≤ N
  /-- The comparison holds on the prescribed shorter slab. -/
  small : Small ε (S T n) (R a) F
  /-- Concentrating solutions use the unshifted background. -/
  zero : b = false → a = 0
  /-- Bounds on the full series for the selected branch. -/
  series_data : PhasePulse.Data ε T δ (1/512) b (series ε T P (exponent b) N)
  /-- The same bounds hold for every finite upper cutoff. -/
  segment_data : ∀ J, PhasePulse.Data ε T δ (1/512) b (segment ε T P (exponent b) N J)
  /-- These gases are the limits of the nonlinear truncations of §5.2. -/
  truncations : UpperCuts ε T (U T n) P b N (R a) F
  /-- Equality of the actual initial slice at every point of phase space. -/
  initial : ∀ x v, F 0 x v = Thermal.initial ε (rescaled u n 0) ψ a x v +
    Real.exp (T / ε ^ 2) * series ε T P (exponent b) N 0 x v

/-- The thermal seed and packet sequence are common to both alternatives.
The smooth comparison is the zero-amplitude member of the very same
regular family at each scale. -/
structure ChosenFamilies (e : ℕ → ℝ) (T : ℝ) (u w : Field) (ψ : Vel → ℝ)
    (P : Packets) (R : ℕ → ℝ → Gas) (F : Bool → ℕ → Gas) : Prop where
  /-- Common initial temperature. -/
  seed : Thermal.Seed ψ
  /-- Approximation of the prescribed profile on all scales. -/
  tracks : Tracks T w P
  /-- Subpower growth of all packet constants. -/
  slow : Slow P
  /-- Thermal preparation, the background and the regular alternative. -/
  scale : ∀ n, AtScale (e n) T u w ψ P n (R n)
  /-- Every selected singular solution has the required behaviour. -/
  realized : ∀ b n,
    Realization (e n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b (F b n)
  /-- The parameters refer to these particular gases. -/
  datum : ∀ b n, ∃ a δ N, SelectedDatum (e n) T u ψ P n (R n) b (F b n) a δ N

variable {e : ℕ → ℝ} {T : ℝ} {u w : Field} {ψ : Vel → ℝ} {P : Packets}
    {R : ℕ → ℝ → Gas} {F : Bool → ℕ → Gas}

/-- Choose the solutions with the specified thermal seed and packets. -/
theorem ChosenFamilies.of_scales (hψ : Thermal.Seed ψ) (hS : Slow P) (hP : Tracks T w P)
    (h : ∀ n, ∃ B, AtScale (e n) T u w ψ P n B) :
    ∃ R F, ChosenFamilies e T u w ψ P R F := by
  choose R hR using h
  have hc (b : Bool) (n : ℕ) : ∃ f,
      Realization (e n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b f ∧
      ∃ a δ N, SelectedDatum (e n) T u ψ P n (R n) b f a δ N := by
    obtain ⟨f,hf,a,ha,δ,hδ,N,hN,h₁,h₂,h₃,h₄,ht,hi⟩ := (hR n).singular b
    exact ⟨f,hf,a,δ,N,ha,hδ,hN,h₁,h₂,h₃,h₄,ht,hi⟩
  choose F hf hd using hc
  exact ⟨R,F,hψ,hP,hS,hR,hf,hd⟩

/-- Choose the solutions while retaining all their data witnesses. -/
theorem Selection.families (hs : Selection e T u w) :
    ∃ ψ P R F, ChosenFamilies e T u w ψ P R F := by
  obtain ⟨ψ,hψ,P,hP,hS,h⟩ := hs.construction
  exact ⟨ψ,P,ChosenFamilies.of_scales hψ hS hP h⟩

/-- The regular initial slice uses exactly the seed of the pulse family. -/
theorem ChosenFamilies.background_initial (h : ChosenFamilies e T u w ψ P R F)
    (n : ℕ) (a : ℝ) (ha : a ∈ parameters (e n)) :
    R n a 0 = Thermal.initial (e n) (rescaled u n 0) ψ a := by
  obtain ⟨θ,_,hθ,_,_,_,_,hp⟩ := (h.scale n).preparation
  rw [hp.initial_eq a ha,hθ]

/-- Theorem 1 for the specified families, given their preparation limits. -/
theorem ChosenFamilies.conclusion (h : ChosenFamilies e T u w ψ P R F)
    (hs : Selection e T u w) (hf : ∀ b, PreparedFamily e T u (F b))
    (hr : PreparedFamily e T u (fun n => R n 0)) : FluidConclusion T u w := by
  refine ⟨e,hs.positive,hs.decreasing,hs.limit,fun b => ?_,fun n => R n 0,hr,
    fun n => (h.scale n).regular.2⟩
  exact ⟨F b,hf b,fun n => ⟨(h.realized b n).matching,(h.realized b n).continued,
    (h.realized b n).behaviour⟩⟩

/-- The Gaussian construction gives all the conclusions of Theorem 1 for
independent fluid and singular profiles. -/
theorem Selection.conclusion (hs : Selection e T u w) (hT : 0 < T) (hu : NS T u) :
    FluidConclusion T u w := by
  obtain ⟨ψ,P,R,F,h⟩ := hs.families
  exact h.conclusion hs
    (fun b => Fluid.prepared hT hu hs.limit (fun n => (h.realized b n).toReady))
    (Fluid.prepared hT hu hs.limit (fun n => (h.scale n).regular.1))

end BoltzmannBlowup.Fluid.GaussianPulse
