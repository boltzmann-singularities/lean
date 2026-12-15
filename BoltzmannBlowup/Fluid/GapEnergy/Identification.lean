module

public import BoltzmannBlowup.Fluid.GapEnergy.Evolution
public import BoltzmannBlowup.Fluid.GapEnergy.Mild
public import BoltzmannBlowup.Fluid.GapEnergy.Strong
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Positive

/-!
# The actual mild trajectory and the comparison trajectory in X

In `sec:regular` the smooth solution is the mild solution in X with
the prescribed initial class. Its comparison path is also strongly
continuous in X. The Hilbert energy estimate applies to any mild
solution with that datum on every shorter time interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

/-- The kinetic solution, its expansion, and their difference as
continuous X-valued paths. -/
structure InSpace (ε S c C L : ℝ) (g A : Gas) (u b : ℝ → H2.X) : Prop where
  /-- The exact physical fluctuation solves Duhamel's equation. -/
  mild : H2.equation.Mild ε u (Icc 0 S)
  /-- The comparison path also has strong continuity in X. -/
  continuous : ContinuousOn b (Icc 0 S)
  /-- Every time slice, including both endpoints, represents the true gas. -/
  gas : ∀ t ∈ Icc 0 S, H2.Represents (jet [] g t) (u t).val
  /-- The same representative property for the two-term approximation. -/
  profile : ∀ t ∈ Icc 0 S, H2.Represents (jet [] A t) (b t).val
  /-- The energy inequality on the Hilbert space. -/
  differential : HilbertDifferential ε S c C (u - b)
  /-- Uniform estimate following Grönwall. -/
  error : ∀ t ∈ Icc 0 S, ‖u t - b t‖ ≤ L * ε

/-- The family in (2.1) together with its positive H² mild trajectories,
uniform second-order differential estimate and strong comparison. -/
def MildFamily (ε S c C L : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) (G : ℝ → Gas) : Prop :=
  ∀ a ∈ parameters ε, ∃ (g : Gas) (u b : ℝ → H2.X), Fluctuation ε S g ∧
    (∀ t x v, G a t x v = M v + ε * sqrtM v * g t x v) ∧
    (∀ t ∈ Icc 0 S, H2.Nonnegative ε (u t)) ∧
    InSpace ε S c C L g (Thermal.Profile.approximation ε S U p θ a) u b

variable {ε S T c C L B V : ℝ} {g A : Gas} {u b : ℝ → H2.X}
  {U : Field} {p θ : ℝ → Vel → ℝ} {G : ℝ → Gas}

/-- The pointwise comparison of the gas gives continuous H² realizations
of both the gas and the comparison path, with the same estimate. -/
theorem in_space (hg : Fluctuation ε S g) (hA : Controlled S A B)
    (hd : Differential ε S c C (g - A))
    (hb : ∀ t ∈ Icc 0 S, E (g - A) t ≤ L * ε) :
    ∃ u b, InSpace ε S c C L g A u b := by
  obtain ⟨_,hf⟩ := hg.controlled
  have he := hf.sub hA
  obtain ⟨u,hu,hr⟩ := mild hg
  obtain ⟨v,hv,hw⟩ := hd.trajectory he
  have hsub : u - (u - v) = v := sub_sub_cancel _ _
  refine ⟨u,u - v,hu,hu.continuous.sub hv,fun t ht => (hr t ht).1,?_,?_,?_⟩
  · intro t ht
    have heq : jet [] A t = jet [] g t - jet [] (g - A) t := by
      funext z
      change A t z.1 z.2 = g t z.1 z.2 - (g t z.1 z.2 - A t z.1 z.2)
      exact (sub_sub_cancel _ _).symm
    rw [heq]
    refine (H2.X.rep _).congr ((hr t ht).1.measurable.sub (hw t ht).measurable) ?_
    exact (Lp.coeFn_sub _ _).trans ((hr t ht).1.base_eq.sub (hw t ht).base_eq)
  · rw [hsub]
    exact hd.hilbert he hw
  · intro t ht
    rw [Pi.sub_apply,sub_sub_cancel,(error_norms he ht (hw t ht)).1]
    exact hb t ht

/-- A positive family with the differential estimates from the classical
equation gives the corresponding positive mild H² family. -/
theorem Realized.mild (h : Realized ε S c C L U p θ G) (hG : Thermal.RegularGas ε S G)
    (hb : ThermalBounds S B V U p θ) (hε : ε ∈ Ioc (0:ℝ) 1) :
    MildFamily ε S c C L U p θ G := by
  intro a ha
  obtain ⟨g,hg,he,hd,hl⟩ := h a ha
  have hA := hb.profile ε hε a (Expansion.amplitude_small hε.1 hε.2 ha).1
  obtain ⟨u,b,hu⟩ := in_space hg hA.coeff hd hl
  refine ⟨g,u,b,hg,he,fun t ht => ?_,hu⟩
  refine (H2.nonnegative_iff (hu.gas t ht)).mpr (ae_of_all _ fun z => ?_)
  exact ((hG.positive a ha t ht z.1 z.2).trans_eq (he t z.1 z.2)).le

/-- Uniqueness transfers the comparison to every mild H² solution with
the same initial class on every closed existence subinterval. -/
theorem InSpace.comparison (h : InSpace ε S c C L g A u b) (hT : T ≤ S)
    {v : ℝ → H2.X} (hv : H2.equation.Mild ε v (Icc 0 T)) (hi : v 0 = u 0) :
    HilbertDifferential ε T c C (v - b) ∧ ∀ t ∈ Icc 0 T, ‖v t - b t‖ ≤ L * ε := by
  have hs : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc le_rfl hT
  have hu : H2.equation.Mild ε u (Icc 0 T) :=
    ⟨h.mild.continuous.mono hs,fun _ _ hab ha => h.mild.integral _ _ hab (ha.trans hs)⟩
  have he := H2.uniqueness hv hu hi
  refine ⟨fun t ht => ?_,fun t ht => by rw [he ht]; exact h.error t (hs ht)⟩
  obtain ⟨d,hd,hb⟩ := h.differential t (hs ht)
  refine ⟨d,(hd.mono hs).congr_of_mem (fun s hh => ?_) ht,?_⟩
  · simp only [Pi.sub_apply,he hh]
  · simpa only [Pi.sub_apply,he ht] using hb

end BoltzmannBlowup.Fluid.GapEnergy
