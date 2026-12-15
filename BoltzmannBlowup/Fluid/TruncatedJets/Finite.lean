module

public import BoltzmannBlowup.Fluid.TruncatedJets.Phase

/-!
# Arbitrary phase weights and derivatives of the exact finite cuts

§5.2, `eq:control`. For a fixed truncation the solution itself is smooth through
the focus. The velocity derivatives and spatial derivatives of F−M,
with arbitrary spatial and velocity monomials, remain bounded throughout
the closed time slab. None of these high-weight constants needs to be
uniform when the upper cutoff is removed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)
open BoltzmannBlowup.Fluid.Classical (jet)
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- Full regularity and rapid decay for one fixed cut. -/
structure Bounds (U : ℝ) (F : Gas) : Prop where
  /-- Joint smoothness in time, position and velocity through both endpoints. -/
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 U ×ˢ univ)
  /-- Unrestricted phase smoothness at every time. -/
  phase : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- Joint continuity of every phase derivative, including at the focusing time. -/
  continuous : ∀ m, ContinuousOn (Function.uncurry (jet m F)) (Icc 0 U ×ˢ univ)
  /-- All velocity powers for every derivative of the entire gas. -/
  velocity : ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
    bracket z.2 ^ k * ‖jet m F t z‖ ≤ C
  /-- The fluctuation has additional rapid decay in position. -/
  decay : ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
    (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ m (fun y : Phase => F t y.1 y.2 - M y.2) z‖ ≤ C

variable {ε T U B c δ d a : ℝ} {F H : Gas} {G : ℝ → Gas} {u : Field} {bounded : Bool}

/-- Every finite cut has a rapid slab of all velocity derivatives. -/
theorem Bounds.slab (hf : Bounds U F) : Classical.Slab U F :=
  ⟨hf.phase,hf.velocity,hf.smooth.continuousOn⟩

/-- The mixed-derivative version of the rapid phase estimates. -/
theorem Bounds.mixed (hf : Bounds U F) (l : List Phase) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      bracket x ^ j * bracket v ^ k *
        |InitialChain.mixed (fun y : Phase => F t y.1 y.2 - M y.2) l (x,v)| ≤ C := by
  have h : RapidPhase U (fun t x v => F t x v - M v) := hf.decay
  exact h.mixed (fun t ht => (hf.phase t ht).sub (contDiff_M.comp contDiff_snd)) l j k

private theorem monomial_le (α : Fin 3 → ℕ) (x : Vel) :
    |∏ i, x i ^ α i| ≤ bracket x ^ ∑ i, α i := by
  rw [Finset.abs_prod,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le x i).trans (norm_le_bracket x)) _

/-- Multiplication by arbitrary position and velocity monomials as in the
differentiation argument of §5.2. The list may consist of any coordinate directions. -/
theorem Bounds.monomial (hf : Bounds U F) (l : List Phase) (α β : Fin 3 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      |(∏ i, x i ^ α i) * (∏ i, v i ^ β i) *
        InitialChain.mixed (fun y : Phase => F t y.1 y.2 - M y.2) l (x,v)| ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.mixed l (∑ i, α i) (∑ i, β i)
  refine ⟨C,hC,fun t ht x v => le_trans ?_ (h t ht x v)⟩
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (monomial_le α x) (monomial_le β v) (abs_nonneg _)
      (pow_nonneg (bracket_pos _).le _)) (abs_nonneg _)

/-- The velocity bound of order six permits differentiation along the flow
also at the original reference time. -/
theorem characteristic_of_power (hε : 0 < ε) (hu : 0 ≤ U)
    (hf : Mild.Solution ε T U B F) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * bracket v ^ (-(↑(6:ℕ) : ℝ))) :
    Regular.Characteristic ε U (fun t => Function.uncurry (F t)) := by
  have h := change_reference hε hu (lt_add_one U) hf hD hd
  intro t ht y v
  rw [Regular.signed_eq]
  exact h.flow t ht (ht.2.trans_lt (lt_add_one U)).ne y v

/-- The exact characteristic derivative of a finite truncation is valid at the
focusing time as well. -/
theorem finite_characteristic (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε) (hB : 0 < B)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Mild.Perturbation ε T U B c δ bounded (G a) H F) :
    Regular.Characteristic ε U (fun t => Function.uncurry (F t)) := by
  obtain ⟨D,hD,hd⟩ := Mild.finite_power hε hT hTU hU hg ha hB hh hc hf 6
  exact characteristic_of_power hε (hT.le.trans hTU) hf.toSolution hD.le hd

/-- Uniform phase regularity of the regular gas, for use with the exact difference. -/
theorem regular_slab (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε) :
    Classical.Slab U (G a) := by
  refine ⟨hg.phase a ha,fun m k => ?_,(hg.smooth a ha).continuousOn⟩
  obtain ⟨C,hC,h⟩ := hg.velocity m k
  exact ⟨C,hC,h a ha⟩

/-- Every phase derivative of the perturbation of the regular gas has rapid phase decay. -/
theorem finite_difference (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.Background ε T U d u G) (ha : a ∈ Regular.parameters ε) (hB : 0 < B)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Mild.Perturbation ε T U B c δ bounded (G a) H F) : RapidPhase U (F-G a) :=
  (finite_growth hε hT hTU hU hg ha hB hh hc hf).sub_decay
    (regular_slab hg.toRegularFamily ha) (finite_value hε hT hTU hU hg.toRegularFamily ha
      hB hh hc hf)

/-- Upgrade phase growth and rapid decay of the perturbation to full
weighted regularity of the solution on the closed slab. -/
theorem bounds_of_growth (hu : 0 < U) (hg : Regular.Background ε T U d u G)
    (ha : a ∈ Regular.parameters ε) (hf : Mild.Joint (Icc 0 U) F) (h : Growth U F)
    (hv : RapidPhase U (F-G a))
    (hch : Regular.Characteristic ε U (fun t => Function.uncurry (F t))) :
    Bounds U F := by
  have hs := regular_slab hg.toRegularFamily ha
  have hsub := hv.slab (fun t ht => (h.phase t ht).sub (hs.smooth t ht))
    (hf.sub hs.continuous)
  have hsl : Classical.Slab U F := by simpa only [sub_add_cancel] using hsub.add hs
  refine ⟨hch.smooth (physical_jets hsl h.continuous) hu,h.phase,
    h.continuous,hsl.bound,?_⟩
  let E : Gas := fun _ _ v => M v
  have he : RapidPhase U (G a-E) := by
    intro m k
    obtain ⟨C,hC,hb⟩ := hg.decay m k
    exact ⟨C,hC,hb a ha⟩
  have hx := hv.add he hsub.smooth
    (fun t ht => (hs.smooth t ht).sub (contDiff_M.comp contDiff_snd))
  rw [sub_add_sub_cancel] at hx
  exact hx

/-- Propagation of all phase weights and all ordinary derivatives for the exact
finite truncations in §5.2, without imposing any higher regularity on the solution. -/
theorem finite (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.Background ε T U d u G) (ha : a ∈ Regular.parameters ε) (hB : 0 < B)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Mild.Perturbation ε T U B c δ bounded (G a) H F) : Bounds U F :=
  bounds_of_growth (hT.trans_le hTU) hg ha hf.continuous
    (finite_growth hε hT hTU hU hg ha hB hh hc hf)
    (finite_difference hε hT hTU hU hg ha hB hh hc hf)
    (finite_characteristic hε hT hTU hU hg.toRegularFamily ha hB hh hc hf)

end BoltzmannBlowup.Fluid.TruncatedJets
