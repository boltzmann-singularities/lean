module

public import BoltzmannBlowup.Fluid.Mild.Short

/-!
# Compact pre-focusing estimates

Section 5, `eq:control` and the moment estimates following it.
Theorem `perturb_short` gives the pre-focusing estimates for every
solution in the perturbation family, with constants allowed to depend
on the distance from the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Uniform control on a closed pre-focusing time interval. -/
structure ShortControl (ε T S D δ : ℝ) (G H F : Gas) : Prop where
  /-- Bound for the solution in W∗. -/
  bound : Control S (shortEnvelope ε T) F D
  /-- Bound for the deviation from the background. -/
  difference : Control S (shortEnvelope ε T) (F - G) (D * δ)
  /-- Faster velocity decay of the remainder. -/
  remainder_bound : ∀ t ∈ Icc 0 S, ∀ x v,
    |remainder ε T G H F t x v| ≤ D * δ * bracket v ^ (-(11 : ℝ) / 2)
  /-- Two velocity moments for the solution, uniformly in time and position. -/
  moment : ∀ t ∈ Icc 0 S, ∀ x,
    IntegralBound volume (fun v => bracket v ^ 2 * F t x v) D
  /-- Smallness of the second absolute moment of the difference. -/
  difference_moment : ∀ t ∈ Icc 0 S, ∀ x,
    IntegralBound volume (fun v => bracket v ^ 2 * (F t x v - G t x v)) (D * δ)

variable {ε T U S A B C D δ : ℝ} {F G H : Gas}

/-- Consolidate constants in the velocity and moment bounds. -/
theorem short_control (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : A ≤ D) (h₂ : B ≤ D) (h₃ : A * C ≤ D) (h₄ : B * C ≤ D)
    (hm : ∀ t ∈ Icc 0 S, ∀ x, IntegralBound volume
      (fun v => bracket v ^ 2 * shortEnvelope ε T t x v) C)
    (hf : Control S (shortEnvelope ε T) F A)
    (hl : Control S (shortEnvelope ε T) (F - G) (B * δ))
    (hr : Control S (fun _ _ v => bracket v ^ (-(11 : ℝ) / 2)) (remainder ε T G H F) (B * δ)) :
    ShortControl ε T S D δ G H F := by
  have hw := (flight_short ε T S).nonneg
  have hb := mul_le_mul_of_nonneg_right h₂ hδ
  refine ⟨hf.enlarge hw h₁,hl.enlarge hw hb,
    hr.enlarge (fun _ _ _ _ => Real.rpow_nonneg (bracket_pos _).le _) hb,
    fun t ht x => (short_moment_control hA hf hm t ht x).enlarge h₃,?_⟩
  intro t ht x
  refine (short_moment_control (mul_nonneg hB hδ) hl hm t ht x).enlarge ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h₄ hδ

/-- The short-time estimates for a positive solution and its given regular background. -/
theorem positive_short (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ c : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ {bounded : Bool} {G H F : Gas},
      Pulse.Bounds ε T δ bounded H → Solution ε T S B G → Control S rapid G B →
      Positive ε T S B c G H F → ShortControl ε T S D δ G H F := by
  have hT := hS.trans hST.le
  obtain ⟨C,k⟩ := kernel_bounds hε hT (hST.le.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨K,hk⟩ := short_pair hε hS hST k
  obtain ⟨A,hA,ha⟩ := short_propagation hε hS hST hB
  have hW := flight_short ε T S
  have hR := flight_velocity ε S (fun v => bracket v ^ (-(11 : ℝ) / 2))
    (fun _ => Real.rpow_nonneg (bracket_pos _).le _)
  have hP (t x v) : |shortEnvelope ε T t x v| ≤ envelope ε T t x v :=
    (abs_of_pos (short_pos _ _ _ _ _)).le.trans (short_le_envelope _ _ _ _ _)
  obtain ⟨D,hD,hd⟩ := hk.estimates k hε hT (add_nonneg hB hA.le) le_rfl hW hR hP
    (fun _ _ => le_add_of_nonneg_right (Real.rpow_nonneg (bracket_pos _).le _))
  obtain ⟨M,hM,hm⟩ := short_moment hε hS hST
  let L := max (max A D) (max (A * M) (D * M))
  have h₁ : A ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : D ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : A * M ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : D * M ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hA.trans_le h₁,?_⟩
  intro δ c hδ hδ1 bounded G H F hh hg hg8 hf
  have hb := ha hδ hδ1 hh hg8 hf.toSolution hf.initial
  have hAB : B ≤ B + A := le_add_of_nonneg_right hA.le
  have hgb : Control S (shortEnvelope ε T) G B := fun t ht x v =>
    (hg8 t ht x v).trans (mul_le_mul_of_nonneg_left (rapid_le_short _ _ _ _ _) hB)
  obtain ⟨hl,hr⟩ := hd hδ (hf.enlarge hAB) (hg.enlarge hAB) hh
    (hb.enlarge hW.nonneg (le_add_of_nonneg_left hB)) (hgb.enlarge hW.nonneg hAB)
    (hg8.enlarge (fun _ _ _ _ => Real.rpow_nonneg (bracket_pos _).le _) hAB)
  exact short_control hδ hA.le hD.le h₁ h₂ h₃ h₄ hm hb hl hr

/-- Short-time bounds for the entire perturbation family. -/
theorem perturb_short {G : ℝ → Gas} (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U)
    (hU : U ≤ T + 1) (hG : Regular.RegularFamily ε U G) (hB : 0 < B)
    (hS : 0 ≤ S) (hST : S < T) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ c : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ {bounded : Bool} {H : Gas},
      Pulse.Bounds ε T δ bounded H → ∀ a ∈ Regular.parameters ε, ∀ {F : Gas},
      Perturbation ε T U B c δ bounded (G a) H F → ShortControl ε T S D δ (G a) H F := by
  obtain ⟨A,hA,ha⟩ := background_solutions hε hT.le hU hG
  obtain ⟨D,hD,hd⟩ := positive_short hε hS hST (add_nonneg hA.le hB.le)
  have hu := hST.le.trans hTU
  refine ⟨D,hD,?_⟩
  intro δ c hδ hδ1 bounded H hh a h F hf
  obtain ⟨hg,hg8⟩ := ha a h
  have hr : Control S rapid (G a) A :=
    fun t ht => hg8 t (Icc_subset_Icc le_rfl hu ht)
  have hAB := le_add_of_nonneg_right (a := A) hB.le
  exact hd hδ hδ1 hh ((hg.restrict hu).enlarge hAB)
    (hr.enlarge (fun _ _ _ _ => Real.rpow_nonneg (bracket_pos _).le _) hAB)
    ((hf.toPositive.restrict hu).enlarge (le_add_of_nonneg_left hA.le))

end BoltzmannBlowup.Fluid.Mild
