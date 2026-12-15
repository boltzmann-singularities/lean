module

public import BoltzmannBlowup.Fluid.Mild.Spatial

/-!
# Mild perturbation theorem

Section 5, `eq:datum` through `eq:remainder`. Given the smooth family from
Section 2, the constants for the small pulse, positive solution and
decomposition are uniform in its parameter. The pointwise solution and
characteristic equation extend to any closed slab available for G up to
one unit beyond the focusing time.
The main declarations are `Positive.perturbation` and `perturb`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U S A B C c δ : ℝ} {G H F : Gas} {bounded : Bool}

/-- Enlargement of the upper bound keeps all the positivity information. -/
theorem Positive.enlarge (hf : Positive ε T U A c G H F) (hab : A ≤ B) :
    Positive ε T U B c G H F :=
  ⟨hf.toSolution.enlarge hab,hf.initial,hf.lower,hf.positive,hf.retained⟩

/-- Restriction to any shorter closed time slab. -/
theorem Positive.restrict (hf : Positive ε T U B c G H F) (h : S ≤ U) :
    Positive ε T S B c G H F := by
  have hs : Icc (0 : ℝ) S ⊆ Icc 0 U := Icc_subset_Icc le_rfl h
  exact ⟨hf.toSolution.restrict h,hf.initial,fun t ht => hf.lower t (hs ht),
    fun t ht => hf.positive t (hs ht),fun t ht => hf.retained t (hs ht)⟩

/-- A fully estimated perturbation is in particular a positive solution. -/
theorem Perturbation.toPositive (hf : Perturbation ε T U B c δ bounded G H F) :
    Positive ε T U B c G H F :=
  ⟨hf.toSolution,hf.initial,hf.lower,hf.positive,hf.retained⟩

/-- Comparison of the stronger spatial difference weight with the basic one. -/
theorem mixed_le_envelope (ε T t : ℝ) (x v : Vel) :
    mixed ε T decayP (9 / 2) transportB t x v ≤ envelope ε T t x v := by
  refine add_le_add_right ?_ _
  simpa only [neg_div] using broad_le transportB_pos.le (9 / 2) x v

/-- Assemble the estimates of (5.3) and the integral and derivative
forms of (5.4) with one common upper bound. -/
theorem Positive.perturbation (hf : Positive ε T U B c G H F)
    (k : KernelBounds ε T U C) (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (he : Real.exp (T / ε ^ 2) ≤ B) (hδ : 0 ≤ δ) (hg : Solution ε T U B G)
    (hh : Pulse.Bounds ε T δ bounded H)
    (hl : Control U (mixed ε T decayP (9 / 2) transportB) (F - G) (B * δ))
    (hr : Control U (fun _ => broad (9 / 2) transportB) (remainder ε T G H F) (B * δ)) :
    Perturbation ε T U B c δ bounded G H F := by
  have hd := k.remainder_damped hε hB hf.toSolution hg hh
  have hw := hf.toSolution.weighted
  have hp (j : ℝ) : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ narrow ε T j t x v :=
    fun _ _ _ _ => (narrow_pos _ _ _ _ _ _).le
  have he' := mul_le_mul_of_nonneg_right he hδ
  exact ⟨hf.toSolution,hf.initial,hf.lower,hf.positive,
    fun t ht x v => (hl t ht x v).trans
      (mul_le_mul_of_nonneg_left (mixed_le_envelope _ _ _ _ _) (mul_nonneg hB hδ)),
    hf.retained,(hf.pulse_bound hh).enlarge (hp _) he',
    fun hb => (hf.improved hh hb).enlarge (hp _) he',hr,k.pulse_joint hε hB hw hh,
    hd.source_integrable k hε hB hw,hd.mild k hε hT hB hw hf.initial.zero,
    fun t ht hn => hd.flow t ⟨ht,hn⟩⟩

/-- Existence, positivity, the perturbation estimate, and the pointwise
remainder equation. All constants can be chosen before the free pulse
and the preparation parameter are chosen. -/
theorem perturb {G : ℝ → Gas} (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U)
    (hU : U ≤ T + 1) (hG : Regular.RegularFamily ε U G) :
    ∃ B c δ₀ : ℝ, 0 < B ∧ 0 < c ∧ 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
      ∀ {bounded : Bool} {H : Gas}, Pulse.Bounds ε T δ bounded H →
      ∀ a ∈ Regular.parameters ε, ∃ F : Gas,
        Perturbation ε T U B c δ bounded (G a) H F := by
  have hu := hT.le.trans hTU
  obtain ⟨A,hA,ha⟩ := background_solutions hε hT.le hU hG
  obtain ⟨C,k⟩ := kernel_bounds hε hT.le hU
  obtain ⟨c,_,hc,_,hlo⟩ := hG.gaussian
  obtain ⟨D,_,hd⟩ := spatial_estimates hε hT.le hu hU (by positivity : 0 ≤ A + 1)
  let B := max (A + 1) (max D (Real.exp (T / ε ^ 2)))
  have hAB : A + 1 ≤ B := le_max_left _ _
  have hDB : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have heB : Real.exp (T / ε ^ 2) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB := (Real.exp_pos _).trans_le heB
  refine ⟨B,survival ε T U (A + 1) C c,(amplification ε T U (A + 1) C)⁻¹,
    hB,survival_pos hc _ _ _ _ _,inv_pos.mpr (amplification_pos _ _ _ _ _),?_⟩
  intro δ hδ hs bounded H hh a h
  obtain ⟨hg,hg8⟩ := ha a h
  obtain ⟨F,hf,_⟩ := k.solve hε hT.le hu hA.le hg (hG.positive a h) hc
    (fun x v => (hlo a h 0 ⟨le_rfl,hu⟩ x v).1) hδ hs hh
  have h₁ := le_add_of_nonneg_right (a := A) zero_le_one
  have hg' := hg.enlarge h₁
  have hr : Control U rapid (G a) (A + 1) :=
    Control.enlarge (show Control U rapid (G a) A from hg8)
      (fun _ _ _ _ => Real.rpow_nonneg (bracket_pos _).le _) h₁
  obtain ⟨hl,hR⟩ := hd hδ hf hg' hh hr
  have hδ' := mul_le_mul_of_nonneg_right hDB hδ
  exact ⟨F,(hf.enlarge hAB).perturbation k hε hT.le hB.le heB hδ (hg'.enlarge hAB) hh
    (hl.enlarge (fun _ _ _ _ => add_nonneg (narrow_pos _ _ _ _ _ _).le
      (broad_pos _ _ _ _).le) hδ')
    (hR.enlarge (fun _ _ _ _ => (broad_pos _ _ _ _).le) hδ')⟩

end BoltzmannBlowup.Fluid.Mild
