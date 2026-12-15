module

public import BoltzmannBlowup.Fluid.Uniqueness.Transport
public import BoltzmannBlowup.Fluid.Uniqueness.Gronwall
public import BoltzmannBlowup.Fluid.Uniqueness.Trace

/-!
# Uniqueness through the focusing time

Local continuation remark in `sec:conclude`. Theorem `unique` proves
uniqueness up to phase null sets at every time in the broad class of
nonnegative mild solutions with continuous L¹ fluctuation and
L¹-in-time, L∞-in-space density. Theorem `perturbation_unique`
specialises this to the perturbation and its strong trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Moments

namespace BoltzmannBlowup.Fluid.Uniqueness

variable {ε T U B c δ : ℝ} {F G H P : Gas} {a b : ℝ → ℝ} {bounded : Bool}

/-- The Lipschitz coefficient is integrable on the whole interval. -/
theorem integrable_rate (ε : ℝ) (ha : DensityBound U F a) (hb : DensityBound U G b) :
    IntegrableOn (rate ε a b) (Icc 0 U) :=
  (((ha.1.add hb.1).const_mul 2).const_mul ((ε ^ 2)⁻¹))

/-- The order-zero difference obeys the homogeneous Gronwall inequality
with the coefficient of the local continuation remark. -/
theorem distance_estimate (hf : Admissible ε U F) (hg : Admissible ε U G)
    (ha : DensityBound U F a) (hb : DensityBound U G b) (h₀ : Same (F 0) (G 0))
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    distance F G t ≤ ∫ s in Icc 0 t, rate ε a b s * distance F G s :=
  transport_estimate hf hg h₀ ((integrable_rate ε ha hb).mul_continuousOn
    (distance_continuous hf hg) isCompact_Icc) (signed_difference hf hg ha hb) ht

/-- Uniqueness among nonnegative mild solutions in the phase L¹ class,
for every time up to and including the endpoint. -/
theorem unique (hf : Admissible ε U F) (hg : Admissible ε U G)
    (h₀ : Same (F 0) (G 0)) : ∀ t ∈ Icc 0 U, Same (F t) (G t) := by
  intro t ht
  obtain ⟨a,ha⟩ := hf.density
  obtain ⟨b,hb⟩ := hg.density
  have hc := distance_continuous hf hg
  have hi := integrable_rate ε ha hb
  refine (distance_zero hf hg ht).mp (gronwall_zero (ht.1.trans ht.2) hc
    (fun _ _ => distance_nonneg F G _) hi.abs (fun _ => abs_nonneg _) ?_ t ht)
  intro u hu
  have hs := Icc_subset_Icc (le_refl (0 : ℝ)) hu.2
  refine (distance_estimate hf hg ha hb h₀ hu).trans
    (integral_mono ((hi.mul_continuousOn hc isCompact_Icc).mono_set hs)
      ((IntegrableOn.mul_continuousOn hi.abs hc isCompact_Icc).mono_set hs) ?_)
  exact fun s => mul_le_mul_of_nonneg_right (le_abs_self _) (distance_nonneg F G s)

/-- The perturbation with a strong trace agrees at every time, almost
everywhere in phase, with any admissible mild solution from the same datum. -/
theorem perturbation_unique (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U)
    (hU : U ≤ T + 1) (hB : 0 ≤ B)
    (hf : Mild.Perturbation ε T U B c δ bounded G H F) (h : Trace ε U F)
    (hp : Admissible ε U P) (h₀ : Same (P 0) (F 0)) :
    ∀ t ∈ Icc 0 U, Same (P t) (F t) :=
  unique hp (of_perturbation hε hT hTU hU hB hf h) h₀

end BoltzmannBlowup.Fluid.Uniqueness
