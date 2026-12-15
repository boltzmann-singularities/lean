module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform integral bounds on characteristics

The Gronwall arguments of §2 (`sec:regular`) are used with pointwise
majorants, including bounds on truncated polynomial weights and on mixed
increments. We take an infimum over admissible constants to avoid
differentiating suprema. The estimate is homogeneous in the data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Regular

/-- Exponential damping gives a contraction factor of one half in a time
integral. This bound also applies when the coefficient vanishes. -/
theorem integral_exp_bound {K D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    {F : ℝ → ℝ} (h : ∀ s ∈ Icc 0 t, |F s| ≤ K * (D * Real.exp (2*K*s))) :
    |∫ s in Icc 0 t, F s| ≤ D / 2 * Real.exp (2*K*t) := by
  let G := fun s => K * (D * Real.exp (2*K*s))
  let H := fun s => D / 2 * Real.exp (2*K*s)
  have hc : Continuous G := by unfold G; fun_prop
  have hd (s : ℝ) : HasDerivAt H (G s) s := by
    convert! (((hasDerivAt_id' s).const_mul (2*K)).exp.const_mul (D / 2)) using 1
    unfold G
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hc.integrableOn_Icc.integrable ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact h s hs
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable ..)]
    exact sub_le_self _ (by unfold H; positivity)

/-- An a priori bound is upgraded to one independent of its initial size.
The parameter indexing the suprema need not carry any structure. -/
theorem absorb_bound {ι : Type*} {A B K S : ℝ} {F : ℝ → ι → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ z, F t z ≤ C)
    (hi : ∀ D : ℝ, 0 ≤ D → (∀ t ∈ Icc 0 S, ∀ z, F t z ≤ D * Real.exp (2*K*t)) →
      ∀ t ∈ Icc 0 S, ∀ z, F t z ≤ A + (D+B) / 2 * Real.exp (2*K*t)) :
    ∀ t ∈ Icc 0 S, ∀ z, F t z ≤ (2*A+B) * Real.exp (2*K*S) := by
  let bounds := {D : ℝ | 0 ≤ D ∧ ∀ t ∈ Icc 0 S, ∀ z, F t z ≤ D * Real.exp (2*K*t)}
  have exp_one (t : ℝ) (ht : t ∈ Icc 0 S) : 1 ≤ Real.exp (2*K*t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht.1)
  have he : bounds.Nonempty := by
    obtain ⟨C,hC,hb'⟩ := hb
    exact ⟨C,hC,fun t ht z => (hb' t ht z).trans (le_mul_of_one_le_right hC (exp_one _ ht))⟩
  have hs : sInf bounds ∈ bounds := by
    refine ⟨le_csInf he (fun _ h => h.1),fun t ht z => ?_⟩
    rw [← div_le_iff₀ (Real.exp_pos _)]
    exact le_csInf he (fun D hD => (div_le_iff₀ (Real.exp_pos _)).mpr (hD.2 t ht z))
  have hs₀ : 0 ≤ sInf bounds := hs.1
  have hi' : A + (sInf bounds+B)/2 ∈ bounds := by
    refine ⟨by positivity,fun t ht z => ?_⟩
    rw [add_mul]
    exact (hi _ hs.1 hs.2 t ht z).trans (add_le_add_left
      (le_mul_of_one_le_right hA (exp_one t ht)) _)
  have hup : sInf bounds ≤ 2*A+B := by
    have h := csInf_le (show BddBelow bounds from ⟨0,fun _ hd => hd.1⟩) hi'
    linarith
  intro t ht z
  exact (hs.2 t ht z).trans (mul_le_mul hup
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (Real.exp_pos _).le (by positivity))

end BoltzmannBlowup.Fluid.Regular
