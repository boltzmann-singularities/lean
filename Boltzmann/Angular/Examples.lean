module

public import Boltzmann.Angular.Law
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Angular laws in both regimes

For §1 (`eq:boltz` (1.1)), `AngularLaw.folded` recovers a folded cross section b
from β. `AngularLaw.unitCutoff` and `AngularLaw.power` give laws in (C)
and in (N), including the logarithmic law of order zero.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.AngularLaw
open Set MeasureTheory
open scoped Real ENNReal
variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- Recover a folded cross section from a law on angles. The argument of
this function is the cosine of the scattering angle. -/
def folded (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u < 1 then L.β (Real.arccos u) / (2 * π * Real.sin (Real.arccos u)) else 0

/-- The folded cross section is measurable. -/
theorem measurable_folded : Measurable L.folded := by
  unfold folded
  exact Measurable.ite (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
    ((L.measurable.comp Real.continuous_arccos.measurable).div (by fun_prop)) measurable_const

/-- Exact recovery of the angular density used in the hypotheses. -/
theorem folded_eq {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) :
    2 * π * L.folded (Real.cos θ) * Real.sin θ = L.β θ := by
  have hπ := Real.pi_pos
  have hlt : θ < π := by linarith [hθ.2]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hlt
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [hθ.1], hθ.2⟩)
  have hc' : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [folded, ite_eq_left ⟨hc, hc'⟩, Real.arccos_cos hθ.1.le hlt.le]
  field_simp

/-- A positive finite angular law with constant density with respect to dθ. -/
def unitCutoff : AngularLaw 0 false where
  β _ := 1
  measurable := measurable_const
  nonneg _ _ := zero_le_one
  s_nonneg := le_rfl
  s_lt := zero_lt_one
  noncutoff h := by contradiction
  cutoff _ := by
    refine ⟨rfl, ?_⟩
    unfold AngularCutoff
    simp only [ENNReal.ofReal_one, setLIntegral_one, Real.volume_Ioc, sub_zero]
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩

/-- The power model of (N) for any angular order, including s = 0. -/
def power (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) : AngularLaw s true where
  β θ := θ ^ (-1 - 2 * s)
  measurable := by fun_prop
  nonneg _ h := Real.rpow_nonneg h.1.le _
  s_nonneg := hs
  s_lt := hs'
  noncutoff _ := by
    refine ⟨1, ⟨zero_lt_one, by simpa using (Real.sin_le (show 0 ≤ π / 2 by positivity))⟩, 1, 1, zero_lt_one, zero_lt_one,
      ?_, ?_⟩
    · exact Filter.Eventually.of_forall (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact Real.rpow_le_one_of_one_le_of_nonpos hθ.1 (by linarith)
  cutoff h := by contradiction

/-- Existence of an actual law for every admissible parameter tuple. -/
theorem nonempty {p γ : ℝ} (hp : Parameters p γ s N) : Nonempty (AngularLaw s N) := by
  cases N with
  | false =>
    have hs := hp.cutoff rfl
    subst s
    exact ⟨unitCutoff⟩
  | true => exact ⟨power s hp.s_nonneg hp.s_lt⟩

end Boltzmann.AngularLaw
