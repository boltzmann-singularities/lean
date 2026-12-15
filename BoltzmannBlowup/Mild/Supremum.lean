module

public import BoltzmannBlowup.Conservation.Estimates
public import BoltzmannBlowup.Conservation.Envelope

/-!
# Contraction in the weighted supremum on the half-line

In §2.3 the Lipschitz estimate for `eq:map` (2.5) uses the pointwise
weighted supremum on [0,∞). The predicates `GasBall` and `GasGap` used
in the iteration bound the representatives at every real time.
Theorems `slabExtension_ball` and `mildMap_slabExtension` show that
extending an input from the half-line by zero preserves the bound and leaves the
map unchanged. Thus `mildMap_weightedSup_lipschitz` controls the
difference of the images using only the distance on the half-line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- Extension by zero from the full continuation interval of Theorem 1. -/
def slabExtension (f : Gas) : Gas :=
  fun t x v => if 0 ≤ t then f t x v else 0

/-- A nonnegative Borel input with the stated bound extends to the
pointwise ball used in the iteration of (2.5). -/
theorem slabExtension_ball {f : Gas} {k : Kernel} {R : ℝ} (hR : 0 ≤ R)
    (hf : BorelGas f) (hn : ∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 ≤ f t x v)
    (hb : weightedSup k f ≤ ENNReal.ofReal R) : GasBall k R (slabExtension f) := by
  refine ⟨Measurable.ite (measurableSet_Ici.preimage measurable_fst) hf measurable_const, ?_⟩
  intro t x v
  unfold slabExtension
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    exact ⟨hn t ht x v, (le_abs_self _).trans ((weightedSup_le_iff k f hR).mp hb t ht x v)⟩
  · rw [ite_eq_right ht]
    exact ⟨le_rfl, mul_nonneg hR (envelope_pos _ _ _ _).le⟩

/-- The map reads the input only on [0,∞), both for the attenuation
and for the gain. -/
theorem mildMap_slabExtension (k : Kernel) (d : ℝ) (f : Gas) :
    mildMap k d (slabExtension f) = mildMap k d f := by
  funext t x v
  unfold mildMap
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hExt (s : ℝ) (hs : 0 ≤ s) : slabExtension f s = f s := by
      funext y w
      exact ite_eq_left hs
    have hAtt (u : ℝ) (hu : 0 ≤ u) :
        attenuation k (slabExtension f) u t x v = attenuation k f u t x v := by
      unfold attenuation
      refine congrArg (fun z : ℝ => Real.exp (-z)) ?_
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      simp only [loss, hExt s (hu.trans hs.1)]
    rw [hAtt 0 le_rfl]
    refine congrArg ((attenuation k f 0 t x v * free k d t x v) + ·) ?_
    unfold integratedGain
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    simp only [hAtt s hs.1, gain, hExt s hs.1]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- The Lipschitz estimate of §2.3 in the pointwise weighted supremum
on the half-line. The coefficient is at most 21/64 at the numerical
threshold by `SmallData.iteration_bounds`. -/
theorem mildMap_weightedSup_lipschitz (k : Kernel) {d : ℝ} (hd : 0 < d)
    {f g : Gas} (hf : GasBall k (2 * d) f) (hg : GasBall k (2 * d) g) :
    weightedSup k (mildMap k d f - mildMap k d g) ≤
      ENNReal.ofReal (5 * SmallData.lineConstant * d + 4 * SmallData.lineConstant ^ 2 * d ^ 2) *
      weightedSup k (f - g) := by
  let L := 5 * SmallData.lineConstant * d + 4 * SmallData.lineConstant ^ 2 * d ^ 2
  have hL : 0 ≤ L := by unfold L SmallData.lineConstant; positivity
  let D := (weightedSup k (f - g)).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hgap : GasGap k (2 * d) f g := by
    intro t x v
    rw [abs_le]
    constructor <;> linarith [hf.le t x v, hg.le t x v, hf.nonneg t x v, hg.nonneg t x v]
  have hfin := ((hgap.weightedSup_le (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
  have heq : ENNReal.ofReal D = weightedSup k (f - g) := ENNReal.ofReal_toReal hfin
  have hgap' : GasGap k D (slabExtension f) (slabExtension g) := by
    intro t x v
    unfold slabExtension
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, ite_eq_left ht]
      exact (weightedSup_le_iff k (f - g) hD).mp heq.ge t ht x v
    · rw [ite_eq_right ht, ite_eq_right ht, sub_zero, abs_zero]
      exact mul_nonneg hD (envelope_pos _ _ _ _).le
  have hf' := slabExtension_ball hf.radius_nonneg hf.1 (fun t _ => hf.nonneg t) hf.weightedSup_le
  have hg' := slabExtension_ball hg.radius_nonneg hg.1 (fun t _ => hg.nonneg t) hg.weightedSup_le
  have hr := (mildMap_weighted_lipschitz k hd hf' hg' hD hgap').weightedSup_le (mul_nonneg hL hD)
  rw [mildMap_slabExtension, mildMap_slabExtension, ENNReal.ofReal_mul hL, heq] at hr
  exact hr

end BoltzmannBlowup
