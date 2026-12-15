module

public import BoltzmannBlowup.Fluid.Global.Cost
public import BoltzmannBlowup.Fluid.CappedEntropy.Rate
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A one-sided estimate for the logarithm of a trajectory

For Remark 4 (`sec:conclude`) the loss in the capped version of
`eq:BE` has a favourable sign in the difference of logarithms. The
comparison argument only needs a derivative estimate at times when
that difference is nonnegative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

/-- A scalar function initially nonpositive is bounded by the accumulated
cost if its derivative is at most that cost whenever it is nonnegative. -/
theorem barrier {U : ℝ} {u d c : ℝ → ℝ} (hu : u 0 ≤ 0)
    (hd : ∀ t ∈ Icc 0 U, HasDerivWithinAt u (d t) (Icc 0 U) t)
    (hc : ContinuousOn c (Icc 0 U)) (hn : ∀ t ∈ Icc 0 U, 0 ≤ c t)
    (hb : ∀ t ∈ Icc 0 U, 0 ≤ u t → d t ≤ c t) {t : ℝ} (ht : t ∈ Icc 0 U) :
    u t ≤ ∫ s in Icc 0 U, c s := by
  let B := fun r => ∫ s in Icc 0 r, c s
  have hi : IntegrableOn c (Icc 0 U) := hc.integrableOn_Icc
  have hB (r : ℝ) (hr : r ∈ Icc 0 U) :
      HasDerivWithinAt B (c r) (Icc 0 U) r :=
    Mild.primitive_deriv (T := U+1) (by rwa [Capped.regular]) hi (by rwa [Capped.regular])
  have hn' (r : ℝ) (hr : r ∈ Icc 0 U) : 0 ≤ B r := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => hn _ (Icc_subset_Icc_right hr.2 hs))
  have hr (r : ℝ) (hr : r ∈ Ico 0 U) : Icc 0 U ∈ 𝓝[≥] r :=
    mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1)
  have hh (η : ℝ) (hη : 0 < η) : u t - η * t ≤ B t := by
    let g := fun r => u r - η * r
    have hg (r : ℝ) (hr : r ∈ Icc 0 U) :
        HasDerivWithinAt g (d r - η * 1) (Icc 0 U) r :=
      (hd r hr).sub (((hasDerivAt_id' r).const_mul η).hasDerivWithinAt)
    have h₀ : g 0 ≤ B 0 := by
      simp only [g,mul_zero,sub_zero]
      exact hu.trans (hn' 0 ⟨le_rfl,ht.1.trans ht.2⟩)
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := g) (B := B)
      (fun r h => (hg r h).continuousWithinAt)
      (fun r h => (hg r (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (hr r h)) h₀
      (fun r h => (hB r h).continuousWithinAt)
      (fun r h => (hB r (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (hr r h)) ?_ ht
    intro r h he
    have h' := Ico_subset_Icc_self h
    have hg₀ := (hn' r h').trans_eq he.symm
    have hu₀ := hg₀.trans (sub_le_self _ (mul_nonneg hη.le h.1))
    exact (sub_lt_self _ (mul_pos hη one_pos)).trans_le (hb r h' hu₀)
  have htend : Tendsto (fun η : ℝ => u t - η * t) (𝓝[>] 0) (𝓝 (u t)) := by
    simpa only [id_eq,zero_mul,sub_zero] using (tendsto_const_nhds (x := u t)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const t)
  refine (le_of_tendsto htend (eventually_mem_nhdsWithin.mono hh)).trans ?_
  exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Icc).mono hn)
    (Eventually.of_forall fun _ hs => Icc_subset_Icc_right ht.2 hs)

/-- The right hand side of the equation for the logarithm of one plus
a nonnegative density, before division by ε². -/
def value (A B u : ℝ) := (A - B * u) / (1+u)

/-- With the gain and collision frequency fixed, the logarithmic
derivative is nonincreasing in the density. -/
theorem value_mono {A B u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hu : v ≤ u) : value A B u ≤ value A B v := by
  have hu' := hv.trans hu
  rw [value,value,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu hA,mul_le_mul_of_nonneg_left hu hB]

/-- One-sided logarithmic stability under changes in both coefficients. -/
theorem value_le {A B u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hu : v ≤ u) (C D : ℝ) :
    value A B u - value C D v ≤ |A-C| + |B-D| := by
  refine (sub_le_sub (value_mono hA hB hv hu) (le_refl (value C D v))).trans ?_
  rw [value,value,← sub_div,div_le_iff₀ (by positivity)]
  linarith only [le_abs_self (A-C),abs_nonneg (B-D),
    mul_le_mul_of_nonneg_right (neg_le_abs (B-D)) hv,mul_nonneg (abs_nonneg (A-C)) hv]

end LogLimit
end BoltzmannBlowup.Fluid.Global
