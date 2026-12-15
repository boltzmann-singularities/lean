module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveRate

/-!
# Physical nonnegativity of H² solutions

For §2 (`sec:regular`, `eq:approx`), `preserves_nonnegativity` gives
nonnegativity of the physical density for every continuous mild solution
whose initial physical density is nonnegative almost everywhere. With the
canonical spatial representative `X.trace`, `nonnegative_slices` gives the
conclusion at every position and almost every velocity, for every time.
The argument uses a negative-part estimate, independent of any extra
smoothness of the solution or initial data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

open BoltzmannBlowup.Fluid.H2.Positive

/-- Physical nonnegativity as a condition on an H² equivalence class. -/
def Nonnegative (ε : ℝ) (u : X) : Prop :=
  ∀ᵐ z ∂phaseVolume, 0 ≤ M z.2 + ε * sqrtM z.2 * X.eval u z

variable {ε a b : ℝ} {u : ℝ → X}

/-- The physical sign condition is independent of the choice of representative. -/
theorem nonnegative_iff {y : X} {f : Phase → ℝ} (hf : Represents f y.val) :
    Nonnegative ε y ↔ ∀ᵐ z ∂phaseVolume, 0 ≤ M z.2 + ε * sqrtM z.2 * f z := by
  have he : X.eval y =ᵐ[phaseVolume] f := hf.base_eq
  exact eventually_congr (he.mono fun z hz => by rw [hz])

/-- Physical nonnegativity holds at every spatial point for the canonical
representative, with the expected almost-everywhere interpretation in velocity. -/
theorem Nonnegative.trace {y : X} (hy : Nonnegative ε y) (x : Vel) :
    ∀ᵐ v, 0 ≤ M v + ε * sqrtM v * X.trace y x v := by
  have hs : ∀ᵐ z, ∀ᵐ v, 0 ≤ M v + ε * sqrtM v * X.trace y z v := by
    filter_upwards [X.trace_ae (X.rep y),Measure.ae_ae_of_ae_prod hy] with z hz hp
    filter_upwards [hz,hp] with v hv h
    rw [hv]
    exact h
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp ((Measure.dense_of_ae hs) x)
  have hL := ((X.trace_spatial y).tendsto x).comp ht
  obtain ⟨σ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hh : ∀ᵐ v, ∀ n : ℕ, 0 ≤ M v + ε * sqrtM v * X.trace y (w (σ n)) v :=
    ae_all_iff.mpr fun n => hw (σ n)
  filter_upwards [he,hh] with v hv hn
  exact ge_of_tendsto' ((hv.const_mul _).const_add _) hn

/-- Every H² mild solution with initially nonnegative physical density
retains this property on its entire interval of existence. -/
theorem preserves_nonnegativity (hε : 0 < ε) {I : Set ℝ}
    (h : equation.Mild ε u I) (hs : Icc a b ⊆ I) (hab : a ≤ b)
    (ha : Nonnegative ε (u a)) : Nonnegative ε (u b) := by
  have hu : equation.Mild ε u (Icc a b) :=
    ⟨h.continuous.mono hs,fun _ _ ht hI => h.integral _ _ ht (hI.trans hs)⟩
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuous
  have hb (s : ℝ) (ht : s ∈ Icc a b) : pointConstant * ‖u s‖^2 ≤ pointConstant * A^2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hA s ht) 2) pointConstant_nonneg
  have hi : defect hε (state (u a)) = 0 := (defect_zero hε _).mpr ha
  have he := defect_estimate hε hu hb b ⟨hab,le_rfl⟩
  rw [hi,zero_mul] at he
  exact (defect_zero hε _).mp (le_antisymm he (sq_nonneg _))

/-- Canonical spatial traces of all the physical distributions in a mild
trajectory are nonnegative at every position and almost every velocity. -/
theorem nonnegative_slices (hε : 0 < ε) (h : equation.Mild ε u (Icc a b))
    (ha : Nonnegative ε (u a)) (t : ℝ) (ht : t ∈ Icc a b) (x : Vel) :
    ∀ᵐ v, 0 ≤ M v + ε * sqrtM v * X.trace (u t) x v :=
  (preserves_nonnegativity hε h (Icc_subset_Icc le_rfl ht.2) ht.1 ha).trace x

/-- Uniform local existence on bounded H² balls with preservation of
physical nonnegativity. -/
theorem local_nonnegative (hε : 0 < ε) (R : NNReal) :
    ∃ δ > (0:ℝ), ∀ (a : ℝ) (x : X), ‖x‖ ≤ R → Nonnegative ε x →
      ∃ u : ℝ → X, u a = x ∧ equation.Mild ε u (Icc a (a+δ)) ∧
        ∀ t ∈ Icc a (a+δ), Nonnegative ε (u t) := by
  obtain ⟨δ,hd,hl⟩ := local_existence ε R
  refine ⟨δ,hd,fun a x hx hp => ?_⟩
  obtain ⟨u,hu,hs⟩ := hl a x hx
  rw [← hu] at hp
  exact ⟨u,hu,hs,fun _ ht => preserves_nonnegativity hε hs
    (Icc_subset_Icc le_rfl ht.2) ht.1 hp⟩

end BoltzmannBlowup.Fluid.H2
