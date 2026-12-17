module

public import Landau.Consequences
public import Landau.Numeric.Bootstrap
public import Landau.Numeric.Curvature
public import Landau.Numeric.Datum
public import Landau.Numeric.Profile

/-!
# Numerical choices for the constants in Theorem 1

Theorem 1 (`theo:main`) asks for numerical constants computable from the
proof. The choice ε₀ = 10⁻³⁰¹, C = 10³⁰⁰ works in all the assertions.
These deliberately coarse bounds leave room for the curvature estimate.
Even the sum of the bounded C² and Fourier H² norms can be controlled
by this C. No value of a higher derivative bound, a compactness constant
or a cutoff radius enters these two numbers.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau
namespace Numeric

/-- The cap used by the order-two comparison leaves room to bound
the curvature away from zero. -/
theorem cap {ε : ℝ} (h : ε ≤ ((10 : ℝ) ^ 301)⁻¹) : 10 ^ 300 * ε ≤ 1 / 10 :=
  (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 10 ^ 300)).trans_eq (by
    rw [pow_succ (10 : ℝ) 300, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul, one_div])

/-- An intermediate power for comparing the lower order constants. -/
theorem bound_le : (10 : ℝ) ^ 40 ≤ 10 ^ 300 :=
  pow_le_pow_right₀ (by norm_num) (by decide)

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Quantitative information at low orders, independent of the auxiliary
sequence of higher-order constants. -/
structure Estimates (ε : ℝ) (g : ℝ → Phase → ℝ) : Prop where
  /-- Perturbation estimate (3.1). -/
  close : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (10 ^ 300 * ε) (g t - initial)
  /-- Full mixed norm through order two. -/
  norm : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (10 ^ 13) (g t)
  /-- Two-sided bounds at every time before focusing. -/
  range : ∀ t ∈ Ico (0 : ℝ) 1, ∀ q : Phase, g t q ∈ Icc (P q.1 q.2 / 2) (2 * P q.1 q.2)
  /-- The same bounds on the moving trace. -/
  terminal : ∀ q : Phase, movingTrace g q ∈ Icc (P q.1 q.2 / 2) (2 * P q.1 q.2)
  /-- Numerically bounded singular coefficient. -/
  curvature : Singularity.c g ∈ Icc (3 / 4 : ℝ) (5 / 2)

/-- Recover the full second-order norm from the explicit estimate on
the difference. Pass the pointwise estimates to the time-one trace. -/
theorem estimates (hg : Controlled ε C g) (he : ε ≤ ((10 : ℝ) ^ 301)⁻¹)
    (hc : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (10 ^ 300 * ε) (g t - initial)) :
    Estimates ε g := by
  have he' := cap he
  have hr (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
      g t q ∈ Icc (P q.1 q.2 / 2) (2 * P q.1 q.2) := by
    have h := (le_abs_self _).trans ((hc t ht).zero q)
    change g t q - P q.1 q.2 ≤ _ at h
    have hl := h.trans (mul_le_mul_of_nonneg_right he' (P_pos q.1 q.2).le)
    exact ⟨hg.lower t ht q, by linarith only [hl, P_pos q.1 q.2]⟩
  refine ⟨hc, ?_, hr, ?_, curvature_bounds hg (one_le_pow₀ (by norm_num))
    (he'.trans (by norm_num)) hc⟩
  · intro t ht
    have hs := sub_nonneg.mpr ht.2.le
    have hP := (normBound_P_numeric hs (sub_le_self _ ht.1)).lower (by decide : 2 ≤ 4)
    exact Bernstein.normBound_mono hs le_rfl ((add_le_add le_rfl he').trans (by norm_num))
      (Bernstein.normBound_of_sub (hg.smooth t ht) hP (hc t ht))
  · intro q
    exact isClosed_Icc.mem_of_tendsto (hg.movingTrace_tendsto.tendsto_at q)
      (Singularity.eventually_preFocus.mono fun t ht => hr t ht q)

/-- All physical conclusions with the specified common constant. -/
theorem solution (hg : Controlled ε C g) (hn : Estimates ε g) :
    FocusingSolution ε (10 ^ 300) (physical ε g) (focusTrace ε g) (Singularity.c g) where
  initial := hg.datum_eq
  positive := fun _ ht => hg.positive ht
  bounded := by
    intro t ht x v
    let q : Phase := (x + (1 - t) • v, v)
    have hp := (P_le_B q.1 q.2).trans (B_le_one (one_le_bracket _))
    have h : g t q ≤ 10 ^ 300 :=
      (hn.range t ht q).2.trans ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans (le_trans (by norm_num) bound_le))
    exact (mul_le_mul_of_nonneg_left h hg.pos.le).trans_eq (mul_comm _ _)
  smooth := hg.physical_contDiffOn
  equation := hg.landau
  pointwise := fun _ ht => hg.landau.pointwise hg.physical_contDiffOn ht
  regularity := hg.phaseRegularity
  profile := by
    intro t ht x v
    exact (profile hg hn.norm t ht x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (by norm_num) bound_le) hg.pos.le)
      (Real.rpow_nonneg (bracket_pos _).le _))
  unique := hg.unique
  conservation := fun _ ht => hg.conserves ht
  moments := hg.entropyMomentBound
  trace := hg.trace
  trace_positive := hg.focusTrace_pos
  trace_conservation := hg.conserves_trace hg.trace
  hydrodynamics := hg.hydrodynamics
  coefficient_pos := lt_of_lt_of_le (by norm_num) hn.curvature.1
  coefficient := curvature_close hg (one_le_pow₀ (by norm_num)) hn.close
  singularity := hg.focusingLaws

/-- The single family of controlled solutions and their numerical estimates. -/
theorem controlled :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹,
        ∃ g, Controlled ε C g ∧ Estimates ε g ∧
          FocusingSolution ε (10 ^ 300) (physical ε g) (focusTrace ε g) (Singularity.c g) := by
  obtain ⟨_, hb⟩ := explicit_base
  obtain ⟨C, hC, H⟩ := hb.exists_controlled
  refine ⟨C, hC, fun ε he => ?_⟩
  obtain ⟨g, hg, hc, _⟩ := H ε ⟨he.1, he.2.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide)))⟩
  have hn := estimates hg he.2 hc
  exact ⟨g, hg, hn, solution hg hn⟩

end Numeric

/-- Explicit witnesses for the numerical constants of Theorem 1.
The same positive solution also has 3/4 ≤ c ≤ 5/2. -/
theorem kinetic_focusing_explicit :
    ∀ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹,
      SmallDatum ε (10 ^ 300) ∧
      ∃ f F c, FocusingSolution ε (10 ^ 300) f F c ∧ c ∈ Icc (3 / 4 : ℝ) (5 / 2) := by
  obtain ⟨_, _, h⟩ := Numeric.controlled
  intro ε hε
  obtain ⟨_, _, hn, hs⟩ := h ε hε
  exact ⟨(Numeric.smallDatum_holds ε hε.1).mono hε.1.le (pow_le_pow_right₀ (by norm_num) (by decide)),
    _, _, _, hs, hn.curvature⟩

end Landau
