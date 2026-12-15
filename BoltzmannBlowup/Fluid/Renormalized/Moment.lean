module

public import BoltzmannBlowup.Fluid.Renormalized.Finite

/-!
# Uniform approximation by bounded renormalisations

In the continuation argument for Remark 4, `sec:conclude`, the
rational normalisation used by velocity averaging must approximate
the full solution in local L¹, uniformly in the sequence. Theorem
`uniform_trunc` gives this directly from the entropy estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {a B δ η H : ℝ} {f : Vel → Vel → ℝ}

/-- The bounded density used for velocity averaging. -/
def trunc (B a : ℝ) := B*a/(B+a)

/-- The truncation lies between zero and its parameter. -/
theorem trunc_bounds (hB : 0 < B) (ha : 0 ≤ a) :
    0 ≤ trunc B a ∧ trunc B a ≤ B ∧ trunc B a ≤ a := by
  have hs := add_pos_of_pos_of_nonneg hB ha
  unfold trunc
  exact ⟨by positivity, (div_le_iff₀ hs).mpr (by nlinarith),
    (div_le_iff₀ hs).mpr (by nlinarith)⟩

/-- The loss is bounded by a small multiple of entropy plus mass. -/
theorem trunc_error (hδ : 0 < δ) :
    ∃ B > (0:ℝ), ∀ v a, 0 ≤ a → a - trunc B a ≤ δ * (entropyTerm v a + a) := by
  obtain ⟨L,hL,hl⟩ := large_amplitude hδ
  let B := L / δ
  have hB : 0 < B := div_pos hL hδ
  refine ⟨B,hB,fun v a ha => ?_⟩
  have he := entropy_nonneg v ha
  rw [mul_add]
  rcases le_total L a with h | h
  · exact ((sub_le_self _ (trunc_bounds hB ha).1).trans (hl v a h)).trans
      (le_add_of_nonneg_right (mul_nonneg hδ.le ha))
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hδ.le he))
    have hs := add_pos_of_pos_of_nonneg hB ha
    have hd : a ≤ δ * (B+a) := by
      rw [mul_add,show δ*B = L from mul_div_cancel₀ _ hδ.ne']
      exact h.trans (le_add_of_nonneg_right (mul_nonneg hδ.le ha))
    unfold trunc
    rw [sub_le_comm,le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_right hd ha]

/-- The absolute density is bounded by its second velocity weight. -/
theorem density_le_weight (f : Vel → Vel → ℝ) (z : Phase) :
    |f z.1 z.2| ≤ phaseWeight 2 f z :=
  le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (Moments.bracket_one _) zero_le_two)

/-- Integrability of the density on a spatial ball with unrestricted velocities. -/
theorem FiniteEntropy.mass_int (h : FiniteEntropy f H) (R : ℝ) :
    Integrable (Function.uncurry f) (localVolume R) :=
  (h.moment R).1.mono' h.measurable.aestronglyMeasurable
    (ae_of_all _ (density_le_weight f))

/-- Integrability and a uniform bound for the truncation error in phase space. -/
theorem uniform_trunc (H R : ℝ) (hη : 0 < η) :
    ∃ B > (0:ℝ), ∀ {f : Vel → Vel → ℝ}, FiniteEntropy f H →
      Integrable (fun z : Phase => f z.1 z.2 - trunc B (f z.1 z.2)) (localVolume R) ∧
      (∫ x in Metric.closedBall (0:Vel) R, ∫ v, f x v - trunc B (f x v)) ≤ η := by
  obtain ⟨A,hA,ha⟩ := uniform_moment H R
  let δ := η / (|H|+A)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,hb⟩ := trunc_error hδ
  refine ⟨B,hB,fun {f} hf => ?_⟩
  obtain ⟨hi,he⟩ := ha hf
  let g (z : Phase) := f z.1 z.2 - trunc B (f z.1 z.2)
  have hm : Measurable g :=
    hf.measurable.sub ((measurable_const.mul hf.measurable).div
      (measurable_const.add hf.measurable))
  have hg : Integrable g (localVolume R) := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hf.local_nonneg R] with z hz
    obtain ⟨h₁,_,h₂⟩ := trunc_bounds hB hz
    unfold g
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact ((sub_le_self _ h₁).trans (le_abs_self _)).trans (density_le_weight f z)
  refine ⟨hg, ?_⟩
  suffices (∫ z, g z ∂localVolume R) ≤ η by
    rw [integral_prod _ hg] at this
    exact this
  have h₁ := ((hf.local_int R).add hi).const_mul δ
  refine (integral_mono_ae hg h₁ ?_).trans ?_
  · filter_upwards [hf.local_nonneg R] with z hz
    refine (hb z.2 _ hz).trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact add_le_add le_rfl ((le_abs_self _).trans (density_le_weight f z))
  · simp only [integral_const_mul, Pi.add_apply, integral_add (hf.local_int R) hi]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add ((hf.local_le R).trans (le_abs_self _)) he) hδ.le).trans ?_
    exact (div_mul_cancel₀ η (show |H|+A ≠ 0 by positivity)).le

end BoltzmannBlowup.Fluid.Renormalized
