module

public import Boltzmann.Limit.InitialDecay
public import Boltzmann.Construction.Development

/-!
# The initial word estimates in §4

One family of constants works throughout the open range of amplitudes
and for every truncation radius in §6. Thus choosing the small amplitude
threshold independently of the truncation is justified already at the
level of the differentiated initial data.

Section 4 (`sec:construction`). See `kernelSmooth_truncated` and `weightedData_exists`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

/-- All word bounds for the free density and its velocity truncations, at every time. -/
theorem free_word_bound {p : ℝ} (hp : 5 < p) (I : List TransportField) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
      SliceBound p t (C * ε) (word I (free p ε)) ∧
      ∀ R : ℝ, SliceBound p t (C * ε) (word I (truncated p ε R)) := by
  obtain ⟨C, hC, hc⟩ := Initial.word_bound hp I
  refine ⟨C, hC, fun ε hε t => ⟨?_, fun R => ?_⟩⟩
  · simpa only [Initial.model_zero] using hc ε hε 0 t
  · simpa only [Initial.model_inv] using hc ε hε R⁻¹ t

/-- The untruncated profile satisfies the fixed-kernel smoothness assumptions. -/
theorem kernelSmooth_free {p ε : ℝ} (hp : 5 < p) (hε : 0 < ε) (t : ℝ) :
    KernelSmooth p t (free p ε) := by
  refine ⟨free_phase_smooth _ _ _, fun I => ?_⟩
  obtain ⟨C, hC, hc⟩ := free_word_bound hp I
  exact ⟨C * ε, by positivity, (hc ε hε t).1⟩

/-- Every truncated profile satisfies the same fixed-kernel assumptions. -/
theorem kernelSmooth_truncated {p ε : ℝ} (hp : 5 < p) (hε : 0 < ε) (R t : ℝ) :
    KernelSmooth p t (truncated p ε R) := by
  refine ⟨truncated_phase_smooth _ _ _ _, fun I => ?_⟩
  obtain ⟨C, hC, hc⟩ := free_word_bound hp I
  exact ⟨C * ε, by positivity, (hc ε hε t).2 R⟩

/-- The actual initial data in `eq:data` and the final corollary meet the
hypotheses of the regularised construction, with one common choice of constants. -/
theorem weightedData_exists {p : ℝ} (hp : 5 < p) :
    ∃ U : WordConstants, (∀ I, 0 < U I) ∧ ∀ ε : ℝ, 0 < ε →
      WeightedData p ε U (datum p ε) ∧
      ∀ R : ℝ, 0 < R → WeightedData p ε U (truncated p ε R 0) := by
  choose U hU hu using free_word_bound hp
  refine ⟨U, hU, fun ε hε => ⟨?_, fun R _ => ?_⟩⟩
  · exact ⟨fun x v => (datum_pos p hε x v).le, free_phase_smooth p ε 0,
      fun I => (hu I ε hε 0).1.congr (word_congr (t := 0)
        (f := free p ε) (g := fun _ => datum p ε) rfl I)⟩
  · exact ⟨fun x v => (truncated_pos p hε R 0 x v).le, truncated_phase_smooth p ε R 0,
      fun I => ((hu I ε hε 0).2 R).congr (word_congr (t := 0)
        (f := truncated p ε R) (g := fun _ => truncated p ε R 0) rfl I)⟩

end Boltzmann
