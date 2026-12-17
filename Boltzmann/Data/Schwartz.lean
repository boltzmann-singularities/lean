module

public import Boltzmann.Data.Rapid
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Rapid decay in the full phase space

In the last corollary the Gaussian multiplier yields velocity decay in addition to
decay in the transported spatial variable. These estimates combine to give uniform
rapid decay on the full phase space and a Schwartz map on each time slice.

In Corollary 5 (`sec:consequences`), `Rapid.phase` combines the two weights and
`Rapid.schwartz` constructs the Schwartz map.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set
open scoped ContDiff

/-- Uniform rapid phase decay follows from rapid decay in both of the
transported brackets. -/
theorem Rapid.phase {f : Gas} (hH : Rapid f H) (hV : Rapid f (fun _ _ v => bracket v)) :
    Rapid f (fun _ x v => phaseRadius (x, v)) := by
  intro j k
  obtain ⟨A, hA, ha⟩ := hH j (2 * k)
  obtain ⟨B, hB, hb⟩ := hV j (2 * k)
  refine ⟨4 ^ k * (A + B), by positivity, ?_⟩
  intro t ht z
  have hv := bracket_pos z.2
  have hh : 0 < H t z.1 z.2 := bracket_pos _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans (one_le_phaseRadius _)) (phaseRadius_le ht z.1 z.2) k)
    (norm_nonneg _)).trans
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (bracket z.2) (H t z.1 z.2) with hvh | hhv
  · have hu := pow_le_pow_left₀ (mul_nonneg hv.le hh.le) (mul_le_mul_of_nonneg_right hvh hh.le) k
    rw [← sq, ← pow_mul] at hu
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
      ((ha t ht z).trans (le_add_of_nonneg_right hB.le))
  have hu := pow_le_pow_left₀ (mul_nonneg hv.le hh.le) (mul_le_mul_of_nonneg_left hhv hv.le) k
  rw [← sq, ← pow_mul] at hu
  exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
    ((hb t ht z).trans (le_add_of_nonneg_left hA.le))

/-- Uniform bounds for all standard phase Schwartz seminorms. -/
theorem Rapid.seminorms {f : Gas} (h : Rapid f (fun _ x v => phaseRadius (x, v))) (k j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ z : Vel × Vel,
      ‖z‖ ^ k * ‖iteratedFDeriv ℝ j (fun p : Vel × Vel => f t p.1 p.2) z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := h j k
  refine ⟨C, hC, fun t ht z => ?_⟩
  have hn : ‖z‖ ≤ phaseRadius z := by
    rw [Prod.norm_def, phaseRadius]
    exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn k)
    (norm_nonneg _)).trans (hb t ht z)

/-- A time slice with rapid phase decay, bundled as a Mathlib Schwartz map. -/
def Rapid.schwartz {f : Gas} (h : Rapid f (fun _ x v => phaseRadius (x, v)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hs : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)) :
    SchwartzMap (Vel × Vel) ℝ where
  toFun z := f t z.1 z.2
  smooth' := hs
  decay' k j := by
    obtain ⟨C, _, hb⟩ := h.seminorms k j
    exact ⟨C, hb t ht⟩

/-- Evaluation of the bundled time slice. -/
theorem Rapid.schwartz_apply {f : Gas} (h : Rapid f (fun _ x v => phaseRadius (x, v)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hs : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)) (x v : Vel) :
    h.schwartz ht hs (x, v) = f t x v := rfl

end Boltzmann
