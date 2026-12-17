module

public import Boltzmann.Data.SchwartzEvolution
public import Boltzmann.Data.Truncated
public import Boltzmann.Main
public import Boltzmann.Radial.Diagonal

/-!
# The diagonal sequence of smooth solutions

The final paragraph of §6 chooses ε at radius R to be the inverse
fourth root of the rate in `eq:blow` (1.4). The theorem
`SchwartzApproximation.sequence` extracts a single sequence of smooth
solutions with all fixed phase Sobolev norms tending to zero uniformly
in time and the indicated time derivative tending to minus infinity.
The phase decay here includes every time derivative at fixed radius.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter
open scoped ContDiff Topology

/-- The diagonal conclusion of the last paragraph of §6. Despite the
uniform smallness in every fixed phase Sobolev order, the signed time
derivative diverges at the origin as the radii tend to infinity. -/
def SchwartzDiagonal (p γ s : ℝ) {N : Bool} (L : AngularLaw s N) : Prop :=
  ∃ f : ℝ → Gas,
    (∀ᶠ R : ℝ in atTop,
      2 ≤ R ∧ 0 < diagonalAmplitude (alpha p γ s) (nu N s) R ∧
      (∀ a : ℝ, 0 ≤ a → ContinuousSobolev a (f R)) ∧
      Solves γ L.μ (truncated p (diagonalAmplitude (alpha p γ s) (nu N s) R) R 0) (f R) ∧
      ContDiffOn ℝ ∞ (Fast.jointGas (f R)) (Icc 0 2 ×ˢ univ) ∧
      Rapid (f R) (fun _ x v => 1 + ‖x‖ + ‖v‖)) ∧
    (∀ a : ℝ, 0 ≤ a → TendstoUniformlyOn
      (fun R t => phaseNorm a (fun z => f R t z.1 z.2)) (fun _ => 0) atTop (Icc (0 : ℝ) 2)) ∧
    Tendsto (fun R => timeD (k p γ s + 1) (f R) (1 - 1 / R) 0 0) atTop atBot

/-- Derive the diagonal sequence using the very same approximating family. -/
theorem SchwartzApproximation.diagonal {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}
    (h : SchwartzApproximation p γ s L) :
    SchwartzDiagonal p γ s L := by
  obtain ⟨r, c, C, F, hr, hc, _, hsol, hs, hb⟩ := h
  let a := alpha p γ s
  let n := nu N s
  refine ⟨fun R => F R (diagonalAmplitude a n R), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℝ), diagonalAmplitude_eventually a n hr]
      with R hR he
    refine ⟨hR, he.1, ?_, hsol R hR _ he⟩
    intro z hz
    obtain ⟨_, _, hB⟩ := hs z hz
    exact (hB R hR _ he).1
  · refine schwartz_diagonal (F := F) (a := a) (n := n) hr hc ?_ ?_
    · intro z hz
      obtain ⟨B, _, hB⟩ := hs z hz
      refine ⟨B, ?_⟩
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR ε he he'
      exact (hB R hR ε ⟨he, he'⟩).2
    · filter_upwards [hb] with R hR ε he he'
      exact (hR ε ⟨he, he'⟩).1

/-- The smooth sequence at the end of §6, with its precise data,
uniform-in-time Sobolev convergence, and signed divergence. -/
theorem SchwartzApproximation.sequence {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}
    (h : SchwartzApproximation p γ s L) (hp : Parameters p γ s N) :
    ∃ (R : ℕ → ℝ) (f : ℕ → Gas), Tendsto R atTop atTop ∧
      (∀ n, 2 ≤ R n ∧ 0 < diagonalAmplitude (alpha p γ s) (nu N s) (R n) ∧
        Solves γ L.μ
          (truncated p (diagonalAmplitude (alpha p γ s) (nu N s) (R n)) (R n) 0) (f n) ∧
        ContDiffOn ℝ ∞ (Fast.jointGas (f n)) (Icc 0 2 ×ˢ univ) ∧
        (∀ a : ℝ, 0 ≤ a → ContinuousSobolev a (f n)) ∧
        ∀ i, Rapid (slabD i (f n)) (fun _ x v => phaseRadius (x, v)) ∧
          ∀ t ∈ Icc (0 : ℝ) 2, ∃ g : SchwartzMap (Vel × Vel) ℝ,
            ∀ x v, g (x, v) = slabD i (f n) t x v) ∧
      (∀ a : ℝ, 0 ≤ a → TendstoUniformlyOn
        (fun n t => phaseNorm a (fun z => f n t z.1 z.2)) (fun _ => 0) atTop (Icc (0 : ℝ) 2)) ∧
      Tendsto (fun n => timeD (k p γ s + 1) (f n) (1 - 1 / R n) 0 0) atTop atBot := by
  obtain ⟨f, hf, hs, hb⟩ := h.diagonal
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hf
  let R (n : ℕ) := R₀ + n
  have hR : Tendsto R atTop atTop := by
    have hR₀' : 0 ≤ R₀ := (by norm_num : (0 : ℝ) ≤ 2).trans (hR₀ R₀ le_rfl).1
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hR₀') tendsto_natCast_atTop_atTop
  refine ⟨R, fun n => f (R n), hR, ?_, ?_, hb.comp hR⟩
  · intro n
    obtain ⟨hn, he, hc, hsol, ht, hd⟩ := hR₀ (R n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
    exact ⟨hn, he, hsol, ht, hc, hsol.rapid_time hp (phaseRegular_of_smooth ht) hd⟩
  · exact fun a ha u hu => hR.eventually (hs a ha u hu)

end Boltzmann
