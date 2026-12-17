module

public import Landau.Galerkin.Fourier
public import Landau.Galerkin.Wavenumber
public import Landau.Galerkin.Energy

/-!
# Energy of finite Fourier sums

For the real projector on a phase cube, the two squared moments at
each frequency give that frequency's contribution to the integrated
square. We estimate the sum weighted by the squared length of the
frequency by testing the six coordinate derivatives of the input.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau.Galerkin.Cube

open Bernstein (directional directional_smooth mixed_single Index indexOf)

variable (c : Cube) {u : Phase → ℝ}

/-- Contribution of the lattice point k to the integrated square. -/
def power (k : Lattice) (u : Phase → ℝ) : ℝ :=
  (volume.real c.region)⁻¹ * (c.moment k true u ^ 2 + c.moment k false u ^ 2)

/-- Frequency power is nonnegative. -/
theorem power_nonneg (k : Lattice) (u : Phase → ℝ) : 0 ≤ c.power k u :=
  mul_nonneg (inv_nonneg.mpr c.volume_pos.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The synthesis and analysis pairings give the exact mass of a projected field. -/
theorem integral_sq_fourier (N : ℕ) (hu : Continuous u) :
    (∫ q in c.region, (c.fourier N).apply u q ^ 2) =
      ∑ k ∈ frequencies N, c.power k u := by
  have hP := (c.fourier_spectral N).pair c.compact ((c.fourier N).inRange_apply u) hu
  have he : (∫ q in c.region, (c.fourier N).apply u q ^ 2) =
      ∫ q in c.region, (c.fourier N).apply u q * u q := by simpa only [sq] using hP
  rw [he]
  let A := fun k b => (volume.real c.region)⁻¹ * c.moment k b u
  have hi (k : Lattice) (b : Bool) :
      Integrable (fun q => A k b * (c.realMode k b q * u q)) (volume.restrict c.region) :=
    (continuous_const.mul ((c.realMode_smooth k b).continuous.mul hu)).continuousOn
      |>.integrableOn_compact c.compact
  have hr (q : Phase) : (c.fourier N).apply u q * u q = ∑ k ∈ frequencies N,
      (A k true * (c.realMode k true q * u q) + A k false * (c.realMode k false q * u q)) := by
    simp only [real_apply, Finset.sum_mul, add_mul, mul_assoc, A]
  simp_rw [hr]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_add (hi k true) (hi k false), integral_const_mul, integral_const_mul]
    unfold power A moment
    ring
  · exact fun k _ => (hi k true).add (hi k false)

/-- On smooth functions supported in the interior, each directional
derivative multiplies the power by the squared angular frequency. -/
theorem power_directional (k : Lattice) (v : Phase) (hu : ContDiff ℝ ∞ u)
    (hs : tsupport u ⊆ interior c.region) :
    c.power k (directional v u) = c.angle k v ^ 2 * c.power k u := by
  simp only [power, moment_directional c _ _ _ hu hs, Bool.not_true, Bool.not_false, multiplier,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- Weighting the powers by a single squared angular coordinate
is controlled by the energy of order one. -/
theorem sum_directional_power_le (N : ℕ) (d : Direction) (hu : ContDiff ℝ ∞ u)
    (hs : tsupport u ⊆ interior c.region) :
    (∑ k ∈ frequencies N, c.angle k (dir 1 d) ^ 2 * c.power k u) ≤
      energySq c.region 1 u := by
  have hd := (directional_smooth (dir 1 d) hu).continuous
  simp_rw [← power_directional c _ (dir 1 d) hu hs]
  rw [← integral_sq_fourier c N hd]
  refine ((c.fourier_spectral N).contractions c.compact hd).1.trans ?_
  exact integral_mono ((hd.pow 2).continuousOn.integrableOn_compact c.compact)
    (energy_integrable 1 c.compact hu) (fun q => by
      rw [← mixed_single d 1 u]
      exact Finset.single_le_sum (f := fun i : Index 1 => mixed i.2 1 u q ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (indexOf le_rfl ![d])))

/-- A uniform bound for the partial sums with the full squared frequency
weight. Its constant depends on the chart but not on N or the input. -/
theorem weighted_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u : Phase → ℝ), ContDiff ℝ ∞ u →
      tsupport u ⊆ interior c.region →
      (∑ k ∈ frequencies N, (lengthSq k : ℝ) * c.power k u) ≤ C * energySq c.region 1 u := by
  obtain ⟨C, hC, hc⟩ := c.exists_frequency_bound
  refine ⟨C * 6, by positivity, fun N u hu hs => ?_⟩
  calc
    _ ≤ ∑ k ∈ frequencies N, (C * ∑ d, c.angle k (dir 1 d) ^ 2) * c.power k u :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc k) (c.power_nonneg k u)
    _ = C * ∑ d, ∑ k ∈ frequencies N, c.angle k (dir 1 d) ^ 2 * c.power k u := by
      rw [Finset.sum_comm (s := Finset.univ) (t := frequencies N)]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ C * ∑ _d : Direction, energySq c.region 1 u := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun d _ => c.sum_directional_power_le N d hu hs) hC.le
    _ = _ := by simp [Direction, mul_assoc]

end Landau.Galerkin.Cube
