module

public import Landau.Galerkin.Characters
public import Landau.Galerkin.Boundary

/-!
# Fourier projection and differentiation in §3.1

A directional derivative on a sine-cosine pair is a skew-symmetric
two-by-two matrix. Integration by parts against interior data changes
its sign on the analysis side. The result commutes with synthesis,
and induction gives commutation for derivatives of every order.
Together with orthogonality this verifies the spectral hypotheses
used in the Galerkin energy argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau.Galerkin.Cube

open Bernstein

variable (c : Cube)

/-- Integrating a derivative against a mode switches to the other mode,
with a minus sign from integration by parts. -/
theorem moment_directional (k : Lattice) (b : Bool) (v : Phase) {u : Phase → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ interior c.region) :
    c.moment k b (directional v u) = -c.multiplier k b v * c.moment k (!b) u := by
  have hs₀ (x : Phase) (hx : x ∉ c.region) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (hs h)))
  have h := integral_directional c.compact hu (c.realMode_smooth k b) hs₀ v
  calc
    _ = ∫ x in c.region, directional v u x * c.realMode k b x := by
      simp only [moment, mul_comm]
    _ = -(∫ x in c.region, u x * directional v (c.realMode k b) x) := by rw [h, neg_neg]
    _ = _ := by
      simp_rw [directional_realMode, mul_left_comm (u _) (c.multiplier _ _ _),
        mul_comm (u _) (c.realMode _ _ _)]
      rw [integral_const_mul, neg_mul, moment]

/-- Coefficients are real moments with a common volume denominator. -/
theorem fourier_analyse (N : ℕ) (k : ↥(frequencies N)) (b : Bool) (u : Phase → ℝ) :
    (c.fourier N).analyse u (k, b) = (volume.real c.region)⁻¹ * c.moment k b u := by
  change (∫ x in c.region, (volume.real c.region)⁻¹ * c.realMode k b x * u x) = _
  simp only [moment, mul_assoc, integral_const_mul]

/-- The projected field commutes with each of the six spatial derivatives
for functions supported in the interior. -/
theorem fourier_directional (N : ℕ) (d : Direction) {u : Phase → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ interior c.region) :
    directional (dir 1 d) ((c.fourier N).apply u) =
      (c.fourier N).apply (directional (dir 1 d) u) := by
  funext q
  rw [← mixed_single d 1 ((c.fourier N).apply u), Projector.apply, Projector.mixed_synth,
    Projector.apply, Projector.synth]
  change (∑ i : ↥(frequencies N) × Bool,
    (c.fourier N).analyse u i * mixed ![d] 1 (c.realMode i.1 i.2) q) =
    ∑ i : ↥(frequencies N) × Bool,
      (c.fourier N).analyse (directional (dir 1 d) u) i * c.realMode i.1 i.2 q
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [Fintype.sum_bool, fourier_analyse, moment_directional c _ _ _ hu hs,
    mixed_single, directional_realMode, Bool.not_true, Bool.not_false]
  simp only [multiplier, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Differentiation by a word preserves the interior support condition. -/
theorem mixed_support {n : ℕ} (I : Word n) (s : ℝ) {u : Phase → ℝ}
    (hu : ContDiff ℝ ∞ u) : tsupport (mixed I s u) ⊆ tsupport u := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    obtain ⟨d, J, rfl⟩ := exists_prepend I
    rw [mixed_cons d J s hu]
    exact (tsupport_fderiv_apply_subset ℝ (dir s d)).trans (ih J)

/-- Commutation of all spatial derivatives with orthogonal Fourier projection. -/
theorem fourier_commute (N : ℕ) {n : ℕ} (I : Word n) (u : Phase → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ interior c.region) :
    mixed I 1 ((c.fourier N).apply u) = (c.fourier N).apply (mixed I 1 u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨d, J, rfl⟩ := exists_prepend I
    rw [mixed_cons d J 1 ((c.fourier N).smooth_apply u), mixed_cons d J 1 hu, ih J]
    exact c.fourier_directional N d (mixed_smooth J 1 hu) ((mixed_support J 1 hu).trans hs)

/-- The actual sine-cosine projector satisfies all spectral hypotheses
of the Fourier–Galerkin argument at every nonnegative cutoff radius. -/
theorem fourier_spectral (N : ℕ) : (c.fourier N).Spectral where
  orthogonal := c.fourier_orthogonal N
  stable := c.fourier_stable N
  commute := c.fourier_commute N

end Landau.Galerkin.Cube
