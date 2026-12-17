module

public import Landau.Galerkin.Basic

/-!
# Orthogonal projections of the linear equation

In §3.1 the Fourier projection drops out when the equation differentiated
by a word I is paired with the same derivative of the approximate
solution. We prove this for any finite system with the three spectral
properties, as well as the Pythagorean identity and both contractions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace Landau.Galerkin.Projector
open Bernstein

variable {Q : Set Phase} (P : Projector Q) {u v : Phase → ℝ}

/-- Synthesis preserves spatial smoothness. -/
theorem smooth_synth (c : P.ι → ℝ) : ContDiff ℝ ∞ (P.synth c) :=
  ContDiff.sum fun i _ => contDiff_const.mul (P.smooth i)

/-- Every projected field is smooth. -/
theorem smooth_apply (f : Phase → ℝ) : ContDiff ℝ ∞ (P.apply f) := P.smooth_synth _

/-- Apply the given spatial word to each mode in the expansion. -/
theorem mixed_synth {n : ℕ} (I : Word n) (c : P.ι → ℝ) (x : Phase) :
    mixed I 1 (P.synth c) x = ∑ i, c i * mixed I 1 (P.mode i) x := by
  unfold synth
  rw [mixed_sum I 1 _ (fun i y => c i * P.mode i y)
    (fun i _ => contDiff_const.mul (P.smooth i))]
  exact Finset.sum_congr rfl fun i _ => mixed_const_mul I 1 (c i) (P.smooth i) x

/-- The expansion with zero input vanishes. -/
@[simp] theorem apply_zero : P.apply 0 = 0 := by
  ext x
  simp [apply, synth, analyse]

/-- Projection commutes with subtraction on continuous functions. -/
theorem apply_sub (hQ : IsCompact Q) (hu : Continuous u) (hv : Continuous v) :
    P.apply (u - v) = P.apply u - P.apply v := by
  have h (i) : P.analyse (u - v) i = P.analyse u i - P.analyse v i := by
    simp only [analyse, Pi.sub_apply, mul_sub]
    exact integral_sub (((P.continuous i).mul hu).continuousOn.integrableOn_compact hQ)
      (((P.continuous i).mul hv).continuousOn.integrableOn_compact hQ)
  ext x
  simp only [apply, synth, Pi.sub_apply, h, sub_mul, Finset.sum_sub_distrib]

/-- Every projection belongs to the prescribed finite-dimensional space. -/
theorem inRange_apply (f : Phase → ℝ) : P.InRange (P.apply f) := ⟨P.analyse f, rfl⟩

variable {P}

/-- The space of modes is closed under subtraction. -/
theorem InRange.sub (hu : P.InRange u) (hv : P.InRange v) : P.InRange (u - v) := by
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  refine ⟨c - d, ?_⟩
  ext x
  simp [synth, sub_mul, Finset.sum_sub_distrib]

namespace Spectral
variable (hP : P.Spectral)
include hP

/-- Closure under mixed derivatives follows by expanding the modes. -/
theorem mixed_mem {n : ℕ} (I : Word n) (hu : P.InRange u) :
    P.InRange (mixed I 1 u) := by
  obtain ⟨c, rfl⟩ := hu
  choose d hd using hP.stable I
  refine ⟨fun j => ∑ i, c i * d i j, ?_⟩
  ext x
  rw [mixed_synth]
  simp only [hd, synth, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Integrating an element of the trial space against a test function
gives the same result as testing against its projection. -/
theorem pair (hQ : IsCompact Q) (hu : P.InRange u) (hv : Continuous v) :
    (∫ x in Q, u x * P.apply v x) = ∫ x in Q, u x * v x := by
  obtain ⟨c, rfl⟩ := hu
  have aux (w : Phase → ℝ) (hw : Continuous w) :
      (∫ x in Q, P.synth c x * w x) = ∑ i, c i * ∫ x in Q, P.mode i x * w x := by
    simp only [synth, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
    · exact fun i _ => (continuous_const.mul ((P.smooth i).continuous.mul hw)).continuousOn
        |>.integrableOn_compact hQ
  rw [aux _ (P.smooth_apply _).continuous, aux _ hv]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hP.orthogonal i v hv)

/-- The cancellation in the differentiated Galerkin identity. -/
theorem pair_mixed (hQ : IsCompact Q) {n : ℕ} (I : Word n) (hu : P.InRange u)
    (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ interior Q) :
    (∫ x in Q, mixed I 1 u x * mixed I 1 (P.apply v) x) =
      ∫ x in Q, mixed I 1 u x * mixed I 1 v x := by
  rw [hP.commute I _ hv hs]
  exact hP.pair hQ (hP.mixed_mem I hu) (mixed_smooth I 1 hv).continuous

/-- Orthogonal decomposition, including the residual. -/
theorem pythagoras (hQ : IsCompact Q) (hu : Continuous u) :
    (∫ x in Q, P.apply u x ^ 2) + (∫ x in Q, (P.apply u x - u x) ^ 2) =
      ∫ x in Q, u x ^ 2 := by
  have hp := (P.smooth_apply u).continuous
  have hi : IntegrableOn (fun x => P.apply u x ^ 2) Q :=
    (hp.pow 2).continuousOn.integrableOn_compact hQ
  have hj : IntegrableOn (fun x => P.apply u x * u x) Q :=
    (hp.mul hu).continuousOn.integrableOn_compact hQ
  have hk : IntegrableOn (fun x => u x ^ 2) Q := (hu.pow 2).continuousOn.integrableOn_compact hQ
  have he : (∫ x in Q, P.apply u x ^ 2) = ∫ x in Q, P.apply u x * u x := by
    simpa only [sq] using hP.pair hQ (P.inRange_apply u) hu
  have hx : (fun x => (P.apply u x - u x) ^ 2) =
      fun x => P.apply u x ^ 2 - 2 * (P.apply u x * u x) + u x ^ 2 := by
    ext x
    ring
  have hs : IntegrableOn (fun x => P.apply u x ^ 2 - 2 * (P.apply u x * u x)) Q :=
    hi.sub (hj.const_mul 2)
  rw [hx, integral_add hs hk, integral_sub hi (hj.const_mul 2),
    integral_const_mul, he]
  ring

/-- The projection and the residual both have L² operator norm at most one. -/
theorem contractions (hQ : IsCompact Q) (hu : Continuous u) :
    (∫ x in Q, P.apply u x ^ 2) ≤ (∫ x in Q, u x ^ 2) ∧
    (∫ x in Q, (P.apply u x - u x) ^ 2) ≤ ∫ x in Q, u x ^ 2 := by
  rw [← hP.pythagoras hQ hu]
  exact ⟨le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _),
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)⟩

end Spectral
end Landau.Galerkin.Projector
