module

public import BoltzmannBlowup.Fluid.Regular.Sample

/-!
# Polynomial weights on the characteristic shear

In §2 (`sec:regular`, `eq:background`), spatial weights on the perturbation
can be propagated together with velocity weights. We compare weights
at two velocities colliding in a common spatial fibre. One full weight
can be placed on the faster velocity. A weight on the other input costs
a power of the faster velocity, which an equilibrium factor can absorb.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Fluid.Regular

/-- A common bound on the norm of both transport shears. -/
def shearBound (ε S : ℝ) := 1 + S / ε

/-- A bounded truncation of a phase weight. -/
def cutWeight (k : ℕ) (N : ℝ) (z : Phase) : ℝ := min ((1 + ‖z‖)^k) N

variable {ε S t N : ℝ}

/-- Lower bound on the common shear constant. -/
theorem shearBound_one (hε : 0 < ε) (hS : 0 ≤ S) : 1 ≤ shearBound ε S :=
  le_add_of_nonneg_right (div_nonneg hS hε.le)

/-- Positivity of the common shear constant. -/
theorem shearBound_pos (hε : 0 < ε) (hS : 0 ≤ S) : 0 < shearBound ε S :=
  zero_lt_one.trans_le (shearBound_one hε hS)

/-- Bound on transport of the first coordinate. -/
theorem freeX_norm (hε : 0 < ε) (ht : |t| ≤ S) (z : Phase) :
    ‖freeX ε t z.1 z.2‖ ≤ shearBound ε S * ‖z‖ := by
  unfold freeX shearBound
  rw [add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_fst_le z) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hε]
  exact mul_le_mul (div_le_div_of_nonneg_right ht hε.le) (norm_snd_le z) (norm_nonneg _)
    (div_nonneg ((abs_nonneg _).trans ht) hε.le)

/-- Bound on the phase norm of the backward shear. -/
theorem back_norm (hε : 0 < ε) (ht : t ∈ Icc 0 S) (z : Phase) :
    ‖back ε t z‖ ≤ shearBound ε S * ‖z‖ := by
  change max ‖freeX ε (-t) z.1 z.2‖ ‖z.2‖ ≤ _
  exact max_le (freeX_norm hε (by simpa only [abs_neg,abs_of_nonneg ht.1] using ht.2) z)
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _)
      (shearBound_one hε (ht.1.trans ht.2))))

/-- The physical phase norm is controlled by the material phase norm. -/
theorem norm_le_back (hε : 0 < ε) (ht : t ∈ Icc 0 S) (z : Phase) :
    ‖z‖ ≤ shearBound ε S * ‖back ε t z‖ := by
  have hx := freeX_norm hε (show |t| ≤ S by simpa only [abs_of_nonneg ht.1] using ht.2) (back ε t z)
  change ‖freeX ε t (freeX ε (-t) z.1 z.2) z.2‖ ≤ _ at hx
  have he := freeX_undo ε (-t) z.1 z.2
  rw [neg_neg] at he
  rw [he] at hx
  exact max_le hx ((norm_snd_le (back ε t z)).trans (le_mul_of_one_le_left
    (norm_nonneg _) (shearBound_one hε (ht.1.trans ht.2))))

/-- Replacing the physical radius by the material radius in a phase weight. -/
theorem radius_le_back (hε : 0 < ε) (ht : t ∈ Icc 0 S) (z : Phase) :
    1 + ‖z‖ ≤ shearBound ε S * (1 + ‖back ε t z‖) := by
  rw [mul_add,mul_one]
  exact add_le_add (shearBound_one hε (ht.1.trans ht.2)) (norm_le_back hε ht z)

private theorem compare (hε : 0 < ε) (ht : t ∈ Icc 0 S) {u v : Vel}
    (hu : ‖v‖ ≤ 2 * ‖u‖) (x w : Vel) :
    1 + ‖back ε t (x,v)‖ ≤
      2 * shearBound ε S ^ 2 * (1 + max ‖back ε t (x,w)‖ ‖u‖) := by
  let L := shearBound ε S
  let A := max ‖back ε t (x,w)‖ ‖u‖
  have hL : 1 ≤ L := shearBound_one hε (ht.1.trans ht.2)
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hA : 0 ≤ A := (norm_nonneg _).trans (le_max_right ..)
  have hx : ‖x‖ ≤ L * A :=
    (norm_fst_le (x,w)).trans ((norm_le_back hε ht (x,w)).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) hl))
  have hv : ‖v‖ ≤ 2 * (L*A) := hu.trans (mul_le_mul_of_nonneg_left
    ((le_max_right ..).trans (le_mul_of_one_le_left hA hL)) (by norm_num))
  have h : ‖(x,v)‖ ≤ 2 * (L*A) := max_le (by linarith only [hx,norm_nonneg x]) hv
  have h' : ‖back ε t (x,v)‖ ≤ L * (2 * (L*A)) :=
    (back_norm hε ht _).trans (mul_le_mul_of_nonneg_left h hl)
  change _ ≤ 2 * L^2 * (1+A)
  nlinarith only [h',one_le_pow₀ hL (n := 2)]

/-- Nonnegativity of the truncated weight. -/
theorem cutWeight_nonneg (hN : 0 ≤ N) (k : ℕ) (z : Phase) : 0 ≤ cutWeight k N z :=
  le_min (by positivity) hN

/-- Monotonicity of the truncated phase weight under a multiplicative
comparison of the untruncated radii. -/
theorem cutWeight_scale (hN : 0 ≤ N) (k : ℕ) {C : ℝ} {z w : Phase}
    (hC : 1 ≤ C) (h : 1 + ‖z‖ ≤ C * (1+‖w‖)) :
    cutWeight k N z ≤ C^k * cutWeight k N w := by
  unfold cutWeight
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans (one_le_pow₀ hC)),← mul_pow]
  exact min_le_min (pow_le_pow_left₀ (by positivity) h _)
    (le_mul_of_one_le_left hN (one_le_pow₀ hC))

/-- At the faster input the weight costs only the fixed shear constant. -/
theorem cutWeight_fast (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hN : 0 ≤ N)
    {u v : Vel} (hu : ‖v‖ ≤ 2 * ‖u‖) (x : Vel) (k : ℕ) :
    cutWeight k N (back ε t (x,v)) ≤
      (2 * shearBound ε S ^ 2)^k * cutWeight k N (back ε t (x,u)) := by
  have h := compare hε ht hu x u
  rw [max_eq_left (show ‖u‖ ≤ _ from norm_snd_le (back ε t (x,u)))] at h
  exact cutWeight_scale hN k (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (shearBound_one hε (ht.1.trans ht.2)))) h

/-- At the remaining input one additional weight on the faster velocity
is sufficient, without any use of a spatial bound on the equilibrium. -/
theorem cutWeight_other (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hN : 0 ≤ N)
    {u v : Vel} (hu : ‖v‖ ≤ 2 * ‖u‖) (x w : Vel) (k : ℕ) :
    cutWeight k N (back ε t (x,v)) ≤ (2 * shearBound ε S ^ 2)^k *
      (1+‖u‖)^k * cutWeight k N (back ε t (x,w)) := by
  rw [← mul_pow]
  refine cutWeight_scale hN k (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀
      (shearBound_one hε (ht.1.trans ht.2)))) (by simp)) ?_
  refine (compare hε ht hu x w).trans ?_
  rw [mul_assoc _ (1+‖u‖)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← max_add_add_left]
  exact max_le (le_mul_of_one_le_left (by positivity) (by simp))
    (le_mul_of_one_le_right (by positivity) (by simp))

end BoltzmannBlowup.Fluid.Regular
