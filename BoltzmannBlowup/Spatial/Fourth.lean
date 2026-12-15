module

public import BoltzmannBlowup.Spatial.Difference

/-!
# The even difference in the revised theorem

Section 2, `eq:profile` to `eq:difference`, when `m = 4`.
The centre enters an even forward difference with positive sign.
We apply the derivative lower bound to its negative, then take absolute
values at the two endpoints. The error in the five input derivatives
is measured before taking the difference.

§2.8, `eq:difference` (2.10). Main declarations `fourth_gap` and `fourth_endpoint`.
-/

@[expose] public section

namespace BoltzmannBlowup

open Set

/-- Fourth forward difference of five samples at equally spaced offsets. -/
noncomputable def fourthDiff (u : ℕ → ℝ) : ℝ :=
  u 4 - 4 * u 3 + 6 * u 2 - 4 * u 1 + u 0

/-- A centre near `-A` and four neighbours near `-B` separate the negative
fourth difference from zero when `A - B > 16 ε`. -/
theorem fourth_gap {u : ℕ → ℝ} {A B ε : ℝ}
    (hc : |u 0 + A| ≤ ε) (ho : ∀ j : ℕ, 0 < j → j ≤ 4 → |u j + B| ≤ ε) :
    A - B - 16 * ε ≤ -fourthDiff u := by
  unfold fourthDiff
  linarith only [(abs_le.mp hc).2, (abs_le.mp (ho 1 (by decide) (by decide))).1,
    (abs_le.mp (ho 2 (by decide) (by decide))).2, (abs_le.mp (ho 3 (by decide) (by decide))).1,
    (abs_le.mp (ho 4 (by decide) (by decide))).2]

/-- The five estimates on parallel characteristics yield the fourth-order
endpoint bound in `eq:difference` by the mean value theorem. -/
theorem fourth_endpoint {a b A B ε : ℝ} {f g : ℕ → ℝ → ℝ} (hab : a < b)
    (hd : ∀ j ≤ 4, ∀ s ∈ Icc a b, HasDerivAt (f j) (g j s) s)
    (hc : ∀ s ∈ Ioo a b, |g 0 s + A| ≤ ε)
    (ho : ∀ s ∈ Ioo a b, ∀ j : ℕ, 0 < j → j ≤ 4 → |g j s + B| ≤ ε) :
    (A - B - 16 * ε) * (b - a) / 2 ≤
      max |fourthDiff (fun j => f j a)| |fourthDiff (fun j => f j b)| := by
  have hder : ∀ s ∈ Icc a b, HasDerivAt (fun t => -fourthDiff (fun j => f j t))
      (-fourthDiff (fun j => g j s)) s := by
    intro s hs
    have d := fun (j : ℕ) (hj : j ≤ 4) => hd j hj s hs
    exact (((((d 4 (by decide)).sub ((d 3 (by decide)).const_mul 4)).add
      ((d 2 (by decide)).const_mul 6)).sub ((d 1 (by decide)).const_mul 4)).add
      (d 0 (by decide))).neg
  simpa only [abs_neg] using
    (endpoint_of_deriv_lower (F := fun s => -fourthDiff (fun j => f j s))
      (G := fun s => -fourthDiff (fun j => g j s)) (L := A - B - 16 * ε) hab hder
      (fun s hs => fourth_gap (u := fun j => g j s) (hc s hs) (ho s hs)))

end BoltzmannBlowup
