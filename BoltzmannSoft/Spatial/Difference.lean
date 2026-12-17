module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Second and third spatial differences along characteristics

Section 2.6. For (2.10)–(2.11), `eq:profile` and `eq:diff`, on each fixed time
slab the centre line has derivative close to −A, the others close
to −B, with an absolute error at most ε and A > B. The order
is two or three, according to γ. The sign of the lower estimate
depends on its parity. In `second_endpoint` and `third_endpoint` we use
the mean value theorem in time to bound the larger endpoint.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section

namespace BoltzmannSoft

open Set Filter Topology

/-- Second forward difference of three equally spaced samples. -/
noncomputable def secondDiff (u : ℕ → ℝ) : ℝ :=
  u 2 - 2 * u 1 + u 0

/-- A centre near −A and neighbours near −B give a negative second
difference, provided four times the error is smaller than the gap. -/
theorem second_gap {u : ℕ → ℝ} {A B ε : ℝ}
    (hc : |u 0 + A| ≤ ε) (ho : ∀ j : ℕ, 0 < j → j ≤ 2 → |u j + B| ≤ ε) :
    A - B - 4 * ε ≤ -secondDiff u := by
  unfold secondDiff
  linarith only [(abs_le.mp hc).2, (abs_le.mp (ho 1 (by decide) (by decide))).1,
    (abs_le.mp (ho 2 (by decide) (by decide))).2]

/-- Forward difference of order three on samples indexed by the offset. -/
noncomputable def thirdDiff (u : ℕ → ℝ) : ℝ :=
  u 3 - 3 * u 2 + 3 * u 1 - u 0

/-- The error in the third difference is at most eight times the input
error in the direction needed for the lower bound. -/
theorem third_gap {u : ℕ → ℝ} {A B ε : ℝ}
    (hc : |u 0 + A| ≤ ε) (ho : ∀ j : ℕ, 0 < j → j ≤ 3 → |u j + B| ≤ ε) :
    A - B - 8 * ε ≤ thirdDiff u := by
  unfold thirdDiff
  linarith only [(abs_le.mp hc).2, (abs_le.mp (ho 1 (by decide) (by decide))).1,
    (abs_le.mp (ho 2 (by decide) (by decide))).2, (abs_le.mp (ho 3 (by decide) (by decide))).1]

/-- A signed lower derivative bound forces at least one large endpoint. -/
theorem endpoint_of_deriv_lower {a b L : ℝ} {F G : ℝ → ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt F (G s) s)
    (hl : ∀ s ∈ Ioo a b, L ≤ G s) :
    L * (b - a) / 2 ≤ max |F a| |F b| := by
  have hcont : ContinuousOn F (Icc a b) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F G hab hcont
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have h := hl s hs
  rw [he] at h
  have h₁ : -F a ≤ max |F a| |F b| := (neg_le_abs _).trans (le_max_left _ _)
  have h₂ : F b ≤ max |F a| |F b| := (le_abs_self _).trans (le_max_right _ _)
  linarith only [h₁, h₂, (le_div_iff₀ (sub_pos.mpr hab)).mp h]

/-- The odd case of §2 `eq:diff`. The samples are the values along the four
parallel characteristics, and `g j` is the derivative on line `j`. -/
theorem third_endpoint {a b A B ε : ℝ} {f g : ℕ → ℝ → ℝ} (hab : a < b)
    (hd : ∀ j ≤ 3, ∀ s ∈ Icc a b, HasDerivAt (f j) (g j s) s)
    (hc : ∀ s ∈ Ioo a b, |g 0 s + A| ≤ ε)
    (ho : ∀ s ∈ Ioo a b, ∀ j : ℕ, 0 < j → j ≤ 3 → |g j s + B| ≤ ε) :
    (A - B - 8 * ε) * (b - a) / 2 ≤
      max |thirdDiff (fun j => f j a)| |thirdDiff (fun j => f j b)| := by
  refine endpoint_of_deriv_lower (F := fun s => thirdDiff (fun j => f j s))
    (G := fun s => thirdDiff (fun j => g j s)) hab ?_ ?_
  · intro s hs
    have d := fun (j : ℕ) (hj : j ≤ 3) => hd j hj s hs
    exact (((d 3 (by decide)).sub ((d 2 (by decide)).const_mul 3)).add
      ((d 1 (by decide)).const_mul 3)).sub (d 0 (by decide))
  · exact fun s hs => third_gap (u := fun j => g j s) (hc s hs) (ho s hs)

/-- The even case of (2.11) uses the negative of the second difference. -/
theorem second_endpoint {a b A B ε : ℝ} {f g : ℕ → ℝ → ℝ} (hab : a < b)
    (hd : ∀ j ≤ 2, ∀ s ∈ Icc a b, HasDerivAt (f j) (g j s) s)
    (hc : ∀ s ∈ Ioo a b, |g 0 s + A| ≤ ε)
    (ho : ∀ s ∈ Ioo a b, ∀ j : ℕ, 0 < j → j ≤ 2 → |g j s + B| ≤ ε) :
    (A - B - 4 * ε) * (b - a) / 2 ≤
      max |secondDiff (fun j => f j a)| |secondDiff (fun j => f j b)| := by
  have hder : ∀ s ∈ Icc a b, HasDerivAt (fun t => -secondDiff (fun j => f j t))
      (-secondDiff (fun j => g j s)) s := by
    intro s hs
    have d := fun (j : ℕ) (hj : j ≤ 2) => hd j hj s hs
    exact (((d 2 (by decide)).sub ((d 1 (by decide)).const_mul 2)).add
      (d 0 (by decide))).neg
  simpa only [abs_neg] using
    (endpoint_of_deriv_lower (F := fun s => -secondDiff (fun j => f j s))
      (G := fun s => -secondDiff (fun j => g j s)) (L := A - B - 4 * ε) hab hder
      (fun s hs => second_gap (u := fun j => g j s) (hc s hs) (ho s hs)))

/-- Equation on a sampled line, with quantitative relative errors. -/
def SampleControl (value slope F L c δ : ℝ) : Prop :=
  ∃ ν gain : ℝ, slope = gain - value * ν ∧
    |value - F| ≤ 2 * (δ * F) ∧ |ν - L * c| ≤ 2 * (δ * L) ∧
    |gain| ≤ δ * (F * L)

/-- The three errors give a bound in units of the leading scale F L. -/
theorem sample_derivative_error {value slope F L c δ : ℝ}
    (hF : 0 ≤ F) (hL : 0 ≤ L) (hc : |c| ≤ 1)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2)
    (h : SampleControl value slope F L c δ) :
    |slope + F * L * c| ≤ 7 * δ * (F * L) := by
  obtain ⟨ν, gain, eqn, hd, hn, hg⟩ := h
  have hv : |value| ≤ 2 * F := by
    have ht := abs_add_le (value - F) F
    rw [sub_add_cancel, abs_of_nonneg hF] at ht
    linarith only [ht, hd, mul_le_mul_of_nonneg_right hsmall hF]
  have hn' : |L * c - ν| ≤ 2 * (δ * L) := by
    rw [abs_sub_comm]
    exact hn
  have hc' : |L * c| ≤ L := by
    rw [abs_mul, abs_of_nonneg hL]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hL
  have h₁ : |value * (L * c - ν)| ≤ 2 * F * (2 * (δ * L)) := by
    rw [abs_mul]
    exact mul_le_mul hv hn' (abs_nonneg _) (by linarith only [hF])
  have h₂ : |(F - value) * (L * c)| ≤ 2 * (δ * F) * L := by
    rw [abs_mul, abs_sub_comm F value]
    exact mul_le_mul hd hc' (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hδ hF))
  rw [show slope + F * L * c =
    gain + value * (L * c - ν) + (F - value) * (L * c) by rw [eqn]; ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hg h₁)) h₂).trans ?_
  exact le_of_eq (by ring)

end BoltzmannSoft
