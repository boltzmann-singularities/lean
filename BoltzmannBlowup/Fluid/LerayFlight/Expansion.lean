module

public import BoltzmannBlowup.Fluid.LerayFlight.Localization
public import BoltzmannBlowup.Fluid.LerayFlight.Taylor

/-!
# Expansion of a squared acoustic observation

A uniform bound on the spatial trace on every nonnegative time slice
preserves the quadratic order of the translation remainder. No
derivatives of the gas occur in the estimate for Remark 4
(`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {a b d s t T : ℝ} {g : ℝ → ℝ}

private theorem scalar_expansion {x y z A B D : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z-x+s*y| ≤ D*s^2)
    (hs : 0 < s) (ht : s ≤ T) (hd : 0 ≤ D) :
    |z^2 - x^2 + 2*s*(x*y)| ≤ ((B + D*T)^2 + 2*A*D)*s^2 := by
  have hh : |z-x| ≤ (B + D*T)*s := by
    have hid : z-x = z-x+s*y - s*y := by ring
    refine hid ▸ ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hs]
    refine (add_le_add hz (mul_le_mul_of_nonneg_left hy hs.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hd hs.le)]
  have he : z^2 - x^2 + 2*s*(x*y) = (z-x)^2 + 2*x*(z-x+s*y) := by ring
  rw [he]
  have hA := (abs_nonneg _).trans hx
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_pos zero_lt_two,add_mul,mul_assoc]
  have hb := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hb
  have hq := mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two) hz (abs_nonneg _)
    (mul_nonneg zero_le_two hA)
  linarith only [hb,hq]

/-- The profile translation error is sent by the observation to
the corresponding scalar error. -/
theorem Acoustic.observe_residual (h : Acoustic e p u) (hg : Annular a b g)
    (hd : d ∈ Icc 0 T) (hs : d+s ∈ Icc 0 T) (k : ℝ) (y : Vel) (n : ℕ) (ht : 0 ≤ t) :
    observe k y (p n) (u n) (residual g d s) t =
      observe k y (p n) (u n) (outward (d+s) g) t -
        observe k y (p n) (u n) (outward d g) t +
          s * observe k y (p n) (u n) (deriv (outward d g)) t := by
  unfold residual
  rw [h.observe_add ((hg.outward hs).add_scaled (hg.outward hd) (-1))
    (hg.outward hd).diff k y n ht s,h.observe_add (hg.outward hs) (hg.outward hd) k y n ht (-1)]
  ring

/-- On a fixed interval of outward shifts, vary the initial profile and
retain a quadratic error with constant uniform over the sequence. -/
theorem Acoustic.expansion (h : Acoustic e p u) (hg : Annular a b g)
    (hT : 0 ≤ T) (k : ℝ) (y : Vel) :
    ∃ K > (0:ℝ), ∀ d ∈ Icc 0 T, ∀ s > (0:ℝ), d+s ∈ Icc 0 T →
      ∀ n t, 0 ≤ t →
        |observe k y (p n) (u n) (outward (d+s) g) t ^ 2 -
          observe k y (p n) (u n) (outward d g) t ^ 2 +
          2*s*(observe k y (p n) (u n) (outward d g) t *
            observe k y (p n) (u n) (deriv (outward d g)) t)| ≤ K*s^2 := by
  have hl : 0 ≤ b+T-a := sub_nonneg.mpr (hg.order.trans (le_add_of_nonneg_right hT))
  obtain ⟨D,hD,hd⟩ := h.amplitude hg.pos hl k y
  obtain ⟨M₀,h₀⟩ := hg.size
  obtain ⟨M₁,h₁⟩ := hg.diff.size
  obtain ⟨M₂,h₂,hr⟩ := hg.taylor
  have hm := h₀.pos
  refine ⟨(D*M₁ + D*M₂*T)^2 + 2*(D*M₀)*(D*M₂),by positivity,
    fun d ha s hs hb n t ht => ?_⟩
  have hx := hd (hg.outward ha) (hg.outward_size h₀ d) le_rfl le_rfl n t ht
  have hz := hd (hg.remainder ha hb) (hr ha hb hs) le_rfl le_rfl n t ht
  have hv : Size (deriv (outward d g)) M₁ := by
    rw [hg.outward_deriv]
    exact hg.diff.outward_size h₁ d
  have hy := hd (hg.outward ha).diff hv le_rfl le_rfl n t ht
  rw [h.observe_residual hg ha hb k y n ht,← mul_assoc] at hz
  exact scalar_expansion hx hy hz hs (by linarith only [ha.1,hb.2]) (by positivity)


end BoltzmannBlowup.Fluid.LerayFlight
