module

public import BoltzmannBlowup.Fluid.Hydro.Scale

/-!
# Parabolic comparison fields in the diagonal argument

For §6, `sec:conclude`, choose explicit dilations approaching the identity
and an interval of smooth existence through the focus time for each
dilated flow. The rescaling preserves viscosity two in `eq:NS`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.Parabolic

variable {T : ℝ} {u : Field}

/-- Dilations approach the identity strictly from below. -/
def b (n : ℕ) : ℝ := ((n : ℝ) + 1) / (n + 2)

/-- A sequence of comparison times strictly before the terminal time. -/
def S (T : ℝ) (n : ℕ) : ℝ := b n ^ 2 * T

/-- A time strictly after the terminal time where the comparison field is still smooth. -/
def U (T : ℝ) (n : ℕ) : ℝ := min (T + 1) ((T + T / b n ^ 2) / 2)

/-- The viscosity-preserving rescaling of the comparison field. -/
def rescaled (u : Field) (n : ℕ) : Field := changeVelocity (b n) (b n) u

/-- Positivity of each dilation. -/
theorem b_pos (n : ℕ) : 0 < b n := by unfold b; positivity

/-- Uniform lower bound for the spatial factors in the change of variables. -/
theorem half_le_b (n : ℕ) : 1 / 2 ≤ b n := by
  rw [b, le_div_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- All dilations shorten the time interval strictly. -/
theorem b_lt_one (n : ℕ) : b n < 1 := by
  rw [b, div_lt_one (by positivity)]
  linarith

/-- The parabolic dilations converge to the identity. -/
theorem b_limit : Tendsto b atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  unfold b
  dsimp
  field_simp
  ring

/-- Positivity of the comparison times. -/
theorem S_pos (hT : 0 < T) (n : ℕ) : 0 < S T n := mul_pos (pow_pos (b_pos n) _) hT

private theorem sq_lt_one (n : ℕ) : b n ^ 2 < 1 := by
  rw [sq]
  exact (mul_lt_of_lt_one_right (b_pos n) (b_lt_one n)).trans (b_lt_one n)

/-- Each comparison time is strictly before the focus time. -/
theorem S_lt (hT : 0 < T) (n : ℕ) : S T n < T :=
  mul_lt_of_lt_one_left hT (sq_lt_one n)

/-- The comparison times exhaust the interval before the focus. -/
theorem S_limit (T : ℝ) : Tendsto (S T) atTop (𝓝 T) := by
  have h := (b_limit.pow 2).mul_const T
  rw [one_pow, one_mul] at h
  exact h

private theorem lt_div (hT : 0 < T) (n : ℕ) : T < T / b n ^ 2 :=
  (lt_div_iff₀ (pow_pos (b_pos n) _)).mpr (mul_lt_of_lt_one_right hT (sq_lt_one n))

/-- The interval used for the regular gas extends past the focus. -/
theorem U_gt (hT : 0 < T) (n : ℕ) : T < U T n :=
  lt_min (lt_add_one _) (by linarith [lt_div hT n])

/-- A common finite upper bound for the extended intervals. -/
theorem U_le (T : ℝ) (n : ℕ) : U T n ≤ T + 1 := min_le_left _ _

/-- The rescaled velocity solves the same fluid system on the extended interval. -/
theorem extend (hT : 0 < T) (h : NS T u) (n : ℕ) :
    ∃ p, HydroSolution (U T n) (rescaled u n) p := by
  obtain ⟨p, hp⟩ := h
  have hb := b_pos n
  have hs := hT.trans (U_gt hT n)
  have hlt : U T n < T / b n ^ 2 := lt_of_le_of_lt (min_le_right _ _) (by
    linarith [lt_div hT n])
  have H := (hp (b n * b n * U T n) ⟨by positivity, by
    rw [mul_comm, ← sq]; exact (lt_div_iff₀ (by positivity)).mp hlt⟩).scale hb hb le_rfl hs
  rw [show b n * 2 / b n = 2 by field_simp] at H
  exact ⟨_, H⟩

end BoltzmannBlowup.Fluid.Parabolic
