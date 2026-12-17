module

public import Boltzmann.Data.Povzner.Truncation
public import Boltzmann.Data.Povzner.Time

/-!
# Transported observables

The tests needed in §5, `eq:mom` (5.1), and for the final corollary are a single
family. In velocity we use one partner factor and in space we use three. Both are
bounded by `partnerWeight`.

The main declarations are `Mode.test`, `Mode.cap`, `Mode.weight_line`,
`Mode.partner` and `Mode.factor`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory

/-- The two choices of transported bracket. -/
inductive Mode where
  /-- The free spatial bracket H. -/
  | spatial
  /-- The velocity bracket V. -/
  | velocity

namespace Mode

/-- Common translation in the collision gauge. -/
def shift : Mode → Vel → Vel
  | spatial => id
  | velocity => fun _ => 0

/-- Common dilation in the collision gauge. -/
def scale : Mode → ℝ → ℝ
  | spatial => fun t => 1 - t
  | velocity => fun _ => 1

/-- Number of partner factors extracted in the angular estimate. -/
def share : Mode → ℕ
  | spatial => 3
  | velocity => 1

/-- Bracket to be propagated by the moment argument. -/
def weight (d : Mode) : Gas := fun t x => gauge (d.shift x) (d.scale t)

/-- The even power of the transported bracket. -/
def test (d : Mode) (n : ℕ) : Gas := fun t x => power n (d.shift x) (d.scale t)

/-- Truncated even power of the transported bracket. -/
def cap (d : Mode) (n : ℕ) (T : ℝ) : Gas := fun t x => capped n T (d.shift x) (d.scale t)

/-- Fractional partner power never exceeds the whole moment. -/
theorem share_le (d : Mode) (n : ℕ) : d.share ≤ 2 * n + 4 := by
  cases d <;> simp [share]

/-- Spatial specialisation of the general weight. -/
theorem weight_spatial : spatial.weight = H := rfl

/-- Velocity specialisation of the general weight. -/
theorem weight_velocity : velocity.weight = fun _ _ v => bracket v := by
  funext t x v
  exact gauge_velocity v

/-- The transported weights are at least one. -/
theorem one_le_weight (d : Mode) (t : ℝ) (x v : Vel) : 1 ≤ d.weight t x v :=
  one_le_bracket _

/-- Pointwise positivity of the weights. -/
theorem weight_pos (d : Mode) (t : ℝ) (x v : Vel) : 0 < d.weight t x v :=
  bracket_pos _

/-- The tests are powers of the weight. -/
theorem test_eq (d : Mode) (n : ℕ) (t : ℝ) (x v : Vel) :
    d.test n t x v = d.weight t x v ^ (2 * n + 4) := rfl

/-- Both weights are constant along free lines. -/
theorem weight_line (d : Mode) (t : ℝ) (y v : Vel) :
    d.weight t (y + t • v) v = d.weight 0 y v := by
  cases d with
  | velocity => rfl
  | spatial =>
    rw [weight_spatial, H, H, Y, Y, add_assoc, ← add_smul,
      show t + (1 - t) = 1 - 0 by ring]

/-- A truncated observable remains transported. -/
theorem cap_line (d : Mode) (n : ℕ) (T t : ℝ) (y v : Vel) :
    d.cap n T t (y + t • v) v = d.cap n T 0 y v := by
  exact congrArg (fun u => min (u ^ (2 * n + 4)) T) (d.weight_line t y v)

/-- Joint continuity of the transported weight. -/
theorem continuous_weight (d : Mode) :
    Continuous (fun z : ℝ × Vel × Vel => d.weight z.1 z.2.1 z.2.2) := by
  cases d <;> simp only [weight_spatial, weight_velocity, H, Y, bracket] <;> fun_prop

/-- Measurability of the phase weight on a time slice. -/
theorem measurable_weight (d : Mode) (t : ℝ) : Measurable (Function.uncurry (d.weight t)) :=
  by
    change Measurable (fun z : Vel × Vel => d.weight t z.1 z.2)
    cases d <;> simp only [weight_spatial, weight_velocity, H, Y, bracket] <;>
      fun_prop

/-- Measurability of the moment test on a time slice. -/
theorem measurable_test (d : Mode) (n : ℕ) (t : ℝ) :
    Measurable (Function.uncurry (d.test n t)) :=
  (d.measurable_weight t).pow_const _

/-- Measurability of the truncated test on a time slice. -/
theorem measurable_cap (d : Mode) (n : ℕ) (T t : ℝ) :
    Measurable (Function.uncurry (d.cap n T t)) :=
  (d.measurable_test n t).min measurable_const

/-- The partner factor fits in the common majorant. -/
theorem partner (d : Mode) (p t : ℝ) (x w : Vel) :
    d.weight t x w ^ d.share * W p t x w ≤ partnerWeight p t x w := by
  cases d with
  | spatial => exact spatial_mul_W_le _ _ _ _
  | velocity => rw [weight_velocity, share, pow_one]; exact velocity_mul_W_le _ _ _ _

/-- The resulting factor on the first particle is controlled by the
transported moment and the first velocity moment. -/
theorem factor (d : Mode) (n : ℕ) {t : ℝ} (ht : |1 - t| ≤ 1) (ht' : t ≠ 1) (x v : Vel) :
    d.weight t x v ^ (2 * n + 4 - d.share) * (1 + bracket v / bracket x ^ 3) ≤
      2 * momentRate n t * (d.test n t x v + bracket v) := by
  cases d with
  | spatial => exact spatial_factor _ ht ht' _ _
  | velocity =>
    rw [test_eq, weight_velocity, share]
    exact velocity_factor _ _ _ _

end Mode

/-- Moment pairing of a phase test with a density at a single time. -/
def pairing (f ψ : Vel → Vel → ℝ) : ℝ :=
  ∫ z : Vel × Vel, ψ z.1 z.2 * f z.1 z.2

end Boltzmann.Povzner
