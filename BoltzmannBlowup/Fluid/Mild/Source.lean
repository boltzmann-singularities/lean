module

public import BoltzmannBlowup.Fluid.Mild.Local

/-!
# Signed and positivity-preserving collision sources

Section 5, `sec:perturbation`, `eq:control`. The fixed point uses
absolute values in the gain alone. This auxiliary map coincides with
the signed source on nonnegative gases, and it has the same estimates
for differences. The loss is kept linear in the value on a trajectory.
The main declarations are `KernelBounds.signed_lipschitz` and
`KernelBounds.modified_lipschitz`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- The pointwise absolute value of a gas. -/
def magnitude (F : Gas) : Gas := fun t x v => |F t x v|

/-- A source allowing independent gain and loss data. -/
def collision (ε : ℝ) (X F : Gas) : Gas := fun t x v =>
  (ε ^ 2)⁻¹ * (Qplus (X t x) (X t x) v - F t x v * rho F t x)

/-- Signed nonlinear collision operator in transport time. -/
def signed (ε : ℝ) (F : Gas) : Gas := fun t x v =>
  (ε ^ 2)⁻¹ * Q (F t x) (F t x) v

/-- Collision source with a nonnegative gain at every stage. -/
def modified (ε : ℝ) (F : Gas) : Gas := collision ε (magnitude F) F

/-- The signed operator uses identical data in gain and loss. -/
theorem signed_eq (ε : ℝ) (F : Gas) : signed ε F = collision ε F F := by
  ext t x v
  exact congrArg ((ε ^ 2)⁻¹ * ·) (Q_self (F t x) v)

/-- The auxiliary source is the signed source on nonnegative velocity slices. -/
theorem modified_eq {F : Gas} {t : ℝ} {x : Vel}
    (h : ∀ z, 0 ≤ F t x z) (ε : ℝ) (v : Vel) :
    modified ε F t x v = signed ε F t x v := by
  have he : magnitude F t x = F t x := funext fun z => abs_of_nonneg (h z)
  rw [signed_eq, modified, collision, he, collision]

variable {ε T U C A B : ℝ} {F G X Y : Gas}

/-- Multiplication by a constant preserves uniform integrable control. -/
theorem Source.const_mul (hf : Source T U F) (a : ℝ) :
    Source T U (fun t x v => a * F t x v) := by
  obtain ⟨D,hD⟩ := hf.bounded
  refine ⟨ContinuousOn.const_mul hf.joint a, |a| * D, fun s hs x v => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD s hs x v) (abs_nonneg _)

/-- A source multiplied by a bounded continuous function is still admissible. -/
theorem Weighted.mul_source (hf : Weighted ε T U A F) (hA : 0 ≤ A)
    (hg : Source T U G) : Source T U (fun t x v => F t x v * G t x v) := by
  obtain ⟨D,hD⟩ := hg.bounded
  refine ⟨ContinuousOn.mul (hf.joint.mono (fun _ ht => ht.1)) hg.joint, A * 2 * D,
    fun s hs x v => ?_⟩
  rw [abs_mul, mul_assoc (A * 2)]
  exact mul_le_mul ((hf.bound s hs.1 x v).trans
    (mul_le_mul_of_nonneg_left (envelope_le_two _ _ _ _ _) hA)) (hD s hs x v)
    (abs_nonneg _) (by positivity)

/-- The weighted ball is stable under taking absolute values. -/
theorem Weighted.magnitude (hf : Weighted ε T U A F) :
    Weighted ε T U A (Mild.magnitude F) := by
  refine ⟨ContinuousOn.abs hf.joint, fun t ht x v => ?_⟩
  rw [Mild.magnitude, abs_abs]
  exact hf.bound t ht x v

namespace KernelBounds

/-- Density as a source constant in its last variable. -/
theorem density_source (h : KernelBounds ε T U C) (hε : 0 < ε) (hA : 0 ≤ A)
    (hf : Weighted ε T U A F) : Source T U (fun t x _ => rho F t x) := by
  refine ⟨(hf.localTail hε hA).density (by norm_num) hf.joint, A * C,
    fun t ht x v => ?_⟩
  rw [mul_assoc]
  exact (h.number hA hf ht x).abs_le

/-- Bilinear gain as an admissible source. -/
theorem gain_source (h : KernelBounds ε T U C) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Weighted ε T U A F) (hg : Weighted ε T U B G) :
    Source T U (fun t x v => Qplus (F t x) (G t x) v) := by
  refine ⟨(hf.localTail hε hA).gain (hg.localTail hε hB) (by norm_num) hf.joint hg.joint,
    A * B * C, fun t ht x v => ?_⟩
  have hC := h.pos
  have hk := timeWeight_nonneg T t
  refine (h.plus hA hB hf hg ht x v).abs_le.trans ?_
  rw [mul_assoc (A * B) C]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (by simpa only [neg_div] using decay_le_one (by norm_num : (0 : ℝ) ≤ 9 / 2) v))
    (by positivity)

/-- Independent data in gain and loss give an admissible source. -/
theorem collision_source (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hx : Weighted ε T U B X) (hf : Weighted ε T U B F) :
    Source T U (collision ε X F) :=
  ((h.gain_source hε hB hB hx hx).sub
    (hf.mul_source hB (h.density_source hε hB hf))).const_mul _

/-- The true nonlinear collision source is admissible. -/
theorem signed_source (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) : Source T U (signed ε F) := by
  rw [signed_eq]
  exact h.collision_source hε hB hf hf

/-- The auxiliary collision source is admissible. -/
theorem modified_source (h : KernelBounds ε T U C) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) : Source T U (modified ε F) :=
  h.collision_source hε hB hf.magnitude hf

/-- Exact subtraction of the collision terms at a regular time. -/
theorem collision_sub (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hx : Weighted ε T U B X) (hy : Weighted ε T U B Y)
    (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    {t : ℝ} (ht : t ∈ regularTimes T U) (x v : Vel) :
    collision ε X F t x v - collision ε Y G t x v =
      (ε ^ 2)⁻¹ * (Qplus ((X - Y) t x) ((X + Y) t x) v -
        G t x v * rho (F - G) t x - (F t x v - G t x v) * rho F t x) := by
  rw [collision, collision, ← h.plus_sub hB hB hx hy ht x v, h.rho_sub hB hB hf hg ht x]
  ring

/-- Exact difference of signed sources with the mixed gain in (5.4). -/
theorem signed_sub (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    {t : ℝ} (ht : t ∈ regularTimes T U) (x v : Vel) :
    signed ε F t x v - signed ε G t x v =
      (ε ^ 2)⁻¹ * (Qplus ((F - G) t x) ((F + G) t x) v -
        G t x v * rho (F - G) t x - (F t x v - G t x v) * rho F t x) := by
  rw [signed_eq, signed_eq]
  exact h.collision_sub hB hf hg hf hg ht x v

/-- A time-local Lipschitz estimate for collision differences. -/
theorem collision_lipschitz (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hx : Weighted ε T U B X) (hy : Weighted ε T U B Y)
    (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    {t : ℝ} (ht : t ∈ regularTimes T U) {x : Vel} {a : ℝ} (ha : 0 ≤ a)
    (hxy : ∀ z, |X t x z - Y t x z| ≤ a * envelope ε T t x z)
    (hfg : ∀ z, |F t x z - G t x z| ≤ a * envelope ε T t x z) (v : Vel) :
    |collision ε X F t x v - collision ε Y G t x v| ≤
      ((ε ^ 2)⁻¹ * (4 * B * C)) * a * timeWeight T t * envelope ε T t x v := by
  have hC := h.pos
  have hk := timeWeight_nonneg T t
  have he := Gain.envelope_pos ε T t x v
  have hp := ((h.gain t ht x v).dom (F := (X - Y) t x) ha (add_nonneg hB hB)
    hxy ((hx.add hy).bound t ht.1 x)).abs_le
  have hq := hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (power_le_envelope ε T t x v) (by positivity)) (by positivity))
  have hd : |rho (F - G) t x| ≤ a * (C * timeWeight T t) :=
    ((h.density t ht x).dom (g := (F - G) t x) ha hfg).abs_le
  have hr : |rho F t x| ≤ B * (C * timeWeight T t) := (h.number hB hf ht x).abs_le
  rw [h.collision_sub hB hx hy hf hg ht x v, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (ε ^ 2)⁻¹)]
  have hd' := mul_le_mul (hg.bound t ht.1 x v) hd (abs_nonneg _) (by positivity)
  have hr' := mul_le_mul (hfg v) hr (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hd' hr'
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hq hd')) hr')) (by positivity)).trans_eq (by ring)

/-- The signed source has the same Lipschitz estimate. -/
theorem signed_lipschitz (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    {t : ℝ} (ht : t ∈ regularTimes T U) {x : Vel} {a : ℝ} (ha : 0 ≤ a)
    (hfg : ∀ z, |F t x z - G t x z| ≤ a * envelope ε T t x z) (v : Vel) :
    |signed ε F t x v - signed ε G t x v| ≤
      ((ε ^ 2)⁻¹ * (4 * B * C)) * a * timeWeight T t * envelope ε T t x v := by
  rw [signed_eq, signed_eq]
  exact h.collision_lipschitz hB hf hg hf hg ht ha hfg hfg v

/-- The auxiliary source has the same Lipschitz estimate. -/
theorem modified_lipschitz (h : KernelBounds ε T U C) (hB : 0 ≤ B)
    (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    {t : ℝ} (ht : t ∈ regularTimes T U) {x : Vel} {a : ℝ} (ha : 0 ≤ a)
    (hfg : ∀ z, |F t x z - G t x z| ≤ a * envelope ε T t x z) (v : Vel) :
    |modified ε F t x v - modified ε G t x v| ≤
      ((ε ^ 2)⁻¹ * (4 * B * C)) * a * timeWeight T t * envelope ε T t x v :=
  h.collision_lipschitz hB hf.magnitude hg.magnitude hf hg ht ha
    (fun z => (abs_abs_sub_abs_le_abs_sub _ _).trans (hfg z)) hfg v

end KernelBounds

end BoltzmannBlowup.Fluid.Mild
