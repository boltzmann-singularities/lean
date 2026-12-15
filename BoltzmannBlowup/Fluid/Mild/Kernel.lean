module

public import BoltzmannBlowup.Fluid.Mild.Volterra

/-!
# Collision estimates in a single velocity slice

Sections 4 and 5, `eq:gain`, `eq:remainder`. This file records the
simultaneous gain and mass estimates on the slab. It also establishes
the signed bilinear identities for the collision integrals, including
the mixed term needed to subtract two solutions.
The main declarations are `KernelBounds` and `KernelBounds.plus_sub`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Exchange of the two input velocities by the antipodal map. -/
theorem Qplus_comm (f g : Vel → ℝ) (v : Vel) : Qplus f g v = Qplus g f v := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  refine (hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)
    (QplusTerm f g v)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change QplusTerm f g v (z.1, -z.2) = _
  simp only [QplusTerm, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
  rw [mul_comm (f _)]

/-- Signed polarisation of the nonlinear gain. -/
theorem Qplus_difference {f g : Vel → ℝ} {v : Vel}
    (hff : Integrable (QplusTerm f f v) collisionMeasure)
    (hgg : Integrable (QplusTerm g g v) collisionMeasure)
    (hfg : Integrable (QplusTerm f g v) collisionMeasure)
    (hgf : Integrable (QplusTerm g f v) collisionMeasure) :
    Qplus f f v - Qplus g g v = Qplus (f - g) (f + g) v := by
  have he : QplusTerm (f - g) (f + g) v =
      QplusTerm f f v - QplusTerm g g v + (QplusTerm f g v - QplusTerm g f v) := by
    ext p
    simp only [QplusTerm, Pi.sub_apply, Pi.add_apply]
    ring
  unfold Qplus
  rw [he, integral_add' (hff.sub hgg) (hfg.sub hgf), integral_sub' hff hgg,
    integral_sub' hfg hgf]
  change _ = _ + (Qplus f g v - Qplus g f v)
  rw [Qplus_comm f g, sub_self, add_zero]

/-- On the diagonal the symmetric loss is exactly the velocity density times f. -/
theorem Q_self (f : Vel → ℝ) (v : Vel) :
    Q f f v = Qplus f f v - f v * mass f := by
  unfold Q
  ring

/-- Uniform velocity integral bounds on the regular times of the slab. -/
structure KernelBounds (ε T U C : ℝ) : Prop where
  /-- The gain and mass constants are taken positive. -/
  pos : 0 < C
  /-- The third estimate in (4.1). -/
  gain : ∀ t ∈ regularTimes T U, ∀ x v,
    Bound (envelope ε T t x) (envelope ε T t x) v
      (C * timeWeight T t * bracket v ^ (-(9 : ℝ) / 2))
  /-- The mass estimate after weakening its time singularity. -/
  density : ∀ t ∈ regularTimes T U, ∀ x,
    IntegralBound volume (envelope ε T t x) (C * timeWeight T t)

/-- The required uniform velocity bounds hold on both sides of the focus. -/
theorem kernel_bounds {ε T U : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1) :
    ∃ C : ℝ, KernelBounds ε T U C := by
  obtain ⟨A,hA,ha⟩ := gain_envelope hε hT
  obtain ⟨D,hD,hd⟩ := mass_envelope hε hT
  refine ⟨A+D, by positivity, ?_, ?_⟩
  · intro t ht x v
    refine (ha t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v).enlarge ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (timeWeight_nonneg _ _))
      (Real.rpow_nonneg (bracket_pos _).le _)
  · intro t ht x
    refine (hd t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x).enlarge ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (timeWeight_nonneg _ _)

variable {ε T U C A B : ℝ} {F G : Gas}

/-- Addition of functions bounded by the same nonnegative weight. -/
theorem add_control {α : Type*} {f g w : α → ℝ}
    (hf : ∀ z, |f z| ≤ A * w z) (hg : ∀ z, |g z| ≤ B * w z) :
    ∀ z, |(f + g) z| ≤ (A + B) * w z := by
  intro z
  rw [Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf _) (hg _))

/-- Subtraction of functions bounded by the same nonnegative weight. -/
theorem sub_control {α : Type*} {f g w : α → ℝ}
    (hf : ∀ z, |f z| ≤ A * w z) (hg : ∀ z, |g z| ≤ B * w z) :
    ∀ z, |(f - g) z| ≤ (A + B) * w z := by
  intro z
  rw [Pi.sub_apply, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf _) (hg _))

/-- Pointwise addition of weighted gases. -/
theorem Weighted.add (hf : Weighted ε T U A F) (hg : Weighted ε T U B G) :
    Weighted ε T U (A + B) (F + G) :=
  ⟨hf.joint.add hg.joint, fun s hs x => add_control (hf.bound s hs x) (hg.bound s hs x)⟩

/-- Pointwise subtraction of weighted gases. -/
theorem Weighted.sub (hf : Weighted ε T U A F) (hg : Weighted ε T U B G) :
    Weighted ε T U (A + B) (F - G) :=
  ⟨hf.joint.sub hg.joint, fun s hs x => sub_control (hf.bound s hs x) (hg.bound s hs x)⟩

/-- Relaxation of the uniform constant. -/
theorem Weighted.enlarge (hf : Weighted ε T U A F) (h : A ≤ B) :
    Weighted ε T U B F :=
  ⟨hf.joint, fun t ht x v => (hf.bound t ht x v).trans
    (mul_le_mul_of_nonneg_right h (Gain.envelope_pos _ _ _ _ _).le)⟩

namespace KernelBounds

/-- Absolute gain estimate for two weighted gases. -/
theorem plus (h : KernelBounds ε T U C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Weighted ε T U A F) (hg : Weighted ε T U B G) {t : ℝ}
    (ht : t ∈ regularTimes T U) (x v : Vel) :
    Bound (F t x) (G t x) v (A * B * (C * timeWeight T t * bracket v ^ (-(9 : ℝ) / 2))) :=
  (h.gain t ht x v).dom hA hB (hf.bound t ht.1 x) (hg.bound t ht.1 x)

/-- Absolute mass estimate for a weighted gas. -/
theorem number (h : KernelBounds ε T U C) (hA : 0 ≤ A)
    (hf : Weighted ε T U A F) {t : ℝ} (ht : t ∈ regularTimes T U) (x : Vel) :
    IntegralBound volume (F t x) (A * (C * timeWeight T t)) :=
  (h.density t ht x).dom hA (hf.bound t ht.1 x)

/-- Difference of densities in terms of the signed difference of gases. -/
theorem rho_sub (h : KernelBounds ε T U C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Weighted ε T U A F) (hg : Weighted ε T U B G) {t : ℝ}
    (ht : t ∈ regularTimes T U) (x : Vel) :
    rho (F - G) t x = rho F t x - rho G t x :=
  integral_sub ((h.number hA hf ht x).integrable (hf.joint.measurable ht.1 x))
    ((h.number hB hg ht x).integrable (hg.joint.measurable ht.1 x))

/-- Exact difference of gains for two weighted gases. -/
theorem plus_sub (h : KernelBounds ε T U C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Weighted ε T U A F) (hg : Weighted ε T U B G) {t : ℝ}
    (ht : t ∈ regularTimes T U) (x v : Vel) :
    Qplus (F t x) (F t x) v - Qplus (G t x) (G t x) v =
      Qplus ((F - G) t x) ((F + G) t x) v := by
  have mf := hf.joint.measurable ht.1 x
  have mg := hg.joint.measurable ht.1 x
  exact Qplus_difference ((h.plus hA hA hf hf ht x v).integrable mf mf)
    ((h.plus hB hB hg hg ht x v).integrable mg mg)
    ((h.plus hA hB hf hg ht x v).integrable mf mg)
    ((h.plus hB hA hg hf ht x v).integrable mg mf)

end KernelBounds

end BoltzmannBlowup.Fluid.Mild
