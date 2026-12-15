module

public import BoltzmannBlowup.Fluid.Energy.Phase

/-!
# Microscopic source estimates under addition and scaling

A `Microscopic` source in `sec:regular` has both a phase L² bound and
a bound on its pairing with any L² test function in terms of the
linearised collision form of the test function. This property is proved
for a collision in `microscopic_collision` and is closed under addition
and scalar multiplication. No projection or gap estimate is required.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.Energy

/-- A collision-form bound, simultaneously for every coefficient and test
function. The constant is an upper bound on the squared size of the source. -/
structure Microscopic (q : Phase → ℝ) (B : ℝ) : Prop where
  /-- L² control. -/
  square : SquareBound phaseVolume q (4 * B)
  /-- The source is absorbed into the linearised dissipation. -/
  absorb : ∀ {e : Phase → ℝ} {A : ℝ}, SquareBound phaseVolume e A → ∀ c : ℝ,
    2 * ((∫ z, e z * linear e z ∂phaseVolume) +
      c * ∫ z, e z * q z ∂phaseVolume) ≤ c ^ 2 * B

variable {e f g : Phase → ℝ} {A B : ℝ}

/-- The velocity estimate passes to phase space by integration in position. -/
theorem microscopic_collision {a b : Vel → ℝ}
    (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ᵐ x, SquareBound volume (atX f x) (a x))
    (hg : ∀ᵐ x, SquareBound volume (atX g x) (b x))
    (hi : Integrable (fun x => a x * b x)) (hb : (∫ x, a x * b x) ≤ B) :
    Microscopic (collision f g) B := by
  have hq := collision_square hm hn hf hg hi hb
  refine ⟨hq, ?_⟩
  intro e E he c
  have hL := he.mul he.linear
  have hQ := he.mul hq
  rw [integral_prod _ hL, integral_prod _ hQ,
    ← integral_const_mul c, ← integral_add hL.integral_prod_left
      (hQ.integral_prod_left.const_mul c), ← integral_const_mul]
  apply (integral_mono_ae
    ((hL.integral_prod_left.add (hQ.integral_prod_left.const_mul c)).const_mul 2)
    (hi.const_mul (c ^ 2)) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  · filter_upwards [he.atX_ae, hf, hg] with x hex hfx hgx
    exact velocity_absorption hex hfx hgx c

/-- The linearised operator itself produces a microscopic source. -/
theorem SquareBound.microscopic (he : SquareBound phaseVolume e A) :
    Microscopic (Energy.linear e) A := by
  refine microscopic_collision (a := fun _ => 1) (continuous_sqrtM.measurable.comp measurable_snd)
    he.meas (ae_of_all _ fun _ => unit_sqrtM) he.atX_ae ?_ ?_
  · simpa only [one_mul] using he.slice_int
  · simpa only [one_mul] using he.slice_le

namespace Microscopic

/-- Increase an upper bound. -/
theorem widen (hf : Microscopic f A) (h : A ≤ B) : Microscopic f B where
  square := hf.square.widen (mul_le_mul_of_nonneg_left h (by norm_num))
  absorb he c := (hf.absorb he c).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

/-- Scale a source by a real number. -/
theorem scale (hf : Microscopic f A) (d : ℝ) :
    Microscopic (fun z => d * f z) (d ^ 2 * A) := by
  refine ⟨(hf.square.scale d).widen (by linarith), ?_⟩
  intro e E he c
  have h := hf.absorb he (c * d)
  simp_rw [mul_left_comm (e _) d, integral_const_mul d]
  rw [← mul_assoc c, ← mul_assoc (c ^ 2), ← mul_pow]
  exact h

/-- Each summand is assigned half of the available dissipation. -/
theorem add (hf : Microscopic f A) (hg : Microscopic g B) :
    Microscopic (fun z => f z + g z) (2 * (A + B)) := by
  refine ⟨(hf.square.add hg.square).widen (by linarith), ?_⟩
  intro e E he c
  simp_rw [mul_add (e _) (f _) (g _)]
  rw [integral_add (he.mul hf.square) (he.mul hg.square)]
  linarith only [hf.absorb he (2 * c), hg.absorb he (2 * c)]

/-- A difference of collision sources has the same bound as their sum. -/
theorem sub (hf : Microscopic f A) (hg : Microscopic g B) :
    Microscopic (fun z => f z - g z) (2 * (A + B)) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

end Microscopic

end BoltzmannBlowup.Fluid.Energy
