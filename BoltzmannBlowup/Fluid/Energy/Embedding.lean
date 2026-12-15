module

public import BoltzmannBlowup.Fluid.Energy.Spatial
public import BoltzmannBlowup.Fluid.Energy.Line

/-!
# Uniform velocity L² bounds from spatial energy

In `sec:regular`, the velocity L² norm at any point is bounded by the
spatial Sobolev norm. Applying the axial estimate successively in all
three coordinates proves `RegularSlice.embed` for all spatial derivatives
through order three. This gives the product estimate without using an
interpolation theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Energy

open Regular

/-- Fixed embedding constant for the squared velocity norm. -/
def embedding : ℝ := (count * 3) ^ 3

/-- Positivity of the embedding constant. -/
theorem embedding_pos : 0 < embedding := by
  have hc : 0 < count := zero_lt_one.trans_le one_le_count
  unfold embedding
  positivity

private def partialDensity (k : ℕ) (f : Vel → Vel → ℝ) (z : Phase) : ℝ :=
  ∑ l ∈ words k, jetSquare l f z

private theorem density_nonneg (k : ℕ) (f : Vel → Vel → ℝ) (z : Phase) :
    0 ≤ partialDensity k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem jet_le_density {k : ℕ} {l : List (Fin 3)} (hl : l.length ≤ k)
    (f : Vel → Vel → ℝ) (x v : Vel) : xJet l f x v ^ 2 ≤ partialDensity k f (x, v) :=
  Finset.single_le_sum (f := fun l => jetSquare l f (x, v))
    (fun _ _ => sq_nonneg _) (mem_words.mpr hl)

private theorem density_continuous {k : ℕ} (hk : k ≤ 6)
    {f : Vel → Vel → ℝ} (hf : RegularSlice f) : Continuous (partialDensity k f) :=
  continuous_finsetSum _ fun l hl => (hf.cont l ((mem_words.mp hl).trans hk)).pow 2

private theorem density_step {k : ℕ} (hk : k < 6) {f : Vel → Vel → ℝ} (hf : RegularSlice f)
    (x v : Vel) (i : Fin 3) :
    ENNReal.ofReal (partialDensity k f (x, v)) ≤
      ENNReal.ofReal (count * 3) *
        ∫⁻ t : ℝ, ENNReal.ofReal (partialDensity (k+1) f (x + t • axis i, v)) := by
  let F := fun t : ℝ => partialDensity (k+1) f (x + t • axis i, v)
  have hF : Continuous F := (density_continuous hk hf).comp
    (show Continuous (fun t : ℝ => (x + t • axis i, v)) by fun_prop)
  have h (l : List (Fin 3)) (hl : l ∈ words k) :
      ENNReal.ofReal (jetSquare l f (x, v)) ≤
        ENNReal.ofReal 3 * ∫⁻ t : ℝ, ENNReal.ofReal (F t) := by
    have hl' := mem_words.mp hl
    simpa only [jetSquare, zero_smul, add_zero] using
      line_lintegral (jet_line hf l x v i) hF
        (fun t => jet_le_density (Nat.le_succ_of_le hl') f (x + t • axis i) v)
        (fun t => jet_le_density (l := i :: l) (Nat.succ_le_succ hl') f (x + t • axis i) v)
  unfold partialDensity
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun l => jetSquare l f (x, v))
    (fun _ _ => sq_nonneg _)]
  refine (Finset.sum_le_sum h).trans ?_
  have hsub : words k ⊆ words 6 :=
    fun _ hl => mem_words.mpr ((mem_words.mp hl).trans hk.le)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (zero_le_one.trans one_le_count),
    mul_assoc]
  apply mul_le_mul_left
  rw [count, ENNReal.ofReal_natCast]
  exact_mod_cast Finset.card_le_card hsub

private theorem density_point {f : Vel → Vel → ℝ} (hf : RegularSlice f) (x v : Vel) :
    ENNReal.ofReal (partialDensity 3 f (x, v)) ≤
      ENNReal.ofReal embedding * ∫⁻ y : Vel, ENNReal.ofReal (partialDensity 6 f (y, v)) := by
  let a := ENNReal.ofReal (count * 3)
  let F := fun y : Vel => ENNReal.ofReal (partialDensity 6 f (y, v))
  have hF : Measurable F := ((density_continuous (k := 6) le_rfl hf).measurable.comp
    (show Measurable (fun y : Vel => (y, v)) by fun_prop)).ennreal_ofReal
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ ≤ a * ∫⁻ t : ℝ, a * ∫⁻ u : ℝ, a * ∫⁻ w : ℝ,
        F (x + t • axis 0 + u • axis 1 + w • axis 2) := by
      apply (density_step (k := 3) (by decide) hf x v 0).trans
      refine mul_le_mul_right (lintegral_mono fun t => ?_) a
      apply (density_step (k := 4) (by decide) hf _ v 1).trans
      exact mul_le_mul_right (lintegral_mono fun _ =>
        density_step (k := 5) (by decide) hf _ v 2) a
    _ = _ := by
      simp_rw [lintegral_const_mul' a _ ha]
      rw [three_axes hF x, embedding, ENNReal.ofReal_pow (by
        have := one_le_count
        linarith)]
      change a * (a * (a * ∫⁻ y, F y)) = a ^ 3 * ∫⁻ y, F y
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- Sobolev embedding, including all velocity slices. -/
theorem RegularSlice.embed {f : Vel → Vel → ℝ} (hf : RegularSlice f)
    {l : List (Fin 3)} (hl : l.length ≤ 3) (x : Vel) :
    (∫ v, xJet l f x v ^ 2) ≤ embedding * energy f := by
  have hi : Integrable (partialDensity 6 f) :=
    integrable_finsetSum _ fun l hl => hf.phase l (mem_words.mp hl)
  have he : energy f = ∫ z, partialDensity 6 f z :=
    (integral_finsetSum _ (fun l hl => hf.phase l (mem_words.mp hl))).symm
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg embedding_pos.le (energy_nonneg f))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hf.slice l (hl.trans (by decide)) x)
      (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_mul embedding_pos.le, he,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg 6 f)),
    Measure.volume_eq_prod Vel Vel,
    lintegral_prod_symm' _ (density_continuous le_rfl hf).measurable.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  exact (ENNReal.ofReal_le_ofReal (jet_le_density hl f x v)).trans (density_point hf x v)

/-- Uniform bound on the undifferentiated velocity norm. -/
theorem RegularSlice.value {f : Vel → Vel → ℝ} (hf : RegularSlice f) (x : Vel) :
    (∫ v, f x v ^ 2) ≤ embedding * energy f :=
  hf.embed (l := []) (by simp) x

end BoltzmannBlowup.Fluid.Energy
