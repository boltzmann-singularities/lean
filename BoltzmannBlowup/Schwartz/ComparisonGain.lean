module

public import BoltzmannBlowup.Schwartz.ContinuationDefs
public import BoltzmannBlowup.Collision.SlowPartner
public import BoltzmannBlowup.Collision.Near
public import BoltzmannBlowup.Collision.Far
public import BoltzmannBlowup.Conservation.Polar

/-!
# Absorbing the slow partners into the loss

For Remark 3 (`rem:schwartz`) and (1.1) (`eq:boltzmann`), split the gain
according to which outgoing velocity has the smaller bracket. Use the
radial integral for slow partners and the integrable majorant for all
other collisions. Each slow partner costs at most half the frequency.
Together they contribute the coefficient of the loss in the comparison
for a high weighted supremum.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoltzmannBlowup

private def slowTerm (k : Kernel) (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  slowPartner k f v p.1 (postW v p.1 p.2.val)

private def slowTerm' (k : Kernel) (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  slowPartner k f v p.1 (postV v p.1 p.2.val)

private theorem slow_term_integral (k : Kernel) (v : Vel) {f : Vel → ℝ}
    (hf : Continuous f) (hn : ∀ w, 0 ≤ f w)
    (hl : Integrable (fun w => ‖v - w‖ ^ k.γ * f w))
    (hnear : (∫⁻ p, ENNReal.ofReal (slowTerm k f v p) ∂collisionMeasure) ≤
      (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (f z * ‖v - z‖ ^ k.γ)) :
    Integrable (slowTerm k f v) collisionMeasure ∧
    Integrable (slowTerm' k f v) collisionMeasure ∧
    (∫ p, slowTerm k f v p ∂collisionMeasure) + (∫ p, slowTerm' k f v p ∂collisionMeasure) ≤
      ∫ w, ‖v - w‖ ^ k.γ * f w := by
  have hn' : 0 ≤ᵐ[collisionMeasure] slowTerm k f v :=
    ae_of_all _ fun _ => slowPartner_nonneg k hn _ _ _
  have hfn (w : Vel) : 0 ≤ ‖v - w‖ ^ k.γ * f w :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _)
  have hm : Measurable (slowTerm k f v) := by
    unfold slowTerm slowPartner postW
    fun_prop
  have hhalf : (∫⁻ p, ENNReal.ofReal (slowTerm k f v p) ∂collisionMeasure) ≤
      ENNReal.ofReal ((∫ w, ‖v - w‖ ^ k.γ * f w) / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ofReal_integral_eq_lintegral_ofReal hl (ae_of_all _ hfn)]
    simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hnear
  have hi : Integrable (slowTerm k f v) collisionMeasure :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn').mpr
      (lt_of_le_of_lt hhalf ENNReal.ofReal_lt_top)⟩
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  have hs : slowTerm' k f v = slowTerm k f v ∘ (Prod.map id Neg.neg) := by
    ext p
    simp only [slowTerm', slowTerm, Function.comp_apply, Prod.map_fst, Prod.map_snd, id,
      postW, postV, coe_neg_sphere, smul_neg, sub_neg_eq_add]
  rw [hs]
  refine ⟨hi, hp.integrable_comp_of_integrable hi, ?_⟩
  simp only [Function.comp_apply]
  rw [hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg) (slowTerm k f v)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn', ENNReal.ofReal_le_ofReal_iff
    (div_nonneg (integral_nonneg hfn) (by norm_num : (0 : ℝ) ≤ 2))] at hhalf
  linarith

private theorem comparison_gain_pointwise (k : Kernel) (n : ℕ) (hn : 256 ≤ n)
    {f : Vel → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ w, 0 ≤ f w)
    (hA : ∀ w, bracket w ^ (2*n) * f w ≤ A)
    (hB : ∀ w, bracket w ^ degree k * f w ≤ B) (v : Vel) (p : CollisionSpace) :
    bracket v ^ (2*n) * gainTerm k f f v p ≤
      A * (slowTerm k f v p + slowTerm' k f v p) + A * B * farVelocityMajorant n v p.1 := by
  obtain ⟨w, σ⟩ := p
  have hs : ‖σ.val‖ = 1 := by simp
  let z := postW v w σ.val
  let u := postV v w σ.val
  have he : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := collision_energy v w σ.val hs
  have hz := slowPartner_nonneg k hf v w z
  have hu := slowPartner_nonneg k hf v w u
  have hfar := mul_nonneg (mul_nonneg ha hb) (farVelocityMajorant_nonneg n v w)
  change bracket v ^ (2*n) * (‖v - w‖ ^ k.γ * (f u * f z)) ≤
    A * (slowPartner k f v w z + slowPartner k f v w u) + A * B * farVelocityMajorant n v w
  by_cases h₁ : (10 * n : ℝ) * bracket z < bracket v
  · exact (slow_partner_gain k hn hf hA v w σ.val hs h₁).trans
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) ha) hfar)
  by_cases h₂ : (10 * n : ℝ) * bracket u < bracket v
  · have hV : postV v w (-σ.val) = z := by simp [z, postV, postW, sub_eq_add_neg]
    have hW : postW v w (-σ.val) = u := by simp [u, postV, postW]
    have hx := slow_partner_gain k hn hf hA v w (-σ.val) (by rwa [norm_neg]) (by rwa [hW])
    rw [hV, hW, mul_comm (f z)] at hx
    exact hx.trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hz) ha) hfar)
  apply le_add_of_nonneg_of_le (mul_nonneg ha (add_nonneg hz hu))
  rcases le_total (bracket z) (bracket u) with h | h
  · rw [← mul_assoc _ (f u)]
    exact far_gain_pointwise k n hn hf hA hB v w u z he h (le_of_not_gt h₁)
  · rw [mul_comm (f u), ← mul_assoc _ (f z)]
    rw [add_comm] at he
    exact far_gain_pointwise k n hn hf hA hB v w z u he h (le_of_not_gt h₂)

private theorem weighted_gain_of_near (k : Kernel)
    (hnear : ∀ (v : Vel) (f : Vel → ℝ), Continuous f → (∀ w, 0 ≤ f w) →
      (∫⁻ p, ENNReal.ofReal (slowTerm k f v p) ∂collisionMeasure) ≤
        (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (f z * ‖v - z‖ ^ k.γ)) :
    ContinuationGain k := by
  refine ⟨256, fun n hn => ⟨farVelocityConstant n * ∫ w : Vel, 1 / bracket w ^ 4, ?_, ?_⟩⟩
  · exact mul_nonneg (by unfold farVelocityConstant; positivity)
      (integral_nonneg fun _ => by positivity)
  intro f t x v A B ha hb hc hl hg hf hA hB
  obtain ⟨hi, hi', hnear'⟩ := slow_term_integral k v hc hf hl (hnear v (f t x) hc hf)
  have hD : Integrable (fun p : CollisionSpace => farVelocityMajorant n v p.1) collisionMeasure :=
    (show MeasurePreserving Prod.fst collisionMeasure (volume : Measure Vel)
      from measurePreserving_fst (ν := scattering)).integrable_comp_of_integrable (farVelocityMajorant_integrable n v)
  have hp := integral_mono (hg.const_mul (bracket v ^ (2*n)))
    (((hi.add hi').const_mul A).add (hD.const_mul (A * B)))
    (comparison_gain_pointwise k n hn ha hb hf hA hB v)
  simp only [Pi.add_apply] at hp
  have hs : Integrable (fun p => A * (slowTerm k (f t x) v p + slowTerm' k (f t x) v p))
      collisionMeasure := (hi.add hi').const_mul A
  rw [integral_const_mul, integral_add hs (hD.const_mul (A * B)),
    integral_const_mul, integral_const_mul, integral_add hi hi'] at hp
  have he : (∫ p : CollisionSpace, farVelocityMajorant n v p.1 ∂collisionMeasure) =
      farVelocityConstant n * ∫ w : Vel, 1 / bracket w ^ 4 := by
    change (∫ p : CollisionSpace, farVelocityMajorant n v p.1 ∂(volume.prod scattering)) = _
    rw [integral_fun_fst, probReal_univ, one_smul, farVelocityMajorant_integral]
  rw [he] at hp
  refine hp.trans ?_
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left hnear' ha]

/-- The gain estimate for the continuation argument holds for every
kernel of the manuscript. The coefficient of the loss is one. -/
theorem continuation_gain (k : Kernel) : ContinuationGain k :=
  weighted_gain_of_near k fun v _ hf hn => lintegral_near_partner k v hf hn

end BoltzmannBlowup
