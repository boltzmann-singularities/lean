module

public import BoltzmannBlowup.Characteristics.Outgoing
public import BoltzmannBlowup.Collision.Operator

/-!
# The instantaneous gain estimate in (2.2)

Use just the cubic angular bound for this estimate. If V and U are the
incoming brackets, then S ≥ U²/2, √Δ ≥ U and the speed factor is at most
2VU. This leaves the integrable tail U⁻⁴ in the partner velocity, uniformly
for bounded incoming velocities and all hard potentials in the paper.

§2.2, `eq:line` (2.2). Main declarations `fourth_tail_integrable`, `static_gain_all` and
`envelope_gain_instant`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric

namespace BoltzmannBlowup

private theorem bracket_one (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem speed_pair (k : Kernel) (v w : Vel) :
    ‖v - w‖ ^ k.γ ≤ 2 * bracket v * bracket w := by
  have hv := bracket_one v
  have hw := bracket_one w
  have hx : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hy : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hz := (norm_sub_le v w).trans (add_le_add hx hy)
  have h : 1 ≤ bracket v + bracket w := by linarith only [hv, hw]
  calc
    _ ≤ (bracket v + bracket w) ^ k.γ := Real.rpow_le_rpow (norm_nonneg _) hz k.nonneg
    _ ≤ (bracket v + bracket w) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h k.le_one
    _ ≤ _ := by
      rw [Real.rpow_one]
      linarith only [le_mul_of_one_le_left (zero_le_one.trans hw) hv,
        le_mul_of_one_le_right (zero_le_one.trans hv) hw]

private theorem instantaneous_algebra {V U S D : ℝ} (hv : 0 < V) (hu : 0 < U)
    (hs : U ^ 2 ≤ 2 * S) (hd : U ≤ D) :
    2 * V * U * ((3 / 2) / (S ^ 2 * D)) ≤ 12 * V * (1 / U ^ 4) := by
  have hS : 0 < S := by linarith only [hs, sq_pos_of_pos hu]
  have hD := hu.trans_le hd
  have h := mul_le_mul (pow_le_pow_left₀ (sq_nonneg U) hs 2) hd hu.le (sq_nonneg _)
  rw [← mul_div_assoc, ← mul_div_assoc (12 * V), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hv.le]

private theorem instant_partner (k : Kernel) (v w : Vel) :
    Integrable (fun σ => gainTerm k (profile k) (profile k) v (w, σ)) scattering ∧
      (∫ σ, gainTerm k (profile k) (profile k) v (w, σ) ∂scattering) ≤
        12 * bracket v * (1 / bracket w ^ 4) := by
  have hv := zero_lt_one.trans_le (bracket_one v)
  have hw := zero_lt_one.trans_le (bracket_one w)
  obtain ⟨hi, hb⟩ := outgoing_three v w
  have hdom (σ : sphere (0 : Vel) 1) :
      gainTerm k (profile k) (profile k) v (w, σ) ≤
        2 * bracket v * bracket w * (1 / outgoingQ v w σ) ^ 3 := by
    let x := postV v w σ.val
    let y := postW v w σ.val
    have h := mul_le_mul (profile_le_cubic k x) (profile_le_cubic k y)
      (profile_pos k y).le ((profile_pos k x).le.trans (profile_le_cubic k x))
    refine (mul_le_mul (speed_pair k v w) h
      (mul_nonneg (profile_pos k x).le (profile_pos k y).le) (by positivity)).trans (le_of_eq ?_)
    unfold x y
    rw [outgoingQ, div_pow, one_pow, mul_pow, one_div_mul_one_div]
  have hm : Measurable (fun σ => gainTerm k (profile k) (profile k) v (w, σ)) := by
    unfold gainTerm profile bracket postV postW
    fun_prop
  have hmaj := hi.const_mul (2 * bracket v * bracket w)
  have hg : Integrable (fun σ => gainTerm k (profile k) (profile k) v (w, σ)) scattering := by
    refine hmaj.mono' hm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    have hn : 0 ≤ gainTerm k (profile k) (profile k) v (w, σ) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (profile_pos k _).le (profile_pos k _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hdom σ
  refine ⟨hg, (integral_mono hg hmaj hdom).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * bracket v * bracket w)).trans
    (instantaneous_algebra hv hw ?_ ?_)
  · linarith only [sq_nonneg (bracket v)]
  · apply Real.le_sqrt_of_sq_le
    rw [bracket_sq, bracket_sq]
    linarith only [sq_nonneg ‖v‖, sq_nonneg (inner ℝ v w)]

/-- Integrability of the remaining partner majorant. -/
theorem fourth_tail_integrable : Integrable (fun w : Vel => 1 / bracket w ^ 4) := by
  have hi : Integrable (fun w : Vel => (1 + ‖w‖ ^ 2) ^ ((-4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (r := 4) (by norm_num [Vel])
  refine hi.congr (ae_of_all _ fun w => ?_)
  change (1 + ‖w‖ ^ 2) ^ ((-4 : ℝ) / 2) = 1 / Real.sqrt (1 + ‖w‖ ^ 2) ^ 4
  rw [Real.rpow_div_two_eq_sqrt _ (show 0 ≤ 1 + ‖w‖ ^ 2 by positivity),
    Real.rpow_neg (Real.sqrt_nonneg (1 + ‖w‖ ^ 2)), Real.rpow_ofNat, one_div]

/-- The static gain on B at arbitrary incoming velocity, uniformly in γ. -/
theorem static_gain_all (k : Kernel) (v : Vel) :
    Integrable (gainTerm k (profile k) (profile k) v) collisionMeasure ∧
      (∫ z, gainTerm k (profile k) (profile k) v z ∂collisionMeasure) ≤
        12 * bracket v * ∫ w : Vel, 1 / bracket w ^ 4 := by
  let F := gainTerm k (profile k) (profile k) v
  have hm : Measurable F := by
    unfold F gainTerm profile bracket postV postW
    fun_prop
  have hm' : AEStronglyMeasurable F ((volume : Measure Vel).prod scattering) :=
    hm.aestronglyMeasurable
  have hn (z : CollisionSpace) : ‖F z‖ = F z := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (profile_pos k _).le (profile_pos k _).le))
  have hmaj := fourth_tail_integrable.const_mul (12 * bracket v)
  have hi : Integrable (fun w => ∫ σ, F (w, σ) ∂scattering) := by
    refine hmaj.mono' hm'.integral_prod_right' (ae_of_all _ fun w => ?_)
    have hp : 0 ≤ ∫ σ, F (w, σ) ∂scattering :=
      integral_nonneg fun σ => (norm_nonneg (F (w, σ))).trans (hn (w, σ)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact (instant_partner k v w).2
  have h : Integrable F ((volume : Measure Vel).prod scattering) := by
    refine (integrable_prod_iff hm').mpr
      ⟨ae_of_all _ fun w => (instant_partner k v w).1, ?_⟩
    simpa only [hn] using hi
  refine ⟨h, ?_⟩
  change (∫ z, F z ∂(volume : Measure Vel).prod scattering) ≤ _
  rw [integral_prod F h, ← integral_const_mul]
  exact integral_mono hi hmaj (fun w => (instant_partner k v w).2)

/-- Upper bound for the instantaneous gain on the envelope of (2.2).
No restriction on the position or time is needed. -/
theorem envelope_gain_instant (k : Kernel) (t : ℝ) (x v : Vel) :
    Integrable (gainTerm k (envelope k t x) (envelope k t x) v) collisionMeasure ∧
      gain k (envelope k) (envelope k) t x v ≤
        12 * bracket v * ∫ w : Vel, 1 / bracket w ^ 4 := by
  have hp (u : Vel) : 0 ≤ envelope k t x u := mul_nonneg (profile_pos k _).le (Real.exp_pos _).le
  have hu (u : Vel) : envelope k t x u ≤ profile k u :=
    mul_le_of_le_one_right (profile_pos k _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  let F := gainTerm k (envelope k t x) (envelope k t x) v
  have hm : Measurable F := by
    unfold F gainTerm envelope profile bracket focusY postV postW
    fun_prop
  have hdom (z : CollisionSpace) : F z ≤ gainTerm k (profile k) (profile k) v z :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hu _) (hu _) (hp _) (profile_pos k _).le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hi, hb⟩ := static_gain_all k v
  have h : Integrable F collisionMeasure := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hn : 0 ≤ F z :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hp _) (hp _))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hdom z
  exact ⟨h, (integral_mono h hi hdom).trans hb⟩

end BoltzmannBlowup
