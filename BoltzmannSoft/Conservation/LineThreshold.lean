module

public import BoltzmannSoft.Conservation.Obstruction
public import BoltzmannSoft.Mild.Profiles
public import BoltzmannSoft.Characteristics.Envelope

/-!
# Sharp threshold for the infinite-time line estimate

For (2.1), `eq:line`, the admissible global range γ > −2 is sharp.
The lower bound in the large-times remark already prevents the loss
of the transported envelope on the stationary line from being
integrable at infinity when γ ≤ −2.

Main declarations `envelope_loss_not_integrable` and
`envelope_line_estimate_Ici_iff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft

/-- On the stationary characteristic the partner ball estimate in the
large-times remark applies to the transported envelope as well as to
the evolved gas. -/
theorem envelope_loss_large_time_lower (k : Kernel) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 2 ≤ t →
      a * t ^ (-3 - k.γ) ≤ loss k (envelope k) t 0 0 := by
  obtain ⟨a,ha,h⟩ := loss_large_time_lower k
  refine ⟨a,ha,?_⟩
  intro t ht
  have hi := (envelope_ball k).loss_integrable (t := t) (by linarith) 0 0
  have h₀ : ‖(0 : Vel)‖ ≤ 1 := by simp
  have he := h (d := 1) (C := 0) (f := envelope k) zero_lt_one h₀ h₀ ht
  simp only [smul_zero,add_zero,mul_one,neg_zero,Real.exp_zero,one_mul] at he
  exact he hi (ae_of_all _ fun w => by
    simpa only [free,one_mul] using free_le_envelope k zero_le_one t 0 w)

private theorem nonintegrable_of_envelope_loss {k : Kernel} (hγ : k.γ ≤ -2)
    {F : ℝ → ℝ} (hb : ∀ s, loss k (envelope k) s 0 0 ≤ F s) :
    ¬ IntegrableOn F (Ici 0) := by
  intro hi
  have sub : Ioi (2 : ℝ) ⊆ Ici 0 := fun _ h => zero_le_two.trans (le_of_lt h)
  obtain ⟨a,ha,h⟩ := envelope_loss_large_time_lower k
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -3 - k.γ) (by linarith)
    (((hi.mono_set sub).integrable.const_mul a⁻¹).mono' (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub hs) _)]
  exact (le_inv_mul_iff₀ ha).mpr ((h s (le_of_lt hs)).trans (hb s))

/-- Below and at the threshold the loss term alone prevents a finite
global line estimate, even at x = v = 0. -/
theorem envelope_loss_not_integrable {k : Kernel} (hγ : k.γ ≤ -2) :
    ¬ IntegrableOn (fun s => loss k (envelope k) s 0 0) (Ici (0 : ℝ)) :=
  nonintegrable_of_envelope_loss hγ (fun _ => le_rfl)

/-- Sharp criterion for the global version of (2.1) at each admissible
decay exponent κ. The condition p > 1 is equivalent to γ > −2. -/
theorem envelope_line_estimate_Ici_iff (k : Kernel) {κ : ℝ}
    (hκ : 0 < κ) (hu : κ < min 1 (degree k)) :
    (∃ C : ℝ, ∀ t : ℝ, ∀ x v : Vel,
      IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
        gain k (envelope k) (envelope k) s (flight t s x v) v /
          envelope k s (flight t s x v) v) (Ici (0 : ℝ)) ∧
      (∫ s in Ici (0 : ℝ), loss k (envelope k) s (flight t s x v) v +
        gain k (envelope k) (envelope k) s (flight t s x v) v /
          envelope k s (flight t s x v) v) ≤ C * bracket v ^ (-κ)) ↔ 1 < degree k := by
  constructor
  · rintro ⟨_,h⟩
    by_contra hp
    have hγ : k.γ ≤ -2 := by unfold degree at hp; linarith
    refine nonintegrable_of_envelope_loss hγ ?_ (h 0 0 0).1
    intro s
    simp only [flight,smul_zero,sub_zero]
    exact le_add_of_nonneg_right (div_nonneg ((envelope_ball k).gain_nonneg ..)
      (envelope_pos ..).le)
  · intro hp
    have hγ : -2 < k.γ := by unfold degree at hp; linarith
    exact ⟨2 * lineBound k.γ k.T κ, fun t x v => envelope_line_integral_Ici k t x v hγ hκ hu⟩

end BoltzmannSoft
