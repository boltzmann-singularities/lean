module

public import BoltzmannBlowup.Torus.Global.RescaledConservation
public import BoltzmannBlowup.Torus.Conservation.Entropy

/-!
# The entropy inequality after time two

The entropy inequality persists after time two by the local arguments, as
stated in §5.1 (`sec:global`). Under the hypotheses `LocalRescaledLate`, a
positive gas with `|log L| ≲ V²` that stays positive along every free line has
entropy at most its value at `t₀` (`LocalRescaledLate.entropy_le`). The proof
is that of `slab_entropy` (`Conservation.Entropy`): the chain rule along
characteristics (`localRescaled_chain`, a translate of `entropy_chain`), the
invariance of `𝕋³ × ℝ³` under free transport and the H-theorem for the
constant kernel `entropy_H_theorem`. Integrability in time and phase space
comes from `LocalRescaledLate.energyIntegrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Torus

/-- Translation of a time integral over an interval. -/
private theorem localRescaled_shift_integral (r : ℝ → ℝ) (t₀ a : ℝ) (ha : 0 ≤ a) :
    ∫ σ in Icc 0 a, r (t₀ + σ) = ∫ s in Icc t₀ (t₀ + a), r s := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left, add_zero]

/-- The chain rule for `u log u` along `u(t) = u₀ + ∫_{t₀}^t r`. -/
private theorem localRescaled_chain {u0 t₀ T m : ℝ} {r : ℝ → ℝ} (hT : t₀ ≤ T) (hr : IntegrableOn r (Icc t₀ T))
    (hm : 0 < m) (hpos : ∀ t ∈ Icc t₀ T, m ≤ u0 + ∫ s in Icc t₀ t, r s) :
    (u0 + ∫ s in Icc t₀ T, r s) * Real.log (u0 + ∫ s in Icc t₀ T, r s) - u0 * Real.log u0 =
      ∫ s in Icc t₀ T, (1 + Real.log (u0 + ∫ τ in Icc t₀ s, r τ)) * r s := by
  have hT' : 0 ≤ T - t₀ := by linarith
  have hsh (a : ℝ) (ha : 0 ≤ a) := localRescaled_shift_integral r t₀ a ha
  have hr' : IntegrableOn (fun σ => r (t₀ + σ)) (Icc 0 (T - t₀)) := by
    have h1 : IntervalIntegrable r volume t₀ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr
    have h2 := h1.comp_add_left t₀
    rw [sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT').mp h2
  have hpos' : ∀ σ ∈ Icc 0 (T - t₀), m ≤ u0 + ∫ s in Icc 0 σ, r (t₀ + s) := by
    intro σ hσ
    rw [hsh σ hσ.1]
    exact hpos _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hc := entropy_chain hT' hr' hm hpos'
  have e1 : t₀ + (T - t₀) = T := by ring
  rw [hsh _ hT', e1] at hc
  rw [hc]
  have h3 := localRescaled_shift_integral (fun s => (1 + Real.log (u0 + ∫ τ in Icc t₀ s, r τ)) * r s)
    t₀ (T - t₀) hT'
  rw [e1] at h3
  rw [← h3]
  refine setIntegral_congr_fun measurableSet_Icc fun σ hσ => ?_
  rw [hsh σ hσ.1]

/-- The entropy production density `(1 + log L) Q(L,L)`. -/
@[irreducible] private def localRescaledψ (L : Gas) (s : ℝ) (x v : Vel) : ℝ :=
  (1 + Real.log (L s x v)) * collisionRhs κ L s x v

/-- The weighted collision terms. -/
@[irreducible] private def localRescaledE (L : Gas) (p : ℝ × Vel × Vel) : ℝ :=
  bracket p.2.2 ^ 2 * (gain κ L L p.1 p.2.1 p.2.2 + L p.1 p.2.1 p.2.2 * loss κ L p.1 p.2.1 p.2.2)

private theorem localEntropy_bracket_sq_one (v : Vel) : 1 ≤ bracket v ^ 2 := by
  rw [bracket_sq]; nlinarith [sq_nonneg ‖v‖]

private theorem localEntropy_slice_periodic {L : Gas} (hper : Periodic L) (s : ℝ) (x : Vel)
    (k : Lattice) : L s (x + lat k) = L s x :=
  funext fun w => hper s x w k

private theorem localEntropy_ψ_measurable {L : Gas} (hb : BorelGas L) :
    Measurable (fun p : ℝ × Vel × Vel => localRescaledψ L p.1 p.2.1 p.2.2) := by
  unfold localRescaledψ collisionRhs
  exact (measurable_const.add hb.log).mul
    ((gain_measurable κ hb hb).sub (hb.mul (loss_measurable κ hb)))

private theorem localEntropy_ψ_periodic {L : Gas} (hper : Periodic L) (s : ℝ) (x v : Vel)
    (k : Lattice) : localRescaledψ L s (x + lat k) v = localRescaledψ L s x v := by
  simp only [localRescaledψ, collisionRhs, gain, loss, localEntropy_slice_periodic hper]

private theorem localEntropy_E_measurable {L : Gas} (hb : BorelGas L) : Measurable (localRescaledE L) := by
  unfold localRescaledE
  refine Measurable.mul ?_ ((gain_measurable κ hb hb).add (hb.mul (loss_measurable κ hb)))
  unfold bracket
  fun_prop

private theorem localEntropy_E_periodic {L : Gas} (hper : Periodic L) (s : ℝ) (x v : Vel)
    (k : Lattice) : localRescaledE L (s, x + lat k, v) = localRescaledE L (s, x, v) := by
  simp only [localRescaledE, gain, loss, localEntropy_slice_periodic hper]

private theorem localEntropy_ψ_bound {L : Gas} {s C : ℝ} (hf0 : ∀ x u, 0 ≤ L s x u)
    (hlog : ∀ x v, |Real.log (L s x v)| ≤ C * bracket v ^ 2) (x v : Vel) :
    ‖localRescaledψ L s x v‖ ≤ (1 + C) * localRescaledE L (s, x, v) := by
  have hg := gain_nonneg κ v (hf0 x) (hf0 x)
  have hl : 0 ≤ loss κ L s x v := by
    rw [loss_kappa]; exact integral_nonneg (hf0 x)
  have hfl := mul_nonneg (hf0 x v) hl
  have hlv := hlog x v
  have hV : 1 ≤ bracket v ^ 2 := localEntropy_bracket_sq_one v
  have hC : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg (Real.log (L s x v))]
  have h1 : |1 + Real.log (L s x v)| ≤ (1 + C) * bracket v ^ 2 := by
    have := abs_add_le 1 (Real.log (L s x v))
    rw [abs_one] at this
    nlinarith
  have h2 : |collisionRhs κ L s x v| ≤ gain κ L L s x v + L s x v * loss κ L s x v := by
    unfold collisionRhs
    rw [abs_le]; constructor <;> linarith
  rw [Real.norm_eq_abs, localRescaledψ, abs_mul]
  calc _ ≤ (1 + C) * bracket v ^ 2 * (gain κ L L s x v + L s x v * loss κ L s x v) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by simp only [localRescaledE]; ring

namespace LocalRescaledLate

variable {L : Gas} {t₀ T c : ℝ}

/-- The entropy after time two does not exceed its value at `t₀`. -/
theorem entropy_le (hL : LocalRescaledLate L t₀ T c) {C : ℝ}
    (hlog : ∀ t ∈ Icc t₀ T, ∀ x v, 0 < L t x v ∧ |Real.log (L t x v)| ≤ C * bracket v ^ 2)
    (hlow : ∀ z : Vel × Vel, ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc t₀ T, m ≤ L s (z.1 + s • z.2) z.2)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∫ z, L t z.1 z.2 * Real.log (L t z.1 z.2) ∂phase ≤
      ∫ z, L t₀ z.1 z.2 * Real.log (L t₀ z.1 z.2) ∂phase := by
  have hb := hL.borel
  have hper := hL.periodic
  have ht₀ : t₀ ∈ Icc t₀ T := ⟨le_rfl, hL.hT⟩
  have hE' : Integrable (localRescaledE L) ((volume.restrict (Icc t₀ T)).prod phase) := by
    unfold localRescaledE; exact hL.energyIntegrable
  have hV : ∀ s ∈ Icc t₀ T,
      Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * L s z.1 z.2) phase := fun s hs =>
    (hL.conserve conservation_invariant_sq (fun v => by nlinarith [sq_nonneg (bracket v)]) hs).1
  have hfm (s : ℝ) : Measurable (fun z : Vel × Vel => L s z.1 z.2) :=
    hb.comp (measurable_const.prodMk measurable_id)
  have hent (s : ℝ) (hs : s ∈ Icc t₀ T) : Integrable
      (fun z : Vel × Vel => L s z.1 z.2 * Real.log (L s z.1 z.2)) phase := by
    refine ((hV s hs).const_mul C).mono' ((hfm s).mul (hfm s).log).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    obtain ⟨hp, hl⟩ := hlog s hs z.1 z.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    calc L s z.1 z.2 * |Real.log (L s z.1 z.2)| ≤
          L s z.1 z.2 * (C * bracket z.2 ^ 2) := mul_le_mul_of_nonneg_left hl hp.le
      _ = C * (bracket z.2 ^ 2 * L s z.1 z.2) := by ring
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc le_rfl ht.2
  -- the chain rule on each characteristic
  have hline (z : Vel × Vel) :
      L t (z.1 + t • z.2) z.2 * Real.log (L t (z.1 + t • z.2) z.2) -
        L t₀ (z.1 + t₀ • z.2) z.2 * Real.log (L t₀ (z.1 + t₀ • z.2) z.2) =
      ∫ s in Icc t₀ t, localRescaledψ L s (z.1 + s • z.2) z.2 := by
    have ML := hL.lines z
    have hr : IntegrableOn (fun s => collisionRhs κ L s (z.1 + s • z.2) z.2) (Icc t₀ t) :=
      (ML.gain_time.sub ML.loss_time).mono_set hsub
    have heq (s : ℝ) (hs : s ∈ Icc t₀ t) : L s (z.1 + s • z.2) z.2 =
        L t₀ (z.1 + t₀ • z.2) z.2 + ∫ τ in Icc t₀ s, collisionRhs κ L τ (z.1 + τ • z.2) z.2 :=
      ML.equation s (hsub hs)
    obtain ⟨m, hm, hmz⟩ := hlow z
    have hpos : ∀ s ∈ Icc t₀ t, m ≤
        L t₀ (z.1 + t₀ • z.2) z.2 + ∫ τ in Icc t₀ s, collisionRhs κ L τ (z.1 + τ • z.2) z.2 := by
      intro s hs
      rw [← heq s hs]
      exact hmz s (hsub hs)
    have hc := localRescaled_chain ht.1 hr hm hpos
    rw [← heq t ⟨ht.1, le_rfl⟩] at hc
    rw [hc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [localRescaledψ]
    rw [← heq s hs]
  -- integration over phase space
  have hφm (s : ℝ) : Measurable (fun z : Vel × Vel =>
      L s z.1 z.2 * Real.log (L s z.1 z.2)) := (hfm s).mul (hfm s).log
  have hφper (s : ℝ) : ∀ x v (k : Lattice), (fun z : Vel × Vel =>
      L s z.1 z.2 * Real.log (L s z.1 z.2)) (x + lat k, v) =
      (fun z : Vel × Vel => L s z.1 z.2 * Real.log (L s z.1 z.2)) (x, v) :=
    fun x v k => by simp only [hper s x v k]
  have hFz := (entropy_shear_integrable t (hφm t) (hφper t)).mpr (hent t ht)
  have hF0 := (entropy_shear_integrable t₀ (hφm t₀) (hφper t₀)).mpr (hent t₀ ht₀)
  have hdiff : ∫ z, L t z.1 z.2 * Real.log (L t z.1 z.2) ∂phase -
      ∫ z, L t₀ z.1 z.2 * Real.log (L t₀ z.1 z.2) ∂phase =
      ∫ z, (∫ s in Icc t₀ t, localRescaledψ L s (z.1 + s • z.2) z.2) ∂phase := by
    rw [← entropy_shear_integral t (hφm t) (hφper t), ← entropy_shear_integral t₀ (hφm t₀) (hφper t₀),
      ← integral_sub hFz hF0]
    exact integral_congr_ae (ae_of_all _ hline)
  suffices hI : ∫ z, (∫ s in Icc t₀ t, localRescaledψ L s (z.1 + s • z.2) z.2) ∂phase ≤ 0 by linarith
  -- integrability in time and phase
  let μ2 : Measure (ℝ × Vel × Vel) := (volume.restrict (Icc t₀ T)).prod phase
  let μt : Measure (ℝ × Vel × Vel) := (volume.restrict (Icc t₀ t)).prod phase
  have hsh : Measurable (fun p : ℝ × Vel × Vel => (p.1, p.2.1 + p.1 • p.2.2, p.2.2)) := by
    fun_prop
  let Esh : ℝ × Vel × Vel → ℝ := fun p => localRescaledE L (p.1, p.2.1 + p.1 • p.2.2, p.2.2)
  have hEshm : Measurable Esh := (localEntropy_E_measurable hb).comp hsh
  have hEsh : Integrable Esh μ2 := by
    refine ⟨hEshm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∫⁻ p, ‖Esh p‖ₑ ∂μ2 = ∫⁻ p, ‖localRescaledE L p‖ₑ ∂μ2 := by
      rw [lintegral_prod _ hEshm.eNorm.aemeasurable,
        lintegral_prod _ (localEntropy_E_measurable hb).eNorm.aemeasurable]
      refine lintegral_congr fun s => ?_
      exact entropy_shear_lintegral s (g := fun z => ‖localRescaledE L (s, z)‖ₑ)
        ((localEntropy_E_measurable hb).comp (measurable_const.prodMk measurable_id)).eNorm
        (fun x v k => by simp only [localEntropy_E_periodic hper])
    rw [this]
    exact hE'.2
  have hμ : μt ≤ μ2 := Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl
  let Ψ : ℝ × Vel × Vel → ℝ := fun p => localRescaledψ L p.1 (p.2.1 + p.1 • p.2.2) p.2.2
  have hΨm : Measurable Ψ := (localEntropy_ψ_measurable hb).comp hsh
  have hμt : μt = ((volume : Measure ℝ).prod phase).restrict (Icc t₀ t ×ˢ univ) := by
    simp only [μt]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hΨ : Integrable Ψ μt := by
    refine ((hEsh.mono_measure hμ).const_mul (1 + C)).mono' hΨm.aestronglyMeasurable ?_
    rw [hμt]
    exact ae_restrict_of_forall_mem (measurableSet_Icc.prod MeasurableSet.univ) fun p hp =>
      localEntropy_ψ_bound (fun x u => (hlog _ (hsub hp.1) x u).1.le)
        (fun x v => (hlog _ (hsub hp.1) x v).2) _ _
  have hswap : ∫ z, (∫ s in Icc t₀ t, localRescaledψ L s (z.1 + s • z.2) z.2) ∂phase =
      ∫ s in Icc t₀ t, ∫ z, Ψ (s, z) ∂phase := by
    rw [← integral_prod _ hΨ]
    exact (integral_prod_symm _ hΨ).symm
  rw [hswap]
  refine integral_nonpos_of_ae ?_
  have hEs := ae_restrict_of_ae_restrict_of_subset hsub hE'.prod_right_ae
  filter_upwards [hEs, ae_restrict_mem measurableSet_Icc] with s hEs hs
  have hs2 := hsub hs
  have hψs : Measurable (fun z : Vel × Vel => localRescaledψ L s z.1 z.2) :=
    (localEntropy_ψ_measurable hb).comp (measurable_const.prodMk measurable_id)
  change ∫ z, localRescaledψ L s (z.1 + s • z.2) z.2 ∂phase ≤ 0
  rw [entropy_shear_integral s (g := fun z : Vel × Vel => localRescaledψ L s z.1 z.2) hψs
    (fun x v k => localEntropy_ψ_periodic hper s x v k)]
  have hψint : Integrable (fun z : Vel × Vel => localRescaledψ L s z.1 z.2) phase :=
    (hEs.const_mul (1 + C)).mono' hψs.aestronglyMeasurable
      (ae_of_all _ fun z => localEntropy_ψ_bound (fun x u => (hlog s hs2 x u).1.le)
        (fun x v => (hlog s hs2 x v).2) z.1 z.2)
  rw [integral_prod _ hψint]
  refine integral_nonpos_of_ae ?_
  filter_upwards [(hV s hs2).prod_right_ae] with x hx
  have hH := entropy_H_theorem (h := L s x) (C := C)
    (hb.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun v => (hlog s hs2 x v).1) (fun v => (hlog s hs2 x v).2) hx
  have hfun : (fun v => localRescaledψ L s x v) = fun v => (1 + Real.log (L s x v)) *
      ((∫ z, L s x (postV v z.1 z.2.val) * L s x (postW v z.1 z.2.val)
        ∂collisionMeasure) - L s x v * ∫ w, L s x w) := by
    funext v
    simp only [localRescaledψ, collisionRhs, gain, gainTerm_kappa, loss_kappa]
  change ∫ v, localRescaledψ L s x v ≤ 0
  rw [hfun]
  exact hH

end LocalRescaledLate

end BoltzmannBlowup.Torus
