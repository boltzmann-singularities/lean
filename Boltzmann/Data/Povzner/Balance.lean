module

public import Boltzmann.Data.Povzner.Mode
public import Boltzmann.Data.Distribution

/-!
# Balance law for a bounded transported observable

We test the characteristic identity of §5 with a bounded observable transported by
free flight. Absolute integrability suffices to identify the phase moment with a
primitive of the scalar weak collision rate. This step needs no differentiability
at t = 1.

Theorems `balance_of_characteristic` and `Balance.of_tendsto` give the balance
used for `eq:mom` (5.1), first for bounded weights and then by convergence.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Set Filter

/-- An exact balance on the slab with integrable scalar source. -/
structure Balance (M q : ℝ → ℝ) : Prop where
  /-- Absolute integrability in time. -/
  integrable : IntervalIntegrable q volume 0 2
  /-- Integrated equation from the initial time. -/
  eq : ∀ t ∈ Icc (0 : ℝ) 2, M t = M 0 + ∫ a in (0 : ℝ)..t, q a

/-- For a bounded transported test, any rate agreeing with the tested
collision source on its integrable slices gives an exact balance. -/
theorem balance_of_characteristic {f Q ψ : Gas} {q : ℝ → ℝ} {B : ℝ}
    (hid : CharacteristicIdentity f Q)
    (hQ : IntegrableOn (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2) openSlab)
    (hψ : Measurable (Function.uncurry (ψ 0))) (hB : ∀ x v, |ψ 0 x v| ≤ B)
    (hline : ∀ t x v, ψ t (x + t • v) v = ψ 0 x v)
    (hi : Integrable (fun z : Vel × Vel => ψ 0 z.1 z.2 * f 0 z.1 z.2))
    (hrate : ∀ t ∈ Ioo (0 : ℝ) 2,
      Integrable (fun z : Vel × Vel => ψ t z.1 z.2 * Q t z.1 z.2) → pairing (Q t) (ψ t) = q t) :
    Balance (fun t => pairing (f t) (ψ t)) q := by
  let G := fun (a : ℝ) (z : Vel × Vel) => ψ 0 z.1 z.2 * Q a (z.1 + a • z.2) z.2
  have hG : Integrable (Function.uncurry G) ((volume.restrict (Ioo (0 : ℝ) 2)).prod volume) := by
    apply (measurePreserving_slabFlight.integrable_comp_of_integrable hQ.integrable).bdd_mul
      (hψ.comp measurable_snd).aestronglyMeasurable
    exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hB z.2.1 z.2.2)
  have he : (fun a => ∫ z, G a z) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG.prod_right_ae] with a ha hi'
    let F := fun z : Vel × Vel => ψ a z.1 z.2 * Q a z.1 z.2
    have heq : G a = fun z : Vel × Vel => F (z.1 + a • z.2, z.2) := by
      funext z
      simp only [G, F, hline]
    have hi'' : Integrable F := by
      apply (integrable_flight_shear_iff a F).mp
      rw [← heq]
      exact hi'
    rw [heq, integral_flight_shear]
    exact hrate a ha hi''
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (hG.integral_prod_left.congr he)
  intro t ht
  have hs : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) 2 := Ioo_subset_Ioo_right ht.2
  have hGt := hG.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume hs) le_rfl)
  have hq : (∫ a in (0 : ℝ)..t, q a) = ∫ z, ∫ a in Ioo (0 : ℝ) t, G a z := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs he.symm)).trans
      (integral_integral_swap hGt)
  rw [hq]
  unfold pairing
  rw [← integral_flight_shear t]
  refine Eq.trans ?_ (integral_add hi hGt.integral_prod_right)
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Function.uncurry, G]
  rw [hid _ _ _ ht, hline, mul_add, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_const_mul]


open scoped Topology

/-- Dominated convergence in the scalar balance law. Used to remove the
test cutoff while the regularisation of the kernel is still fixed. -/
theorem Balance.of_tendsto {M q : ℝ → ℝ} {Mₙ qₙ : ℕ → ℝ → ℝ} {C : ℝ}
    (hb : ∀ n, Balance (Mₙ n) (qₙ n))
    (hc : ∀ n t, t ∈ Icc (0 : ℝ) 2 → |qₙ n t| ≤ C)
    (hM : ∀ t ∈ Icc (0 : ℝ) 2, Tendsto (fun n => Mₙ n t) atTop (𝓝 (M t)))
    (hq : ∀ t ∈ Icc (0 : ℝ) 2, Tendsto (fun n => qₙ n t) atTop (𝓝 (q t))) :
    Balance M q := by
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := left_mem_Icc.mpr h02
  have him (n : ℕ) : IntegrableOn (qₙ n) (Ioo (0 : ℝ) 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h02).mp (hb n).integrable
  have hiC : IntegrableOn (fun _ => C) (Ioo (0 : ℝ) 2) :=
    integrableOn_const ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have htend : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2),
      Tendsto (fun n => qₙ n t) atTop (𝓝 (q t)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hq t (Ioo_subset_Icc_self ht)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h02).mpr
    refine hiC.integrable.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (him n).aestronglyMeasurable) htend) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hq t (Ioo_subset_Icc_self ht)).abs
      (Eventually.of_forall fun n => hc n t (Ioo_subset_Icc_self ht))
  intro t ht
  have hs : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) 2 := Ioo_subset_Ioo_right ht.2
  have hi : Tendsto (fun n => ∫ a in (0 : ℝ)..t, qₙ n a) atTop
      (𝓝 (∫ a in (0 : ℝ)..t, q a)) := by
    simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((him n).mono_set hs).aestronglyMeasurable) (hiC.mono_set hs)
      (fun n => ?_) (ae_restrict_of_ae_restrict_of_subset hs htend)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact (Real.norm_eq_abs _).trans_le (hc n a (Ioo_subset_Icc_self (hs ha)))
  exact tendsto_nhds_unique (hM t ht) (((hM 0 h0).add hi).congr'
    (Eventually.of_forall fun n => ((hb n).eq t ht).symm))

end Boltzmann.Povzner
