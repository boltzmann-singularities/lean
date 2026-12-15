module

public import BoltzmannBlowup.Torus.Conservation.Energy
public import BoltzmannBlowup.Torus.Conservation.ShearContinuity

/-!
# Conservation for the slab solution

The first paragraph of §2.5 ("Conservation and uniqueness" in `sec:core`).
For small amplitude the slab solution `slabSol d` has finite kinetic energy
on `[0,2]`, both collision terms are integrable against `V²` in time and
phase space, mass, momentum and energy are conserved on `[0,2]` (through the
focusing time `t = 1`), and `t ↦ f(t)` is continuous in `L¹(V² dx dv)`, as
claimed in `theo:main`.

The energy bound is `conservation_sol_energy` (the `A_n` argument of the paper
with the energies `sup_t ∬ V² fⁿ(t)` of the iterates). Conservation integrates
the mild equation along characteristics over phase space, using the free shear
on the torus and the collision invariants `1`, `V²`, `V² + vᵢ`. Continuity
uses dominated convergence along characteristics and the strong continuity
of the free shear in `L¹`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace BoltzmannBlowup.Torus

/-- The kinetic energy weight times both collision terms is integrable in time and phase. -/
def EnergyIntegrable (f : Gas) (T : ℝ) : Prop :=
  Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
    (gain κ f f p.1 p.2.1 p.2.2 + f p.1 p.2.1 p.2.2 * loss κ f p.1 p.2.1 p.2.2))
    ((volume.restrict (Icc 0 T)).prod phase)

private theorem conservation_ae_ne_one' : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
  simp [ae_iff]

private theorem conservation_integrable_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hm : Measurable h) (hn : ∀ a, 0 ≤ h a)
    (hb : ∫⁻ a, ENNReal.ofReal (h a) ∂μ < ⊤) : Integrable h μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ a, ‖h a‖ₑ ∂μ < ⊤
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn _)]
  exact hb

private theorem conservation_V_measurable : Measurable fun v : Vel => bracket v ^ 2 :=
  conservation_invariant_sq.measurable

section Sol

variable {d : ℝ}

private theorem conservation_sol_ball (hd : 0 < d) (hds : d ≤ ε₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    ∀ y w, 0 ≤ slabSol d s y w ∧ slabSol d s y w ≤ 2 * d * W s y w := fun y w =>
  ⟨((slabSol_spec hd hds).2.2.2.2 s hs y w).1, ((slabSol_spec hd hds).2.2.2.2 s hs y w).2.1⟩

private theorem conservation_sol_borel (hd : 0 < d) (hds : d ≤ ε₁) : BorelGas (slabSol d) :=
  (slabSol_spec hd hds).1

private theorem conservation_sol_periodic (hd : 0 < d) (hds : d ≤ ε₁) : Periodic (slabSol d) :=
  (slabSol_spec hd hds).2.2.2.1

private theorem conservation_gain_borel (hd : 0 < d) (hds : d ≤ ε₁) :
    BorelGas (gain κ (slabSol d) (slabSol d)) :=
  BoltzmannBlowup.gain_measurable κ (conservation_sol_borel hd hds) (conservation_sol_borel hd hds)

private theorem conservation_lossTerm_borel (hd : 0 < d) (hds : d ≤ ε₁) :
    BorelGas (fun s x v => slabSol d s x v * loss κ (slabSol d) s x v) :=
  (conservation_sol_borel hd hds).mul (loss_measurable κ (conservation_sol_borel hd hds))

private theorem conservation_gain_nonneg (hd : 0 < d) (hds : d ≤ ε₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (x v : Vel) : 0 ≤ gain κ (slabSol d) (slabSol d) s x v :=
  gain_nonneg κ v (fun w => (conservation_sol_ball hd hds hs x w).1) (fun w => (conservation_sol_ball hd hds hs x w).1)

private theorem conservation_lossTerm_nonneg (hd : 0 < d) (hds : d ≤ ε₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (x v : Vel) : 0 ≤ slabSol d s x v * loss κ (slabSol d) s x v :=
  mul_nonneg (conservation_sol_ball hd hds hs x v).1 (conservation_slice_loss_nonneg (conservation_sol_ball hd hds hs) x v)

/-- Integrated in time, the weighted gain equals the weighted loss. -/
private theorem conservation_sol_balance_time (hd : 0 < d) (hds : d ≤ ε₁) {φ : Vel → ℝ}
    (hφ : ConservationInvariant φ) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 2) :
    ∫⁻ u in Icc 0 T, ∫⁻ z, ENNReal.ofReal (φ z.2 * gain κ (slabSol d) (slabSol d) u z.1 z.2)
      ∂phase =
    ∫⁻ u in Icc 0 T, ∫⁻ z, ENNReal.ofReal (φ z.2 *
      (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae conservation_ae_ne_one'] with u hu hu1
  have hu2 : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1, hu.2.trans hT.2⟩
  exact conservation_phase_balance hφ (conservation_sol_borel hd hds) hd.le hu2 hu1 (conservation_sol_ball hd hds hu2)

/-- The weighted loss is finite in time and phase space. -/
private theorem conservation_sol_loss_lt_top (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1) :
    ∫⁻ u in Icc 0 2, ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
      (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase < ⊤ := by
  calc _ ≤ ∫⁻ u in Icc 0 2, ENNReal.ofReal (2 * d * conservationCd * K u) * (2 * conservationE0 d) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae conservation_ae_ne_one']
          with u hu hu1
        refine (conservation_phase_loss_le (φ := fun v => bracket v ^ 2) (fun v => sq_nonneg _) hd.le hu hu1
          (conservation_sol_ball hd hds hu)).trans ?_
        gcongr
        exact conservation_sol_energy hd hds hsm hu
    _ = (∫⁻ u in Icc 0 2, ENNReal.ofReal (2 * d * conservationCd * K u)) * (2 * conservationE0 d) :=
        lintegral_mul_const (f := fun u => ENNReal.ofReal (2 * d * conservationCd * K u)) _
          ((show Measurable K by unfold K; fun_prop).const_mul _).ennreal_ofReal
    _ ≤ ENNReal.ofReal (3 * (2 * d * conservationCd)) * (2 * conservationE0 d) := by
        gcongr
        exact conservation_lintegral_K_le ⟨zero_le_two, le_rfl⟩ (by have := conservationCd_pos; positivity)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by simp) (conservation_datum_energy hd))

/-- The weighted loss is finite for any nonnegative weight below `2 V²`. -/
private theorem conservation_sol_phi_loss_lt_top (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1)
    {φ : Vel → ℝ} (hφ2 : ∀ v, φ v ≤ 2 * bracket v ^ 2) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 2) :
    ∫⁻ u in Icc 0 T, ∫⁻ z, ENNReal.ofReal (φ z.2 *
      (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase < ⊤ := by
  calc _ ≤ ∫⁻ u in Icc 0 2, ∫⁻ z, ENNReal.ofReal (φ z.2 *
          (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase :=
        lintegral_mono_set (Icc_subset_Icc le_rfl hT.2)
    _ ≤ ∫⁻ u in Icc 0 2, ENNReal.ofReal 2 * ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
          (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase := by
        refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (hφ2 z.2) (conservation_lossTerm_nonneg hd hds hu z.1 z.2)
        linarith
    _ = ENNReal.ofReal 2 * ∫⁻ u in Icc 0 2, ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
          (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (conservation_sol_loss_lt_top hd hds hsm)

/-- Both weighted collision terms are finite in time and phase space. -/
private theorem conservation_sol_total_lt_top (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1) :
    ∫⁻ u in Icc 0 2, ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
      (gain κ (slabSol d) (slabSol d) u z.1 z.2 +
        slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase < ⊤ := by
  set Lf : ℝ → ℝ≥0∞ := fun u => ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
    (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase
  calc _ ≤ ∫⁻ u in Icc 0 2, (∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
          gain κ (slabSol d) (slabSol d) u z.1 z.2) ∂phase + Lf u) := by
        refine lintegral_mono fun u => ?_
        have hm : Measurable fun z : Vel × Vel =>
            ENNReal.ofReal (bracket z.2 ^ 2 * gain κ (slabSol d) (slabSol d) u z.1 z.2) :=
          ((conservation_V_measurable.comp measurable_snd).mul ((conservation_gain_borel hd hds).comp
            (show Measurable fun z : Vel × Vel => (u, z.1, z.2) by fun_prop))).ennreal_ofReal
        rw [← lintegral_add_left hm]
        exact lintegral_mono fun z => by rw [mul_add]; exact ENNReal.ofReal_add_le
    _ = ∫⁻ u in Icc 0 2, 2 * Lf u := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae conservation_ae_ne_one']
          with u hu hu1
        rw [conservation_phase_balance conservation_invariant_sq (conservation_sol_borel hd hds) hd.le hu hu1
          (conservation_sol_ball hd hds hu), two_mul]
    _ = 2 * ∫⁻ u in Icc 0 2, Lf u := lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (conservation_sol_loss_lt_top hd hds hsm)

/-- Both collision terms are integrable against `V²` in time and phase. -/
theorem conservation_sol_energyIntegrable (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1) :
    EnergyIntegrable (slabSol d) 2 := by
  have hm : Measurable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (gain κ (slabSol d) (slabSol d) p.1 p.2.1 p.2.2 +
        slabSol d p.1 p.2.1 p.2.2 * loss κ (slabSol d) p.1 p.2.1 p.2.2)) :=
    (conservation_V_measurable.comp (by fun_prop)).mul
      ((conservation_gain_borel hd hds).add (conservation_lossTerm_borel hd hds))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖_‖ₑ ∂_ < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc fun u hu => lintegral_mono fun z => ?_)
    (conservation_sol_total_lt_top hd hds hsm)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (conservation_gain_nonneg hd hds hu _ _) (conservation_lossTerm_nonneg hd hds hu _ _)))]

/-- The weighted accumulated source along free lines, as a time-phase integral. -/
private theorem conservation_line_lintegral {q : Gas} (hq : BorelGas q) (hqp : Periodic q)
    (hq0 : ∀ s ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ q s x v) {φ : Vel → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ v, 0 ≤ φ v)
    (hli : ∀ z : Vel × Vel, IntegrableOn (fun s => q s (z.1 + s • z.2) z.2) (Icc 0 2))
    {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 2) :
    ∫⁻ z, ENNReal.ofReal (φ z.2 * ∫ s in Icc 0 T, q s (z.1 + s • z.2) z.2) ∂phase =
      ∫⁻ u in Icc 0 T, ∫⁻ z, ENNReal.ofReal (φ z.2 * q u z.1 z.2) ∂phase := by
  let F : ℝ × Vel × Vel → ℝ≥0∞ := fun p => ENNReal.ofReal (φ p.2.2 * q p.1 p.2.1 p.2.2)
  have hF : Measurable F := ((hφ.comp (by fun_prop)).mul hq).ennreal_ofReal
  have hFp : ∀ u x v (k : Lattice), F (u, x + lat k, v) = F (u, x, v) := fun u x v k => by
    simp only [F, hqp u x v k]
  have := conservation_lintegral_phase_line hF hFp (Icc 0 T) 0
  simp only [F, sub_zero] at this
  rw [← this]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (hφ0 _), ofReal_integral_eq_lintegral_ofReal
    ((hli z).mono_set (Icc_subset_Icc le_rfl hT.2)) ?_,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · exact lintegral_congr fun s => (ENNReal.ofReal_mul (hφ0 _)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hq0 s ⟨hs.1, hs.2.trans hT.2⟩ _ _

private theorem conservation_line_measurable {q : Gas} (hq : BorelGas q) {φ : Vel → ℝ}
    (hφ : Measurable φ) (T : ℝ) :
    Measurable fun z : Vel × Vel => φ z.2 * ∫ s in Icc 0 T, q s (z.1 + s • z.2) z.2 := by
  have hm : Measurable (fun p : (Vel × Vel) × ℝ => q p.2 (p.1.1 + p.2 • p.1.2) p.1.2) :=
    hq.comp (show Measurable fun p : (Vel × Vel) × ℝ => (p.2, p.1.1 + p.2 • p.1.2, p.1.2) by
      fun_prop)
  exact (hφ.comp measurable_snd).mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 T))).measurable

/-- Weighted moments of the datum below `2 V²` are integrable. -/
private theorem conservation_datum_integrable (hd : 0 < d) {φ : Vel → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ v, 0 ≤ φ v) (hφ2 : ∀ v, φ v ≤ 2 * bracket v ^ 2) :
    Integrable (fun z : Vel × Vel => φ z.2 * datum d z.1 z.2) phase := by
  refine conservation_integrable_of_lintegral ((hφ.comp measurable_snd).mul
    (datum_continuous d).measurable) (fun z => mul_nonneg (hφ0 _) (datum_pos hd _ _).le) ?_
  calc _ ≤ ∫⁻ z, ENNReal.ofReal 2 * ENNReal.ofReal (bracket z.2 ^ 2 * datum d z.1 z.2) ∂phase := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (hφ2 z.2) (datum_pos hd z.1 z.2).le
        linarith
    _ = ENNReal.ofReal 2 * conservationE0 d := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (conservation_datum_energy hd)

/-- Conservation of a nonnegative collision invariant below `2 V²`. -/
private theorem conservation_sol_conserve (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1)
    {φ : Vel → ℝ} (hφ : ConservationInvariant φ) (hφ2 : ∀ v, φ v ≤ 2 * bracket v ^ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : ConservesMoment d (slabSol d) t φ := by
  have hB := conservation_sol_borel hd hds
  have hper := conservation_sol_periodic hd hds
  have hline := fun z => slabSol_mildLine hd hds z
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 2 := Icc_subset_Icc le_rfl ht.2
  let a : Vel × Vel → ℝ := fun z => φ z.2 * datum d z.1 z.2
  let b : Vel × Vel → ℝ := fun z =>
    φ z.2 * ∫ s in Icc 0 t, gain κ (slabSol d) (slabSol d) s (z.1 + s • z.2) z.2
  let c : Vel × Vel → ℝ := fun z => φ z.2 * ∫ s in Icc 0 t,
    (fun s x v => slabSol d s x v * loss κ (slabSol d) s x v) s (z.1 + s • z.2) z.2
  have heq : ∀ z : Vel × Vel, φ z.2 * slabSol d t (z.1 + t • z.2) z.2 = a z + b z - c z := by
    intro z
    rw [(hline z).equation t ht]
    simp only [a, b, c, collisionRhs]
    rw [integral_sub ((hline z).gain_time.mono_set hsub) ((hline z).loss_time.mono_set hsub)]
    ring
  have hqG : Periodic (gain κ (slabSol d) (slabSol d)) := fun s x v k =>
    conservation_gain_periodic hper s x v k
  have hqL : Periodic (fun s x v => slabSol d s x v * loss κ (slabSol d) s x v) :=
    fun s x v k => by simp only [hper s x v k, conservation_loss_periodic hper s x v k]
  have hbL : ∫⁻ z, ENNReal.ofReal (b z) ∂phase = ∫⁻ u in Icc 0 t, ∫⁻ z,
      ENNReal.ofReal (φ z.2 * gain κ (slabSol d) (slabSol d) u z.1 z.2) ∂phase :=
    conservation_line_lintegral (conservation_gain_borel hd hds) hqG (fun s hs x v => conservation_gain_nonneg hd hds hs x v)
      hφ.measurable hφ.nonneg (fun z => (hline z).gain_time) ht
  have hcL : ∫⁻ z, ENNReal.ofReal (c z) ∂phase = ∫⁻ u in Icc 0 t, ∫⁻ z,
      ENNReal.ofReal (φ z.2 * (slabSol d u z.1 z.2 * loss κ (slabSol d) u z.1 z.2)) ∂phase :=
    conservation_line_lintegral (conservation_lossTerm_borel hd hds) hqL
      (fun s hs x v => conservation_lossTerm_nonneg hd hds hs x v)
      hφ.measurable hφ.nonneg (fun z => (hline z).loss_time) ht
  have hbal := conservation_sol_balance_time hd hds hφ ht
  have hfin := conservation_sol_phi_loss_lt_top hd hds hsm hφ2 ht
  have hb0 : ∀ z, 0 ≤ b z := fun z => mul_nonneg (hφ.nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun s hs => conservation_gain_nonneg hd hds (hsub hs) _ _)
  have hc0 : ∀ z, 0 ≤ c z := fun z => mul_nonneg (hφ.nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun s hs => conservation_lossTerm_nonneg hd hds (hsub hs) _ _)
  have ha : Integrable a phase := conservation_datum_integrable hd hφ.measurable hφ.nonneg hφ2
  have hb : Integrable b phase :=
    conservation_integrable_of_lintegral (conservation_line_measurable (conservation_gain_borel hd hds) hφ.measurable t)
      hb0 (by rw [hbL, hbal]; exact hfin)
  have hc : Integrable c phase :=
    conservation_integrable_of_lintegral (conservation_line_measurable (conservation_lossTerm_borel hd hds)
      hφ.measurable t) hc0 (by rw [hcL]; exact hfin)
  have hbc : ∫ z, b z ∂phase = ∫ z, c z ∂phase := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb0) hb.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hc0) hc.aestronglyMeasurable, hbL, hcL, hbal]
  let F : Vel × Vel → ℝ := fun z => φ z.2 * slabSol d t z.1 z.2
  have hFm : Measurable F := (hφ.measurable.comp measurable_snd).mul
    (hB.comp (show Measurable fun z : Vel × Vel => (t, z.1, z.2) by fun_prop))
  have hFp : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v) := fun x v k => by
    simp only [F, hper t x v k]
  have hFs : (fun z : Vel × Vel => F (z.1 + t • z.2, z.2)) = fun z => a z + b z - c z :=
    funext heq
  constructor
  · change Integrable F phase
    rw [← conservation_integrable_phase_shear_iff hFm hFp t, hFs]
    exact (ha.add hb).sub hc
  · change ∫ z, F z ∂phase = ∫ z, a z ∂phase
    rw [← conservation_integral_phase_shear hFm hFp t, hFs,
      integral_sub (f := fun z => a z + b z) (ha.add hb) hc,
      integral_add ha hb, hbc]
    ring

/-- Differences of conserved moments are conserved. -/
private theorem conservation_moment_sub {f : Gas} {t : ℝ} {φ₁ φ₂ : Vel → ℝ}
    (h₁ : ConservesMoment d f t φ₁) (h₂ : ConservesMoment d f t φ₂)
    (i₁ : Integrable (fun z : Vel × Vel => φ₁ z.2 * datum d z.1 z.2) phase)
    (i₂ : Integrable (fun z : Vel × Vel => φ₂ z.2 * datum d z.1 z.2) phase) :
    ConservesMoment d f t (fun v => φ₁ v - φ₂ v) := by
  refine ⟨(h₁.1.sub h₂.1).congr (ae_of_all _ fun z => by simp only [Pi.sub_apply]; ring), ?_⟩
  have e₁ : ∫ z, (φ₁ z.2 - φ₂ z.2) * f t z.1 z.2 ∂phase =
      (∫ z, φ₁ z.2 * f t z.1 z.2 ∂phase) - ∫ z, φ₂ z.2 * f t z.1 z.2 ∂phase := by
    rw [← integral_sub h₁.1 h₂.1]; congr 1; funext z; ring
  have e₂ : ∫ z, (φ₁ z.2 - φ₂ z.2) * datum d z.1 z.2 ∂phase =
      (∫ z, φ₁ z.2 * datum d z.1 z.2 ∂phase) - ∫ z, φ₂ z.2 * datum d z.1 z.2 ∂phase := by
    rw [← integral_sub i₁ i₂]; congr 1; funext z; ring
  rw [e₁, e₂, h₁.2, h₂.2]

private theorem conservation_invariant_one : ConservationInvariant (fun _ => 1) where
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  invariant := fun _ _ _ _ => rfl

private theorem conservation_abs_coord_le (v : Vel) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

private theorem conservation_invariant_coord (i : Fin 3) :
    ConservationInvariant (fun v => bracket v ^ 2 + v i) where
  measurable := conservation_V_measurable.add (by fun_prop)
  nonneg := fun v => by
    have h := conservation_abs_coord_le v i
    rw [bracket_sq]
    nlinarith [neg_abs_le (v i), norm_nonneg v, sq_nonneg (‖v‖ - 1)]
  invariant := fun v w σ hσ => by
    have hm : postV v w σ i + postW v w σ i = v i + w i := by
      have := congrArg (fun u : Vel => u i) (collision_momentum v w σ)
      exact this
    have he := conservation_invariant_sq.invariant v w σ hσ
    linarith

private theorem conservation_one_le (v : Vel) : (1 : ℝ) ≤ 2 * bracket v ^ 2 := by
  rw [bracket_sq]; nlinarith [sq_nonneg ‖v‖]

private theorem conservation_coord_le (i : Fin 3) (v : Vel) : bracket v ^ 2 + v i ≤ 2 * bracket v ^ 2 := by
  have h := conservation_abs_coord_le v i
  rw [bracket_sq]
  nlinarith [le_abs_self (v i), norm_nonneg v, sq_nonneg (‖v‖ - 1)]

/-- Mass, momentum and energy are conserved on `[0,2]`. -/
theorem conservation_sol_conserved (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : Conserved d (slabSol d) t := by
  have hV := conservation_sol_conserve hd hds hsm conservation_invariant_sq (fun v => by
    nlinarith [sq_nonneg (bracket v)]) ht
  have h1 := conservation_sol_conserve hd hds hsm conservation_invariant_one conservation_one_le ht
  have iV := conservation_datum_integrable hd conservation_V_measurable (fun v => sq_nonneg (bracket v))
    (fun v => by nlinarith [sq_nonneg (bracket v)])
  have i1 := conservation_datum_integrable hd (measurable_const (a := (1 : ℝ))) (fun _ => zero_le_one)
    conservation_one_le
  refine ⟨h1, fun i => ?_, ?_⟩
  · have hc := conservation_sol_conserve hd hds hsm (conservation_invariant_coord i) (conservation_coord_le i) ht
    have ic := conservation_datum_integrable hd (conservation_invariant_coord i).measurable
      (conservation_invariant_coord i).nonneg (conservation_coord_le i)
    have := conservation_moment_sub hc hV ic iV
    simpa only [add_sub_cancel_left] using this
  · have := conservation_moment_sub hV h1 iV i1
    have he : (fun v : Vel => bracket v ^ 2 - 1) = fun v => ‖v‖ ^ 2 := by
      funext v; rw [bracket_sq]; ring
    rwa [he] at this

/-! ### Continuity in weighted `L¹` -/

/-- The difference of the integrated equation between two times. -/
private theorem conservation_integral_diff {R : ℝ → ℝ} (hR : IntegrableOn R (Icc 0 2)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2) :
    ‖(∫ s in Icc 0 a, R s) - ∫ s in Icc 0 b, R s‖ₑ ≤ ∫⁻ s in Ι a b, ‖R s‖ₑ := by
  have key : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 2 → b ∈ Icc (0 : ℝ) 2 → a ≤ b →
      ‖(∫ s in Icc 0 a, R s) - ∫ s in Icc 0 b, R s‖ₑ ≤ ∫⁻ s in Ioc a b, ‖R s‖ₑ := by
    intro a b ha hb hab
    have hU : Icc 0 b = Icc 0 a ∪ Ioc a b := (Icc_union_Ioc_eq_Icc ha.1 hab).symm
    have hD : Disjoint (Icc (0 : ℝ) a) (Ioc a b) :=
      Set.disjoint_left.mpr fun s h1 h2 => absurd h1.2 (not_le.mpr h2.1)
    rw [hU, setIntegral_union hD measurableSet_Ioc
      (hR.mono_set (Icc_subset_Icc le_rfl ha.2))
      (hR.mono_set fun s hs => ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩),
      sub_add_cancel_left, eNorm_neg]
    exact eNorm_integral_le_lintegral_eNorm _
  rcases le_total a b with hab | hab
  · rw [uIoc_of_le hab]; exact key a b ha hb hab
  · rw [uIoc_of_ge hab, eNorm_sub_rev]; exact key b a hb ha hab

private theorem conservation_uIoc_subset {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2) :
    Ι a b ⊆ Icc 0 2 := fun _ hs =>
  ⟨(le_min ha.1 hb.1).trans hs.1.le, hs.2.trans (max_le ha.2 hb.2)⟩

/-- The solution along the free line from `z`. -/
private def conservationLag (f : Gas) (t : ℝ) (z : Vel × Vel) : ℝ := f t (z.1 + t • z.2) z.2

/-- Along characteristics, the weighted difference between two times is
bounded by the time integral of both collision terms. -/
private theorem conservation_lag_diff (hd : 0 < d) (hds : d ≤ ε₁) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2) (z : Vel × Vel) :
    ENNReal.ofReal (bracket z.2 ^ 2 * |conservationLag (slabSol d) a z - conservationLag (slabSol d) b z|) ≤
      ∫⁻ s in Ι a b, ENNReal.ofReal (bracket z.2 ^ 2 *
        (gain κ (slabSol d) (slabSol d) s (z.1 + s • z.2) z.2 +
          slabSol d s (z.1 + s • z.2) z.2 * loss κ (slabSol d) s (z.1 + s • z.2) z.2)) := by
  have hl := slabSol_mildLine hd hds z
  have hR : IntegrableOn (fun s => collisionRhs κ (slabSol d) s (z.1 + s • z.2) z.2) (Icc 0 2) :=
    hl.gain_time.sub hl.loss_time
  have he : conservationLag (slabSol d) a z - conservationLag (slabSol d) b z =
      (∫ s in Icc 0 a, collisionRhs κ (slabSol d) s (z.1 + s • z.2) z.2) -
        ∫ s in Icc 0 b, collisionRhs κ (slabSol d) s (z.1 + s • z.2) z.2 := by
    simp only [conservationLag]; rw [hl.equation a ha, hl.equation b hb]; ring
  rw [ENNReal.ofReal_mul (sq_nonneg _), he, ← Real.eNorm_eq_ofReal_abs]
  refine (mul_le_mul' le_rfl (conservation_integral_diff hR ha hb)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_uIoc fun s hs => ?_
  have hs2 := conservation_uIoc_subset ha hb hs
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' le_rfl ?_
  rw [Real.eNorm_eq_ofReal_abs, collisionRhs]
  refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩) <;>
    linarith [conservation_gain_nonneg hd hds hs2 (z.1 + s • z.2) z.2,
      conservation_lossTerm_nonneg hd hds hs2 (z.1 + s • z.2) z.2]

private theorem conservation_lag_measurable (hd : 0 < d) (hds : d ≤ ε₁) (t : ℝ) :
    Measurable (conservationLag (slabSol d) t) :=
  (conservation_sol_borel hd hds).comp
    (show Measurable fun z : Vel × Vel => (t, z.1 + t • z.2, z.2) by fun_prop)

private theorem conservation_lag_periodic (hd : 0 < d) (hds : d ≤ ε₁) (t : ℝ) (x v : Vel) (k : Lattice) :
    conservationLag (slabSol d) t (x + lat k, v) = conservationLag (slabSol d) t (x, v) := by
  simp only [conservationLag]
  rw [add_right_comm, conservation_sol_periodic hd hds]

/-- Weighted `L¹` continuity of the slab solution on `[0,2]`. -/
theorem conservation_sol_continuous (hd : 0 < d) (hds : d ≤ ε₁) (hsm : 12 * d * conservationCd ≤ 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
      |slabSol d t z.1 z.2 - slabSol d t₀ z.1 z.2| ∂phase) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  have hB := conservation_sol_borel hd hds
  set f := slabSol d with hfdef
  set U : Vel × Vel → ℝ := fun z => bracket z.2 ^ 2 * conservationLag f t₀ z
  have hUm : Measurable U := (conservation_V_measurable.comp measurable_snd).mul
    (conservation_lag_measurable hd hds t₀)
  have hUp : ∀ x v (k : Lattice), U (x + lat k, v) = U (x, v) := fun x v k => by
    simp only [U, hfdef, conservation_lag_periodic hd hds]
  -- integrability of `U`
  have hUi : Integrable U phase := by
    have hc := (conservation_sol_conserve hd hds hsm conservation_invariant_sq
      (fun v => by nlinarith [sq_nonneg (bracket v)]) ht₀).1
    let G : Vel × Vel → ℝ := fun z => bracket z.2 ^ 2 * f t₀ z.1 z.2
    have hGm : Measurable G := (conservation_V_measurable.comp measurable_snd).mul
      (hB.comp (show Measurable fun z : Vel × Vel => (t₀, z.1, z.2) by fun_prop))
    have hGp : ∀ x v (k : Lattice), G (x + lat k, v) = G (x, v) := fun x v k => by
      simp only [G, hfdef, conservation_sol_periodic hd hds t₀ x v k]
    exact (conservation_integrable_phase_shear_iff hGm hGp t₀).mpr hc
  -- the source part
  let h : ℝ → ℝ≥0∞ := fun s => ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
    (gain κ f f s z.1 z.2 + f s z.1 z.2 * loss κ f s z.1 z.2)) ∂phase
  let A : ℝ → ℝ≥0∞ := fun t => ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
    |conservationLag f t z - conservationLag f t₀ z|) ∂phase
  let Bt : ℝ → ℝ≥0∞ := fun t => ∫⁻ z, ‖U (z.1 + (t₀ - t) • z.2, z.2) - U z‖ₑ ∂phase
  have hAle : ∀ t ∈ Icc (0 : ℝ) 2, A t ≤ ∫⁻ s in Ι t t₀, h s := by
    intro t ht
    let F : ℝ × Vel × Vel → ℝ≥0∞ := fun p => ENNReal.ofReal (bracket p.2.2 ^ 2 *
      (gain κ f f p.1 p.2.1 p.2.2 + f p.1 p.2.1 p.2.2 * loss κ f p.1 p.2.1 p.2.2))
    have hF : Measurable F := ((conservation_V_measurable.comp (by fun_prop)).mul
      ((conservation_gain_borel hd hds).add (conservation_lossTerm_borel hd hds))).ennreal_ofReal
    have hFp : ∀ u x v (k : Lattice), F (u, x + lat k, v) = F (u, x, v) := fun u x v k => by
      simp only [F, hfdef, conservation_gain_periodic (conservation_sol_periodic hd hds),
        conservation_loss_periodic (conservation_sol_periodic hd hds), conservation_sol_periodic hd hds u x v k]
    have hl := conservation_lintegral_phase_line hF hFp (Ι t t₀) 0
    simp only [F, sub_zero] at hl
    refine (lintegral_mono fun z => conservation_lag_diff hd hds ht ht₀ z).trans (le_of_eq hl)
  have hhfin : ∫⁻ s, (Icc (0 : ℝ) 2).indicator h s ≠ ⊤ := by
    rw [lintegral_indicator measurableSet_Icc]
    exact (conservation_sol_total_lt_top hd hds hsm).ne
  have hA : Tendsto A (𝓝[Icc 0 2] t₀) (𝓝 0) := by
    have hvol : Tendsto ((volume : Measure ℝ) ∘ fun t => Ι t t₀) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ => ENNReal.ofReal |t₀ - t|) (𝓝 t₀)
          (𝓝 (ENNReal.ofReal |t₀ - t₀|)) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id).abs).tendsto t₀
      simp only [sub_self, abs_zero, ENNReal.ofReal_zero] at hc
      refine (hc.mono_left nhdsWithin_le_nhds).congr fun t => ?_
      simp only [Function.comp_apply, Real.volume_uIoc]
    have hI := tendsto_setLIntegral_zero hhfin hvol
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (hAle t ht).trans (setLIntegral_mono' measurableSet_uIoc fun s hs => ?_)
    rw [indicator_of_mem (conservation_uIoc_subset ht ht₀ hs)]
  have hBt : Tendsto Bt (𝓝[Icc 0 2] t₀) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => t₀ - t) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t₀ - t) (𝓝 t₀) (𝓝 (t₀ - t₀)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (conservation_tendsto_shear_phase hUm hUp hUi).comp hc
  -- the pointwise splitting
  have hsplit : ∀ t ∈ Icc (0 : ℝ) 2, ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
      |f t z.1 z.2 - f t₀ z.1 z.2|) ∂phase ≤ A t + Bt t := by
    intro t ht
    let P : Vel × Vel → ℝ≥0∞ := fun z => ENNReal.ofReal (bracket z.2 ^ 2 *
      |conservationLag f t z - conservationLag f t₀ z|)
    have hPm : Measurable P := ((conservation_V_measurable.comp measurable_snd).mul
      (continuous_abs.measurable.comp
        ((conservation_lag_measurable hd hds t).sub (conservation_lag_measurable hd hds t₀)))).ennreal_ofReal
    have hPp : ∀ x v (k : Lattice), P (x + lat k, v) = P (x, v) := fun x v k => by
      simp only [P, hfdef, conservation_lag_periodic hd hds]
    let Q : Vel × Vel → ℝ≥0∞ := fun z => ‖U (z.1 + (t₀ - t) • z.2, z.2) - U z‖ₑ
    have hQm : Measurable Q := ((hUm.comp (by fun_prop)).sub hUm).eNorm
    have hQp : ∀ x v (k : Lattice), Q (x + lat k, v) = Q (x, v) := fun x v k => by
      simp only [Q]; rw [add_right_comm, hUp, hUp]
    have hPs := conservation_lintegral_phase_shear hPm hPp (-t)
    have hQs := conservation_lintegral_phase_shear hQm hQp (-t₀)
    calc ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 * |f t z.1 z.2 - f t₀ z.1 z.2|) ∂phase
        ≤ ∫⁻ z, (P (z.1 + (-t) • z.2, z.2) + Q (z.1 + (-t₀) • z.2, z.2)) ∂phase := by
          refine lintegral_mono fun z => ?_
          have e1 : f t z.1 z.2 = conservationLag f t (z.1 + (-t) • z.2, z.2) := by
            simp only [conservationLag]; congr 1; module
          have e2 : f t₀ z.1 z.2 = conservationLag f t₀ (z.1 + (-t₀) • z.2, z.2) := by
            simp only [conservationLag]; congr 1; module
          have e3 : (z.1 + (-t₀) • z.2 + (t₀ - t) • z.2, z.2) = (z.1 + (-t) • z.2, z.2) := by
            congr 1; module
          simp only [P, Q, U, e3]
          rw [e1, e2, Real.eNorm_eq_ofReal_abs, ← mul_sub, abs_mul,
            abs_of_nonneg (sq_nonneg (bracket z.2))]
          rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (abs_nonneg _))
            (mul_nonneg (sq_nonneg _) (abs_nonneg _)), ← mul_add]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          exact (abs_sub_le _ _ _)
      _ = A t + Bt t := by
          rw [lintegral_add_left (f := fun z : Vel × Vel => P (z.1 + (-t) • z.2, z.2))
            (hPm.comp (by fun_prop)), hPs, hQs]
  have hL : Tendsto (fun t => ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ 2 *
      |f t z.1 z.2 - f t₀ z.1 z.2|) ∂phase) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
    have hAB := hA.add hBt
    rw [add_zero] at hAB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAB
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hsplit t ht
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  rw [ENNReal.toReal_zero] at hR
  refine hR.congr fun t => ?_
  simp only [Function.comp_apply]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg (sq_nonneg _)
    (abs_nonneg _))]
  exact ((conservation_V_measurable.comp measurable_snd).mul (continuous_abs.measurable.comp
    ((hB.comp (show Measurable fun z : Vel × Vel => (t, z.1, z.2) by fun_prop)).sub
      (hB.comp (show Measurable fun z : Vel × Vel => (t₀, z.1, z.2) by fun_prop))))).aestronglyMeasurable

end Sol

/-- §2.5, conservation: for small amplitude the slab solution conserves mass,
momentum and energy on `[0,2]`, both collision terms are integrable against
`V²` in time and phase, the energy is finite, and the solution is continuous
in `L¹(V² dx dv)`. -/
theorem slab_conservation : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    (∀ t ∈ Icc (0 : ℝ) 2, Conserved d (slabSol d) t) ∧
    EnergyIntegrable (slabSol d) 2 ∧
    (∀ t ∈ Icc (0 : ℝ) 2, Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * slabSol d t z.1 z.2) phase) ∧
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => ∫ z, bracket z.2 ^ 2 *
      |slabSol d t z.1 z.2 - slabSol d t₀ z.1 z.2| ∂phase) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  have hC := conservationCd_pos
  refine ⟨min ε₁ (1 / (12 * conservationCd)), lt_min ε₁_pos (by positivity), min_le_left _ _,
    fun d hd hdε => ?_⟩
  have hds : d ≤ ε₁ := hdε.trans (min_le_left _ _)
  have hsm : 12 * d * conservationCd ≤ 1 := by
    have h := hdε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨fun t ht => conservation_sol_conserved hd hds hsm ht, conservation_sol_energyIntegrable hd hds hsm,
    fun t ht => ?_, fun t₀ ht₀ => conservation_sol_continuous hd hds hsm ht₀⟩
  exact (conservation_sol_conserve hd hds hsm conservation_invariant_sq
    (fun v => by nlinarith [sq_nonneg (bracket v)]) ht).1

end BoltzmannBlowup.Torus
