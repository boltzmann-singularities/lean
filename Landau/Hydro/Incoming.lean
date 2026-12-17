module

public import Landau.Hydro.Main
public import Landau.Main

/-!
# Incoming particles at the focusing scale

The last paragraph of §1.3 describes the particles responsible for (1.4)
as coming from arbitrarily far away. At each point of a scaled ray we
partition the velocity integral by the free label `x - t • v`. The fraction
of the density with labels in any fixed set of finite volume tends to zero.
For free transport this label is the initial position. For the interacting
solution the assertion concerns the velocity distribution at time `t`.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace Landau

/-- The free label gives the position at time zero along a straight characteristic. -/
theorem free_eq_datum_label (ε t : ℝ) (x v : Vel) :
    free ε t x v = datum ε (x - t • v) v := by
  rw [free, datum, sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc]

/-- Fraction of density at `x = ℓ b` with free label `x - t • v` in `S`. -/
def freeLabelFraction (f : Gas) (b : Vel) (S : Set Vel) (t : ℝ) : ℝ :=
  let x := ell (1 - t) • b
  (∫ v in (fun v => x - t • v) ⁻¹' S, f t x v) / rho (f t x)

/-- The Jacobian of the free label yields a bound uniform in the observation point. -/
theorem Hydro.labelMass_le {g : Vel → ℝ} {K t : ℝ} {S : Set Vel} (ht : 0 < t)
    (hS : volume S < ⊤) (hg : ∀ v, |g v| ≤ K) (x : Vel) :
    |∫ v in (fun v => x - t • v) ⁻¹' S, g v| ≤ K * ((t ^ 3)⁻¹ * volume.real S) := by
  have hv : volume ((fun v => x - t • v) ⁻¹' S) =
      ENNReal.ofReal ((t ^ 3)⁻¹) * volume S := by
    have he : (fun v : Vel => x - t • v) ⁻¹' S =
        (fun v => (-t) • v) ⁻¹' ((x + ·) ⁻¹' S) := by
      ext v
      simp only [mem_preimage, neg_smul, sub_eq_add_neg]
    rw [he, Measure.addHaar_preimage_smul volume (neg_ne_zero.mpr ht.ne'),
      measure_preimage_add, finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_of_pos ht]
  have hfin : volume ((fun v => x - t • v) ⁻¹' S) < ⊤ := by
    rw [hv]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hfin
    (fun v _ => (Real.norm_eq_abs _).trans_le (hg v))).trans_eq ?_
  rw [measureReal_def, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- At every fixed scaled point the density fraction in a finite-volume set
of free labels vanishes, and the complementary fraction tends to one. -/
theorem HydroLimit.incoming {ε K : ℝ} {f : Gas} (hf : HydroLimit ε f) (hε : 0 < ε)
    (hb : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, |f t x v| ≤ K)
    (b : Vel) {S : Set Vel} (hs : MeasurableSet S) (hS : volume S < ⊤) :
    Tendsto (freeLabelFraction f b S) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (freeLabelFraction f b Sᶜ) (𝓝[<] 1) (𝓝 1) := by
  have hd := hf.rho_atTop hε b
  have hzero : Tendsto (freeLabelFraction f b S) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hu := ((((ht.pow 3).inv₀ (by norm_num)).mul_const
      (volume.real S)).const_mul K).div_atTop hd
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hd.eventually_gt_atTop 0] with t h hp
    rw [Function.comp_apply, freeLabelFraction, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right
      (Hydro.labelMass_le h.1 hS (hb t ⟨h.1.le, h.2⟩ _) _) hp.le
  have hone : Tendsto (fun t => 1 - freeLabelFraction f b S t) (𝓝[<] 1) (𝓝 1) := by
    simpa only [sub_zero] using hzero.const_sub 1
  refine ⟨hzero, hone.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hd.eventually_gt_atTop 0] with t ht hp
  let x := ell (1 - t) • b
  have hm : MeasurableSet ((fun v => x - t • v) ⁻¹' S) := hs.preimage (by fun_prop)
  have he := integral_add_compl hm (hf.1 t ht x).mass
  rw [freeLabelFraction, freeLabelFraction, preimage_compl, sub_eq_iff_eq_add', ← add_div, he]
  exact (div_self hp.ne').symm

/-- In the interacting solution, almost all of the density on a scaled ray
has free labels outside each fixed closed ball as time tends to one. -/
theorem FocusingSolution.incoming {ε C c : ℝ} {f : Gas} {F : Phase → ℝ}
    (hf : FocusingSolution ε C f F c) (hε : 0 < ε) (b : Vel) (A : ℝ) :
    Tendsto (freeLabelFraction f b (Metric.closedBall 0 A)) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (freeLabelFraction f b (Metric.closedBall 0 A)ᶜ) (𝓝[<] 1) (𝓝 1) := by
  apply hf.hydrodynamics.incoming (K := C * ε) hε _ b measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top
  intro t ht x v
  rw [abs_of_pos (hf.positive t ht x v)]
  exact hf.bounded t ht x v

/-- For free transport these are the fractions from initial positions
inside and outside the given ball, respectively. -/
theorem incoming_free {ε : ℝ} (hε : 0 < ε) (b : Vel) (A : ℝ) :
    Tendsto (freeLabelFraction (free ε) b (Metric.closedBall 0 A)) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (freeLabelFraction (free ε) b (Metric.closedBall 0 A)ᶜ) (𝓝[<] 1) (𝓝 1) := by
  apply (hydro_limit_free hε).incoming (K := ε) hε _ b measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top
  intro t _ x v
  rw [abs_of_pos (free_pos hε t x v)]
  exact mul_le_of_le_one_right hε.le ((P_le_B _ v).trans (B_le_one (one_le_bracket v)))

end Landau
