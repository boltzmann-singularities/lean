module

public import BoltzmannBlowup.Torus.Global.DensityMass
public import BoltzmannBlowup.Conservation.Exchange

/-!
# Fourier inversion of the gain

A step of the uniform supremum bound in §5.3 (`sec:global`). For a
continuous, periodic, non-negative, bounded phase slice `g` with bounded
density, the gain `Q⁺(g,g)(x,v)` (constant kernel) is bounded at every point
by `∑_k ‖Q̂⁺_k‖_{L¹_η}`, where `Q̂⁺_k(η)` are its phase coefficients
(`bobylevSup_gain_inversion`).

The gain need not be continuous. It is lower semicontinuous, a supremum of
the continuous truncations to `|w| ≤ n` (`bobylevSup_qE_lsc`), so it is
dominated by the limit of its Gaussian averages in velocity
(`bobylevSup_approx`). These averages `h_b(x)` are bounded, lower
semicontinuous and periodic in position, with spatial Fourier coefficients
bounded by `‖Q̂⁺_k‖_{L¹_η}` (`bobylevSup_hb_coef`). The Fourier series on the
torus therefore bounds them everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### The gain as a lower integral -/

/-- The integrand `g(x,v') g(x,w')` of the gain with the constant kernel. -/
def bobylevSupGt (g : Vel → Vel → ℝ) (x v : Vel) (z : CollisionSpace) : ℝ :=
  g x (postV v z.1 z.2.val) * g x (postW v z.1 z.2.val)

/-- The gain `Q⁺(g,g)(x,v)` as a lower integral. -/
def bobylevSupQE (g : Vel → Vel → ℝ) (x v : Vel) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (bobylevSupGt g x v z) ∂collisionMeasure

/-- The compact truncation `|w| ≤ n` of the collision space. -/
private def bobylevSup_ball (n : ℕ) : Set CollisionSpace := Metric.closedBall (0 : Vel) n ×ˢ univ

/-- The truncated gain. -/
private def bobylevSup_qn (g : Vel → Vel → ℝ) (n : ℕ) (x v : Vel) : ℝ≥0∞ :=
  ∫⁻ z in bobylevSup_ball n, ENNReal.ofReal (bobylevSupGt g x v z) ∂collisionMeasure

/-- The collision measure is locally finite. -/
instance bobylevSup_collision_locfin : IsLocallyFiniteMeasure collisionMeasure := by
  change IsLocallyFiniteMeasure ((volume : Measure Vel).prod scattering)
  infer_instance

private theorem bobylevSup_ball_compact (n : ℕ) : IsCompact (bobylevSup_ball n) :=
  (isCompact_closedBall _ _).prod isCompact_univ

private theorem bobylevSup_ball_meas (n : ℕ) : MeasurableSet (bobylevSup_ball n) :=
  measurableSet_closedBall.prod MeasurableSet.univ

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

private theorem gt_nonneg (hg : BobylevSupSlice g) (x v : Vel) (z : CollisionSpace) :
    0 ≤ bobylevSupGt g x v z :=
  mul_nonneg (hg.nonneg _ _) (hg.nonneg _ _)

private theorem gt_cont (hg : BobylevSupSlice g) :
    Continuous (fun p : (Vel × Vel) × CollisionSpace => bobylevSupGt g p.1.1 p.1.2 p.2) := by
  unfold bobylevSupGt
  refine (hg.cont.comp (f := fun p : (Vel × Vel) × CollisionSpace =>
      (p.1.1, postV p.1.2 p.2.1 p.2.2.val)) ?_).mul
    (hg.cont.comp (f := fun p : (Vel × Vel) × CollisionSpace =>
      (p.1.1, postW p.1.2 p.2.1 p.2.2.val)) ?_)
  · unfold postV; fun_prop
  · unfold postW; fun_prop

private theorem gt_cont_z (hg : BobylevSupSlice g) (x v : Vel) : Continuous (bobylevSupGt g x v) :=
  hg.gt_cont.comp (f := fun z : CollisionSpace => ((x, v), z)) (by fun_prop)

private theorem qn_eq (hg : BobylevSupSlice g) (n : ℕ) (x v : Vel) :
    bobylevSup_qn g n x v = ENNReal.ofReal (∫ z in bobylevSup_ball n, bobylevSupGt g x v z ∂collisionMeasure) := by
  rw [ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact (hg.gt_cont_z x v).continuousOn.integrableOn_compact (bobylevSup_ball_compact n)
  · exact ae_of_all _ fun z => hg.gt_nonneg x v z

private theorem qn_cont (hg : BobylevSupSlice g) (n : ℕ) :
    Continuous (fun p : Vel × Vel => bobylevSup_qn g n p.1 p.2) := by
  simp_rw [hg.qn_eq]
  exact ENNReal.continuous_ofReal.comp (continuous_parametric_integral_of_continuous
    (f := fun (p : Vel × Vel) z => bobylevSupGt g p.1 p.2 z) hg.gt_cont (bobylevSup_ball_compact n))

private theorem qn_mono (x v : Vel) : Monotone (fun n => bobylevSup_qn g n x v) := by
  intro m n hmn
  refine lintegral_mono_set ?_
  exact prod_mono (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) le_rfl

private theorem qE_iSup (hg : BobylevSupSlice g) (x v : Vel) :
    bobylevSupQE g x v = ⨆ n : ℕ, bobylevSup_qn g n x v := by
  have hm : ∀ n : ℕ, Measurable ((bobylevSup_ball n).indicator
      (fun z => ENNReal.ofReal (bobylevSupGt g x v z))) := fun n =>
    (ENNReal.measurable_ofReal.comp (hg.gt_cont_z x v).measurable).indicator (bobylevSup_ball_meas n)
  have hmono : Monotone fun n : ℕ => (bobylevSup_ball n).indicator
      (fun z => ENNReal.ofReal (bobylevSupGt g x v z)) := by
    intro m n hmn z
    exact indicator_le_indicator_of_subset
      (prod_mono (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) le_rfl)
      (fun _ => bot_le) z
  unfold bobylevSupQE bobylevSup_qn
  simp_rw [← lintegral_indicator (bobylevSup_ball_meas _)]
  rw [← lintegral_iSup hm hmono]
  refine lintegral_congr fun z => ?_
  refine le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ z)
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
  refine le_iSup_of_le n (le_of_eq ?_)
  rw [indicator_of_mem]
  exact ⟨by rwa [mem_closedBall_zero_iff], mem_univ _⟩

private theorem qE_lsc (hg : BobylevSupSlice g) :
    LowerSemicontinuous (fun p : Vel × Vel => bobylevSupQE g p.1 p.2) := by
  simp_rw [hg.qE_iSup]
  exact lowerSemicontinuous_iSup fun n => (hg.qn_cont n).lowerSemicontinuous

private theorem qE_measurable (hg : BobylevSupSlice g) :
    Measurable (fun p : Vel × Vel => bobylevSupQE g p.1 p.2) :=
  hg.qE_lsc.measurable

/-- The truncated gains are bounded. -/
private theorem qn_bdd (hg : BobylevSupSlice g) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
    ∫ z in bobylevSup_ball n, bobylevSupGt g x v z ∂collisionMeasure ≤ C := by
  obtain ⟨K, hK⟩ := hg.bdd
  have hfin : collisionMeasure (bobylevSup_ball n) < ∞ :=
    (bobylevSup_ball_compact n).measure_lt_top
  refine ⟨K ^ 2 * (collisionMeasure (bobylevSup_ball n)).toReal, by positivity, fun x v => ?_⟩
  refine le_trans (Real.le_norm_self _) (norm_setIntegral_le_of_norm_le_const hfin fun z _ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.gt_nonneg x v z), sq]
  exact mul_le_mul (hK _ _) (hK _ _) (hg.nonneg _ _) ((hg.nonneg x v).trans (hK x v))

end BobylevSupSlice

/-- The gain of `|u|` integrated in velocity is `(∫ |u|)²` (as `fourierBobylev_gain_lintegral`). -/
private theorem bobylevSup_gain_lintegral {u : Vel → ℝ} (hu : Measurable u) :
    ∫⁻ v, ∫⁻ z, ‖u (postV v z.1 z.2.val)‖ₑ * ‖u (postW v z.1 z.2.val)‖ₑ ∂collisionMeasure =
      (∫⁻ v, ‖u v‖ₑ) ^ 2 := by
  have hF : Measurable (fun p : Vel × Vel => ‖u p.1‖ₑ * ‖u p.2‖ₑ) :=
    (hu.comp measurable_fst).eNorm.mul (hu.comp measurable_snd).eNorm
  have hG : Measurable (fun q : (Vel × Vel) × Metric.sphere (0 : Vel) 1 =>
      ‖u (postV q.1.1 q.1.2 q.2.val)‖ₑ * ‖u (postW q.1.1 q.1.2 q.2.val)‖ₑ) :=
    hF.comp (f := fun q : (Vel × Vel) × Metric.sphere (0 : Vel) 1 =>
      (postV q.1.1 q.1.2 q.2.val, postW q.1.1 q.1.2 q.2.val)) (by unfold postV postW; fun_prop)
  have h1 := lintegral_collision_exchange hF
  rw [lintegral_prod _ (hG.lintegral_prod_right' (ν := scattering)).aemeasurable,
    lintegral_prod_mul (hu.eNorm.aemeasurable) (hu.eNorm.aemeasurable)] at h1
  rw [sq, ← h1, show collisionMeasure = (volume : Measure Vel).prod scattering from rfl]
  refine lintegral_congr fun v => ?_
  exact lintegral_prod (fun z : Vel × Metric.sphere (0 : Vel) 1 =>
    ‖u (postV v z.1 z.2.val)‖ₑ * ‖u (postW v z.1 z.2.val)‖ₑ)
    (hG.comp (f := fun z : Vel × Metric.sphere (0 : Vel) 1 => ((v, z.1), z.2))
      (by fun_prop)).aemeasurable

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

/-- `∫ Q⁺(g,g)(x,v) dv = ρ(x)²`. -/
private theorem qE_lintegral (hg : BobylevSupSlice g) (x : Vel) :
    ∫⁻ v, bobylevSupQE g x v = (∫⁻ w, ENNReal.ofReal (g x w)) ^ 2 := by
  have h := bobylevSup_gain_lintegral (hg.slice_cont x).measurable
  have he : ∀ w, ‖g x w‖ₑ = ENNReal.ofReal (g x w) := fun w => Real.eNorm_of_nonneg (hg.nonneg _ _)
  simp_rw [he] at h
  rw [← h]
  refine lintegral_congr fun v => lintegral_congr fun z => ?_
  rw [bobylevSupGt, ENNReal.ofReal_mul (hg.nonneg _ _)]

/-- `∫ Q⁺(g,g)(x,v) dv ≤ Mρ²`. -/
private theorem qE_lintegral_le (hg : BobylevSupSlice g) : ∃ Mρ : ℝ, 0 ≤ Mρ ∧ ∀ x,
    ∫⁻ v, bobylevSupQE g x v ≤ ENNReal.ofReal (Mρ ^ 2) := by
  obtain ⟨Mρ, hMρ⟩ := hg.dens
  refine ⟨max Mρ 0, le_max_right _ _, fun x => ?_⟩
  rw [hg.qE_lintegral, ENNReal.ofReal_pow (le_max_right _ _)]
  exact pow_le_pow_left' ((hMρ x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) 2

end BobylevSupSlice

/-! ### Gaussian averages in velocity -/

/-- The normalised Gaussian `(b/π)^{3/2} e^{-b|u|²}`. -/
def bobylevSupMol (b : ℝ) (u : Vel) : ℝ := ((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-b * ‖u‖ ^ 2)

private theorem bobylevSup_mol_nonneg {b : ℝ} (hb : 0 < b) (u : Vel) : 0 ≤ bobylevSupMol b u := by
  unfold bobylevSupMol; positivity

private theorem bobylevSup_mol_le {b : ℝ} (hb : 0 < b) (u : Vel) :
    bobylevSupMol b u ≤ ((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹ := by
  unfold bobylevSupMol
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.exp_le_one_iff]
  have := sq_nonneg ‖u‖
  nlinarith

private theorem bobylevSup_mol_cont (b : ℝ) : Continuous (bobylevSupMol b) := by
  unfold bobylevSupMol; fun_prop

private theorem bobylevSup_mol_integrable {b : ℝ} (hb : 0 < b) : Integrable (bobylevSupMol b) :=
  (bobylevSup_gauss_integrable hb).const_mul _

private theorem bobylevSup_mol_integral {b : ℝ} (hb : 0 < b) : ∫ u, bobylevSupMol b u = 1 := by
  unfold bobylevSupMol
  rw [integral_const_mul, bobylevSup_gauss_integral hb, inv_mul_cancel₀ (by positivity)]

/-- `(b/π)^{3/2} π^{3/2} ≤ b²` for `b ≥ 1`. -/
private theorem bobylevSup_mol_const_le {b : ℝ} (hb : 1 ≤ b) :
    ((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹ * Real.pi ^ (3 / 2 : ℝ) ≤ b ^ 2 := by
  have hb0 : 0 < b := by linarith
  rw [Real.div_rpow Real.pi_pos.le hb0.le, inv_div, div_mul_cancel₀ _ (by positivity)]
  calc b ^ (3 / 2 : ℝ) ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    _ = b ^ 2 := by norm_cast

/-- Gaussian tails: `∫_{|u - v₀| ≥ r} γ_b(u - v₀) du ≤ b² e^{-(b-1)r²}`. -/
private theorem bobylevSup_mol_tail {b r : ℝ} (hb : 1 ≤ b) (hr : 0 < r) (v₀ : Vel) :
    ∫⁻ v in (Metric.ball v₀ r)ᶜ, ENNReal.ofReal (bobylevSupMol b (v - v₀)) ≤
      ENNReal.ofReal (b ^ 2 * Real.exp (-(b - 1) * r ^ 2)) := by
  have hb0 : 0 < b := by linarith
  set Cm := ((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹ with hCm
  have hpt : ∀ v ∈ (Metric.ball v₀ r)ᶜ, bobylevSupMol b (v - v₀) ≤
      Cm * Real.exp (-(b - 1) * r ^ 2) * Real.exp (-1 * ‖v - v₀‖ ^ 2) := by
    intro v hv
    have hd : r ≤ ‖v - v₀‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    unfold bobylevSupMol
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : r ^ 2 ≤ ‖v - v₀‖ ^ 2 := pow_le_pow_left₀ hr.le hd 2
    nlinarith
  have hint : Integrable (fun v : Vel => Cm * Real.exp (-(b - 1) * r ^ 2) *
      Real.exp (-1 * ‖v - v₀‖ ^ 2)) :=
    ((bobylevSup_gauss_integrable one_pos).comp_sub_right v₀).const_mul _
  calc ∫⁻ v in (Metric.ball v₀ r)ᶜ, ENNReal.ofReal (bobylevSupMol b (v - v₀))
      ≤ ∫⁻ v in (Metric.ball v₀ r)ᶜ, ENNReal.ofReal (Cm * Real.exp (-(b - 1) * r ^ 2) *
          Real.exp (-1 * ‖v - v₀‖ ^ 2)) :=
        setLIntegral_mono (by fun_prop) fun v hv => ENNReal.ofReal_le_ofReal (hpt v hv)
    _ ≤ ∫⁻ v, ENNReal.ofReal (Cm * Real.exp (-(b - 1) * r ^ 2) *
          Real.exp (-1 * ‖v - v₀‖ ^ 2)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Cm * Real.exp (-(b - 1) * r ^ 2) * Real.pi ^ (3 / 2 : ℝ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => by positivity),
          integral_const_mul, integral_sub_right_eq_self (fun v => Real.exp (-1 * ‖v‖ ^ 2)) v₀,
          bobylevSup_gauss_integral one_pos, div_one]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := bobylevSup_mol_const_le hb
        calc Cm * Real.exp (-(b - 1) * r ^ 2) * Real.pi ^ (3 / 2 : ℝ)
            = (Cm * Real.pi ^ (3 / 2 : ℝ)) * Real.exp (-(b - 1) * r ^ 2) := by ring
          _ ≤ b ^ 2 * Real.exp (-(b - 1) * r ^ 2) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- `(n+1)² e^{-n r²} → 0`. -/
private theorem bobylevSup_tail_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * Real.exp (-(((n : ℝ) + 1) - 1) * r ^ 2)) atTop
      (𝓝 0) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hy : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hr2
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hy
  have h1 := h0.const_mul (Real.exp (r ^ 2) / r ^ 4)
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp]
  have hr4 : r ^ 4 ≠ 0 := by positivity
  rw [show ((n : ℝ) + 1 - 1) = n by ring]
  rw [mul_pow, show (r ^ 2) ^ 2 = r ^ 4 by ring]
  field_simp
  rw [← Real.exp_add]
  congr 1; ring

/-- The Gaussian velocity average `h_b(x) = ∫ Q⁺(g,g)(x,v) γ_b(v - v₀) dv`. -/
def bobylevSupHb (g : Vel → Vel → ℝ) (b : ℝ) (v₀ x : Vel) : ℝ≥0∞ :=
  ∫⁻ v, bobylevSupQE g x v * ENNReal.ofReal (bobylevSupMol b (v - v₀))

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

private theorem hb_le (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (v₀ : Vel) :
    ∃ C : ℝ, ∀ x, bobylevSupHb g b v₀ x ≤ ENNReal.ofReal C := by
  obtain ⟨Mρ, _, hMρ⟩ := hg.qE_lintegral_le
  refine ⟨((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹ * Mρ ^ 2, fun x => ?_⟩
  calc bobylevSupHb g b v₀ x ≤ ∫⁻ v, bobylevSupQE g x v *
        ENNReal.ofReal (((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹) :=
        lintegral_mono fun v => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (bobylevSup_mol_le hb _))
    _ = (∫⁻ v, bobylevSupQE g x v) * ENNReal.ofReal (((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹) :=
        lintegral_mul_const _ (hg.qE_measurable.comp (measurable_const.prodMk measurable_id))
    _ ≤ ENNReal.ofReal (Mρ ^ 2) * ENNReal.ofReal (((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹) :=
        mul_le_mul' (hMρ x) le_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

private theorem hb_lsc (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (v₀ : Vel) :
    LowerSemicontinuous (bobylevSupHb g b v₀) := by
  have heq : bobylevSupHb g b v₀ = fun x =>
      ⨆ n : ℕ, ∫⁻ v, bobylevSup_qn g n x v * ENNReal.ofReal (bobylevSupMol b (v - v₀)) := by
    funext x
    unfold bobylevSupHb
    simp_rw [hg.qE_iSup, ENNReal.iSup_mul]
    refine lintegral_iSup (fun n => ?_) (fun m n hmn v => ?_)
    · exact ((hg.qn_cont n).comp (continuous_const.prodMk continuous_id)).measurable.mul
        (ENNReal.measurable_ofReal.comp ((bobylevSup_mol_cont b).comp
          (continuous_id.sub continuous_const)).measurable)
    · exact mul_le_mul' (qn_mono x v hmn) le_rfl
  rw [heq]
  refine lowerSemicontinuous_iSup fun n => Continuous.lowerSemicontinuous ?_
  obtain ⟨C, hC0, hC⟩ := hg.qn_bdd n
  set F : Vel → Vel → ℝ := fun x v =>
    (∫ z in bobylevSup_ball n, bobylevSupGt g x v z ∂collisionMeasure) * bobylevSupMol b (v - v₀) with hF
  have hFc : Continuous (fun p : Vel × Vel => ∫ z in bobylevSup_ball n, bobylevSupGt g p.1 p.2 z
      ∂collisionMeasure) :=
    continuous_parametric_integral_of_continuous
      (f := fun (p : Vel × Vel) z => bobylevSupGt g p.1 p.2 z) hg.gt_cont (bobylevSup_ball_compact n)
  have hF0 : ∀ x v, 0 ≤ ∫ z in bobylevSup_ball n, bobylevSupGt g x v z ∂collisionMeasure := fun x v =>
    setIntegral_nonneg (bobylevSup_ball_meas n) fun z _ => hg.gt_nonneg x v z
  have hmolc : Continuous (fun v : Vel => bobylevSupMol b (v - v₀)) :=
    (bobylevSup_mol_cont b).comp (continuous_id.sub continuous_const)
  have hbound : Integrable (fun v : Vel => C * bobylevSupMol b (v - v₀)) :=
    ((bobylevSup_mol_integrable hb).comp_sub_right v₀).const_mul C
  have hFi : ∀ x, Integrable (F x) := fun x =>
    hbound.mono' ((hFc.comp (continuous_const.prodMk continuous_id)).mul
      hmolc).aestronglyMeasurable (ae_of_all _ fun v => by
        rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 x v),
          abs_of_nonneg (bobylevSup_mol_nonneg hb _)]
        exact mul_le_mul_of_nonneg_right (hC x v) (bobylevSup_mol_nonneg hb _))
  have heq2 : (fun x => ∫⁻ v, bobylevSup_qn g n x v * ENNReal.ofReal (bobylevSupMol b (v - v₀))) =
      fun x => ENNReal.ofReal (∫ v, F x v) := by
    funext x
    rw [ofReal_integral_eq_lintegral_ofReal (hFi x) (ae_of_all _ fun v =>
      mul_nonneg (hF0 x v) (bobylevSup_mol_nonneg hb _))]
    refine lintegral_congr fun v => ?_
    rw [hg.qn_eq, hF, ENNReal.ofReal_mul (hF0 x v)]
  rw [heq2]
  refine ENNReal.continuous_ofReal.comp (continuous_of_dominated
    (bound := fun v => C * bobylevSupMol b (v - v₀)) (fun x => (hFi x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun v => ?_) hbound (ae_of_all _ fun v => ?_))
  · rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 x v),
      abs_of_nonneg (bobylevSup_mol_nonneg hb _)]
    exact mul_le_mul_of_nonneg_right (hC x v) (bobylevSup_mol_nonneg hb _)
  · exact (hFc.comp (continuous_id.prodMk continuous_const)).mul continuous_const

private theorem hb_measurable (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (v₀ : Vel) :
    Measurable (bobylevSupHb g b v₀) :=
  (hg.hb_lsc hb v₀).measurable

private theorem qE_periodic (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v) (x v : Vel)
    (k : Lattice) : bobylevSupQE g (x + lat k) v = bobylevSupQE g x v := by
  unfold bobylevSupQE bobylevSupGt
  simp_rw [hper]

private theorem hb_periodic (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v) (b : ℝ) (v₀ x : Vel)
    (k : Lattice) : bobylevSupHb g b v₀ (x + lat k) = bobylevSupHb g b v₀ x := by
  unfold bobylevSupHb
  simp_rw [qE_periodic hper]

/-- The approximate identity: a bound on the Gaussian averages at `x₀` for
`b = n + 1 → ∞` bounds the gain at `(x₀, v₀)`, by lower semicontinuity. -/
theorem approx (hg : BobylevSupSlice g) {x₀ v₀ : Vel} {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ n : ℕ, bobylevSupHb g ((n : ℝ) + 1) v₀ x₀ ≤ ENNReal.ofReal S) :
    bobylevSupQE g x₀ v₀ ≤ ENNReal.ofReal S := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hctop : c ≠ ⊤ := ne_top_of_lt hc2
  have hv : ∀ᶠ v in 𝓝 v₀, c < bobylevSupQE g x₀ v :=
    ((continuous_const.prodMk continuous_id).tendsto v₀).eventually
      (hg.qE_lsc (x₀, v₀) c hc2)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hv
  have hqm : Measurable (fun v => bobylevSupQE g x₀ v) :=
    hg.qE_measurable.comp (measurable_const.prodMk measurable_id)
  have hstep : ∀ n : ℕ, c.toReal ≤ S + c.toReal *
      (((n : ℝ) + 1) ^ 2 * Real.exp (-(((n : ℝ) + 1) - 1) * r ^ 2)) := by
    intro n
    set b : ℝ := (n : ℝ) + 1 with hbdef
    have hb1 : 1 ≤ b := by have := n.cast_nonneg (α := ℝ); linarith
    have hb0 : 0 < b := by linarith
    have hmm : Measurable (fun v : Vel => ENNReal.ofReal (bobylevSupMol b (v - v₀))) :=
      ENNReal.measurable_ofReal.comp ((bobylevSup_mol_cont b).comp
        (continuous_id.sub continuous_const)).measurable
    have hone : ∫⁻ v, ENNReal.ofReal (bobylevSupMol b (v - v₀)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((bobylevSup_mol_integrable hb0).comp_sub_right v₀)
        (ae_of_all _ fun v => bobylevSup_mol_nonneg hb0 _),
        integral_sub_right_eq_self (bobylevSupMol b) v₀, bobylevSup_mol_integral hb0, ENNReal.ofReal_one]
    have hsplit := lintegral_add_compl (μ := volume) (fun v => ENNReal.ofReal (bobylevSupMol b (v - v₀)))
      (s := Metric.ball v₀ r) measurableSet_ball
    rw [hone] at hsplit
    have htail := bobylevSup_mol_tail hb1 hr v₀
    have hin : c * ∫⁻ v in Metric.ball v₀ r, ENNReal.ofReal (bobylevSupMol b (v - v₀)) ≤
        ENNReal.ofReal S := by
      rw [← lintegral_const_mul _ hmm]
      refine le_trans ?_ (hS n)
      refine (setLIntegral_mono (hqm.mul hmm) fun v hv => ?_).trans
        (setLIntegral_le_lintegral _ _)
      exact mul_le_mul' (hball (by simpa [Metric.mem_ball] using hv)).le le_rfl
    have hc : c ≤ ENNReal.ofReal S + c * ENNReal.ofReal (b ^ 2 * Real.exp (-(b - 1) * r ^ 2)) := by
      calc c = c * 1 := (mul_one c).symm
        _ = c * ((∫⁻ v in Metric.ball v₀ r, ENNReal.ofReal (bobylevSupMol b (v - v₀))) +
            ∫⁻ v in (Metric.ball v₀ r)ᶜ, ENNReal.ofReal (bobylevSupMol b (v - v₀))) := by
            rw [hsplit]
        _ = c * (∫⁻ v in Metric.ball v₀ r, ENNReal.ofReal (bobylevSupMol b (v - v₀))) +
            c * ∫⁻ v in (Metric.ball v₀ r)ᶜ, ENNReal.ofReal (bobylevSupMol b (v - v₀)) := mul_add _ _ _
        _ ≤ _ := add_le_add hin (mul_le_mul' le_rfl htail)
    have hε : 0 ≤ b ^ 2 * Real.exp (-(b - 1) * r ^ 2) := by positivity
    have := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top hctop ENNReal.ofReal_ne_top⟩) hc
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hctop ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hS0, ENNReal.toReal_ofReal hε] at this
  have hlim : Tendsto (fun n : ℕ => S + c.toReal *
      (((n : ℝ) + 1) ^ 2 * Real.exp (-(((n : ℝ) + 1) - 1) * r ^ 2))) atTop (𝓝 S) := by
    have := ((bobylevSup_tail_tendsto hr).const_mul c.toReal).const_add S
    rwa [mul_zero, add_zero] at this
  have hcS : c.toReal ≤ S := ge_of_tendsto' hlim hstep
  have : c ≤ ENNReal.ofReal S := by
    rw [← ENNReal.ofReal_toReal hctop]; exact ENNReal.ofReal_le_ofReal hcS
  exact absurd hc1 (not_lt.mpr this)

end BobylevSupSlice

/-! ### The real gain and its Fourier coefficients -/

/-- The gain `Q⁺(g,g)(x,v)` as a real number. -/
def bobylevSupQ (g : Vel → Vel → ℝ) (x v : Vel) : ℝ := (bobylevSupQE g x v).toReal

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

/-- The real gain is non-negative. -/
theorem Q_nonneg {x v : Vel} : 0 ≤ bobylevSupQ g x v := ENNReal.toReal_nonneg

/-- The real gain is jointly measurable. -/
theorem Q_meas (hg : BobylevSupSlice g) : Measurable (fun p : Vel × Vel => bobylevSupQ g p.1 p.2) :=
  hg.qE_measurable.ennreal_toReal

/-- The real gain is integrable over the unit cell times velocity space. -/
theorem Q_phase_integrable (hg : BobylevSupSlice g) :
    Integrable (fun z : Vel × Vel => bobylevSupQ g z.1 z.2) phase := by
  obtain ⟨Mρ, _, hMρ⟩ := hg.qE_lintegral_le
  have : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact gronwall_cell_finite⟩
  refine ⟨hg.Q_meas.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ z, ‖bobylevSupQ g z.1 z.2‖ₑ ∂phase ≤ ∫⁻ z, bobylevSupQE g z.1 z.2 ∂phase := by
        refine lintegral_mono fun z => ?_
        rw [Real.eNorm_of_nonneg Q_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ x, ∫⁻ v, bobylevSupQE g x v ∂volume ∂(volume.restrict cell) :=
        lintegral_prod _ hg.qE_measurable.aemeasurable
    _ ≤ ∫⁻ _x, ENNReal.ofReal (Mρ ^ 2) ∂(volume.restrict cell) := lintegral_mono fun x => hMρ x
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The real Gaussian average. -/
private theorem hb_toReal (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (v₀ x : Vel) :
    (bobylevSupHb g b v₀ x).toReal = ∫ v, bobylevSupQ g x v * bobylevSupMol b (v - v₀) := by
  obtain ⟨C, hC⟩ := hg.hb_le hb v₀
  have hm : Measurable (fun v => bobylevSupQE g x v * ENNReal.ofReal (bobylevSupMol b (v - v₀))) :=
    (hg.qE_measurable.comp (measurable_const.prodMk measurable_id)).mul
      (ENNReal.measurable_ofReal.comp ((bobylevSup_mol_cont b).comp
        (continuous_id.sub continuous_const)).measurable)
  have hfin : ∀ᵐ v, bobylevSupQE g x v * ENNReal.ofReal (bobylevSupMol b (v - v₀)) < ⊤ :=
    ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC x))
  unfold bobylevSupHb
  rw [← integral_toReal hm.aemeasurable hfin]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (bobylevSup_mol_nonneg hb _)]
  rfl

/-- The spatial Fourier coefficients of the Gaussian averages are bounded by the
`L¹_η` norms of the phase coefficients of the gain. -/
private theorem hb_coef (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (v₀ : Vel) (k : Lattice) :
    ENNReal.ofReal ‖bobylevSupCoef (fun y => (bobylevSupHb g b v₀ (WithLp.toLp 2 y)).toReal) k‖ ≤
      ∫⁻ η, ‖fourierSlice (bobylevSupQ g) k η‖ₑ := by
  set β : ℝ := 1 / (4 * b) with hβ
  have hβ0 : 0 < β := by positivity
  set Cb : ℝ := (Real.pi / b) ^ (3 / 2 : ℝ) with hCb
  set Cβ : ℝ := (Real.pi / β) ^ (3 / 2 : ℝ) with hCβ
  have hC1 : 1 ≤ Cb * Cβ := by
    rw [hCb, hCβ, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.one_le_rpow ?_ (by norm_num)
    have : Real.pi / b * (Real.pi / β) = 4 * Real.pi ^ 2 := by rw [hβ]; field_simp
    rw [this]; nlinarith [Real.two_le_pi]
  have hC0 : 0 < Cb * Cβ := by linarith
  set F : (Vel × Vel) → Vel → ℂ := fun z η => bobylevSupEk k z.1 * (bobylevSupQ g z.1 z.2 : ℂ) *
    ((Real.exp (-β * ‖η‖ ^ 2) : ℂ) * Complex.exp (-((⟪η, z.2 - v₀⟫ : ℝ) : ℂ) * Complex.I))
    with hF
  have hFm : Measurable (fun p : (Vel × Vel) × Vel => F p.1 p.2) := by
    have h1 : Measurable (fun p : (Vel × Vel) × Vel => (bobylevSupQ g p.1.1 p.1.2 : ℂ)) :=
      Complex.measurable_ofReal.comp (hg.Q_meas.comp measurable_fst)
    have h2 : Continuous (fun p : (Vel × Vel) × Vel => bobylevSupEk k p.1.1) :=
      (bobylevSup_ek_continuous k).comp (continuous_fst.comp continuous_fst)
    have h3 : Continuous (fun p : (Vel × Vel) × Vel => (Real.exp (-β * ‖p.2‖ ^ 2) : ℂ) *
        Complex.exp (-((⟪p.2, p.1.2 - v₀⟫ : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact (h2.measurable.mul h1).mul h3.measurable
  have hFi : Integrable (fun p : (Vel × Vel) × Vel => F p.1 p.2) (phase.prod volume) := by
    refine (hg.Q_phase_integrable.mul_prod (bobylevSup_gauss_integrable hβ0)).mono'
      hFm.aestronglyMeasurable (ae_of_all _ fun p => le_of_eq ?_)
    simp only [hF, norm_mul, bobylevSup_norm_ek, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Q_nonneg, abs_of_pos (Real.exp_pos _)]
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- the velocity identity
  have hpt : ∀ z : Vel × Vel, bobylevSupEk k z.1 *
      ((bobylevSupQ g z.1 z.2 * bobylevSupMol b (z.2 - v₀) : ℝ) : ℂ) =
      (((Cb * Cβ)⁻¹ : ℝ) : ℂ) * ∫ η, F z η := by
    intro z
    simp only [hF]
    rw [integral_const_mul, bobylevSup_gauss_ft hβ0]
    have he : ‖z.2 - v₀‖ ^ 2 / (4 * β) = b * ‖z.2 - v₀‖ ^ 2 := by rw [hβ]; field_simp
    rw [he, bobylevSupMol]
    have h1 : ((Cb : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h2 : ((Cβ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← hCb, ← hCβ]
    push_cast
    field_simp
  -- the phase identity
  have hph : ∀ η : Vel, ∫ z, F z η ∂phase = ((Real.exp (-β * ‖η‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (((⟪η, v₀⟫ : ℝ) : ℂ) * Complex.I) * fourierSlice (bobylevSupQ g) k η := by
    intro η
    unfold fourierSlice
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hF, bobylevSupEk]
    have : Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ : ℝ)) : ℂ) * Complex.I) *
        Complex.exp (-((⟪η, z.2 - v₀⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((⟪η, v₀⟫ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, inner_sub_right]
      congr 1; push_cast; ring
    calc _ = (Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ : ℝ)) : ℂ) * Complex.I) *
          Complex.exp (-((⟪η, z.2 - v₀⟫ : ℝ) : ℂ) * Complex.I)) *
          ((Real.exp (-β * ‖η‖ ^ 2) : ℂ) * (bobylevSupQ g z.1 z.2 : ℂ)) := by ring
      _ = _ := by rw [this]; push_cast; ring
  -- the chain
  have hcoef : bobylevSupCoef (fun y => (bobylevSupHb g b v₀ (WithLp.toLp 2 y)).toReal) k =
      (((Cb * Cβ)⁻¹ : ℝ) : ℂ) * ∫ η, ∫ z, F z η ∂phase := by
    have hint1 : Integrable (fun z : Vel × Vel => bobylevSupEk k z.1 *
        ((bobylevSupQ g z.1 z.2 * bobylevSupMol b (z.2 - v₀) : ℝ) : ℂ)) phase := by
      refine (hg.Q_phase_integrable.mul_const (((Real.pi / b) ^ (3 / 2 : ℝ))⁻¹)).mono' ?_
        (ae_of_all _ fun z => ?_)
      · exact ((bobylevSup_ek_continuous k).measurable.comp measurable_fst).mul
          (Complex.measurable_ofReal.comp (hg.Q_meas.mul ((bobylevSup_mol_cont b).comp
            (continuous_snd.sub continuous_const)).measurable)) |>.aestronglyMeasurable
      · rw [norm_mul, bobylevSup_norm_ek, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg Q_nonneg, abs_of_nonneg (bobylevSup_mol_nonneg hb _)]
        exact mul_le_mul_of_nonneg_left (bobylevSup_mol_le hb _) Q_nonneg
    rw [bobylevSup_coef_eq_cell (fun x => (bobylevSupHb g b v₀ x).toReal), ← integral_integral_swap hFi,
      ← integral_const_mul]
    simp_rw [← hpt]
    rw [integral_prod _ hint1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [integral_const_mul, integral_complex_ofReal, hg.hb_toReal hb]
  rw [hcoef, ofReal_norm, eNorm_mul]
  have h1 : ‖(((Cb * Cβ)⁻¹ : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hC0)]
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hC1)
  calc _ ≤ 1 * ‖∫ η, ∫ z, F z η ∂phase‖ₑ := mul_le_mul' h1 le_rfl
    _ = ‖∫ η, ∫ z, F z η ∂phase‖ₑ := one_mul _
    _ ≤ ∫⁻ η, ‖∫ z, F z η ∂phase‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
        refine lintegral_mono fun η => ?_
        rw [hph, eNorm_mul, eNorm_mul]
        have ha : ‖((Real.exp (-β * ‖η‖ ^ 2) : ℝ) : ℂ)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
          have := sq_nonneg ‖η‖; nlinarith
        have hb' : ‖Complex.exp (((⟪η, v₀⟫ : ℝ) : ℂ) * Complex.I)‖ₑ = 1 := by
          rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
        rw [hb', mul_one]
        calc _ ≤ 1 * ‖fourierSlice (bobylevSupQ g) k η‖ₑ := mul_le_mul' ha le_rfl
          _ = _ := one_mul _

end BobylevSupSlice

/-! ### Fourier inversion of the gain -/

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

/-- §5.3, Fourier inversion of the gain: if the phase coefficients of
`Q⁺(g,g)` satisfy `‖Q̂⁺_k‖_{L¹_η} ≤ A_k` with `A` summable, then
`Q⁺(g,g) ≤ ∑ A_k` everywhere. -/
theorem gain_inversion (hg : BobylevSupSlice g) (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v)
    {A : Lattice → ℝ} (hA0 : ∀ k, 0 ≤ A k) (hAs : Summable A)
    (hA : ∀ k, ∫⁻ η, ‖fourierSlice (bobylevSupQ g) k η‖ₑ ≤ ENNReal.ofReal (A k)) (x v : Vel) :
    bobylevSupQ g x v ≤ ∑' k, A k := by
  classical
  set S := ∑' k, A k with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg hA0
  suffices h : bobylevSupQE g x v ≤ ENNReal.ofReal S from ENNReal.toReal_le_of_le_ofReal hS0 h
  refine hg.approx hS0 fun n => ?_
  set b : ℝ := (n : ℝ) + 1
  have hb : 0 < b := by have := n.cast_nonneg (α := ℝ); linarith
  set hR : (Fin 3 → ℝ) → ℝ := fun y => (bobylevSupHb g b v (WithLp.toLp 2 y)).toReal with hRdef
  obtain ⟨C, hC⟩ := hg.hb_le hb v
  have hRm : Measurable hR :=
    (hg.hb_measurable hb v).ennreal_toReal.comp (PiLp.continuous_toLp 2 _).measurable
  have hRb : ∀ y, |hR y| ≤ max C 0 := fun y => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      ((hC _).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  set s : Lattice → ℝ := fun k => if k = 0 then 0 else A k with hs
  have hs0 : ∀ k, 0 ≤ s k := fun k => by
    by_cases hk : k = 0
    · simp [hs, hk]
    · simp only [hs, hk, ite_false]; exact hA0 k
  have hss : Summable s := hAs.of_nonneg_of_le hs0 fun k => by
    by_cases hk : k = 0
    · simp only [hs, hk, ite_true]; exact hA0 0
    · simp [hs, hk]
  have hcoefA : ∀ k, ‖bobylevSupCoef hR k‖ ≤ A k := fun k =>
    (ENNReal.ofReal_le_ofReal_iff (hA0 k)).mp ((hg.hb_coef hb v k).trans (hA k))
  have hae := bobylevSup_fourier_ae hRm hRb hs0 hss fun k hk => by
    simp only [hs, hk, ite_false]; exact hcoefA k
  have hsum : (bobylevSupCoef hR 0).re + ∑' k, s k ≤ S := by
    rw [hSdef, hAs.tsum_eq_add_tsum_ite 0]
    have h1 : (bobylevSupCoef hR 0).re ≤ A 0 :=
      (Complex.re_le_norm _).trans (hcoefA 0)
    have h2 : ∑' k, s k = ∑' k, (if k = 0 then 0 else A k) := rfl
    linarith
  -- the bad set is open, periodic and null
  set U : Set (Fin 3 → ℝ) := {y | ENNReal.ofReal S < bobylevSupHb g b v (WithLp.toLp 2 y)} with hU
  have hUo : IsOpen U :=
    ((hg.hb_lsc hb v).isOpen_preimage (ENNReal.ofReal S)).preimage (PiLp.continuous_toLp 2 _)
  have hUper : ∀ (k : Fin 3 → ℤ) (y : Fin 3 → ℝ), y ∈ U → (y + fun i => (k i : ℝ)) ∈ U := by
    intro k y hy
    have : WithLp.toLp 2 (y + fun i => (k i : ℝ)) = WithLp.toLp 2 y + lat k := by
      ext i; simp [lat_apply]
    simp only [hU, mem_ofPred_eq] at hy ⊢
    rwa [this, hb_periodic hper]
  have hcube : volume (U ∩ gronwallCube) = 0 := by
    rw [ae_restrict_iff' bobylevSup_cube_meas, ae_iff] at hae
    refine measure_mono_null (fun y hy => ?_) hae
    simp only [mem_ofPred_eq, not_imp, not_le]
    refine ⟨hy.2, ?_⟩
    have hy1 : ENNReal.ofReal S < bobylevSupHb g b v (WithLp.toLp 2 y) := hy.1
    have hfin : bobylevSupHb g b v (WithLp.toLp 2 y) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC _)
    have : S < hR y := by
      rw [hRdef]
      exact (ENNReal.ofReal_lt_iff_lt_toReal hS0 hfin).mp hy1
    have h3 := le_abs_self (hR y - (bobylevSupCoef hR 0).re)
    linarith
  have hempty := bobylevSup_open_periodic_empty hUo hUper hcube
  by_contra hlt
  rw [not_le] at hlt
  have hmem : WithLp.ofLp x ∈ U := by
    simp only [hU, mem_ofPred_eq, WithLp.toLp_ofLp]
    exact hlt
  rw [hempty] at hmem
  exact hmem

end BobylevSupSlice

/-- The gain with the constant kernel is `bobylevSupQ` of the slice. -/
theorem bobylevSup_gain_eq_Q {G : Gas} {t : ℝ} (hg : BobylevSupSlice (G t)) (x v : Vel) :
    gain κ G G t x v = bobylevSupQ (G t) x v := by
  have h : ∀ z : CollisionSpace, gainTerm κ (G t x) (G t x) v z = bobylevSupGt (G t) x v z := by
    intro z
    simp [gainTerm, bobylevSupGt, κ, Kernel.constant]
  unfold gain bobylevSupQ bobylevSupQE
  simp_rw [h]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => hg.gt_nonneg x v z)
    (hg.gt_cont_z x v).aestronglyMeasurable

end BoltzmannBlowup.Torus
