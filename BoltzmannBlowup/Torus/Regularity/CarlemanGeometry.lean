module

public import BoltzmannBlowup.Torus.Regularity.CarlemanDiff
public import BoltzmannBlowup.Torus.Regularity.CarlemanFastRep

/-!
# Scaled geometry of Carleman's frame (§3.2, `eq:carl`)

In the frame of `Regularity.CarlemanFastRep` the kernel, the partition between the
two outgoing offsets and the slower offset are, after scaling by `λ = |ũ|`,
smooth functions of `(â, s/λ, c/λ)` on the open set `‖â‖ > 1/2`, where
`c/λ` enters through the smooth clamp `carlemanClamp` (the identity on
`‖w‖ ≤ 1/8`, with values of norm `≤ 1/5`). Their derivatives are bounded on
the compact set `‖â‖ = 1`, `‖s/λ‖ ≤ 3`, `‖c/λ‖ ≤ 1/8` (`carleman_geo_bound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The smooth partition `Θ(t) + Θ(-t) = 1`, zero for `t ≤ -1/2`. -/
def carlemanTheta (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1 / 2) /
    (Real.smoothTransition (t + 1 / 2) + Real.smoothTransition (1 / 2 - t))

/-- The denominator of `Θ` is positive. -/
private theorem carlemanTheta_denom_pos (t : ℝ) :
    0 < Real.smoothTransition (t + 1 / 2) + Real.smoothTransition (1 / 2 - t) := by
  rcases le_or_gt t 0 with h | h
  · exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.pos_of_pos (by linarith))
  · exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
      (Real.smoothTransition.nonneg _)

/-- `Θ` is smooth. -/
theorem carlemanTheta_contDiff : ContDiff ℝ 8 carlemanTheta := by
  unfold carlemanTheta
  have hs : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  refine ContDiff.div (hs.comp (by fun_prop)) ((hs.comp (by fun_prop)).add (hs.comp (by fun_prop)))
    fun t => (carlemanTheta_denom_pos t).ne'

/-- The partition property. -/
theorem carlemanTheta_add_neg (t : ℝ) : carlemanTheta t + carlemanTheta (-t) = 1 := by
  unfold carlemanTheta
  have h := carlemanTheta_denom_pos t
  have e1 : -t + 1 / 2 = 1 / 2 - t := by ring
  have e2 : 1 / 2 - -t = t + 1 / 2 := by ring
  rw [e1, e2, add_comm (Real.smoothTransition (1 / 2 - t)), ← add_div, div_self h.ne']

/-- `Θ` vanishes for `t ≤ -1/2`. -/
theorem carlemanTheta_eq_zero {t : ℝ} (ht : t ≤ -1 / 2) : carlemanTheta t = 0 := by
  unfold carlemanTheta
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

/-- `Θ` is nonnegative. -/
theorem carlemanTheta_nonneg (t : ℝ) : 0 ≤ carlemanTheta t :=
  div_nonneg (Real.smoothTransition.nonneg _) (carlemanTheta_denom_pos t).le

/-- `Θ` is at most one. -/
theorem carlemanTheta_le_one (t : ℝ) : carlemanTheta t ≤ 1 := by
  unfold carlemanTheta
  rw [div_le_one (carlemanTheta_denom_pos t)]
  linarith [Real.smoothTransition.nonneg (1 / 2 - t)]

/-- The smooth clamp `w ↦ χ(64|w|²) w`. -/
def carlemanClamp (w : Vel) : Vel := Real.smoothTransition (2 - 64 * ‖w‖ ^ 2) • w

/-- The clamp is smooth. -/
private theorem carlemanClamp_contDiff : ContDiff ℝ 8 carlemanClamp := by
  unfold carlemanClamp
  have hs : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))).smul contDiff_id

/-- The clamp has norm at most `1/5`. -/
private theorem carlemanClamp_norm (w : Vel) : ‖carlemanClamp w‖ ≤ 1 / 5 := by
  unfold carlemanClamp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases le_or_gt 2 (64 * ‖w‖ ^ 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]; norm_num
  · have h1 : ‖w‖ ≤ 1 / 5 := by nlinarith [norm_nonneg w]
    calc Real.smoothTransition (2 - 64 * ‖w‖ ^ 2) * ‖w‖ ≤ 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
      _ ≤ 1 / 5 := by linarith

/-- The clamp is the identity on the ball of radius `1/8`. -/
theorem carlemanClamp_eq {w : Vel} (hw : ‖w‖ ≤ 1 / 8) : carlemanClamp w = w := by
  unfold carlemanClamp
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w]), one_smul]

/-- The clamp is measurable. -/
private theorem carlemanClamp_measurable : Measurable carlemanClamp := carlemanClamp_contDiff.continuous.measurable

/-- The scaled variables `(a, σ, w)`. -/
abbrev carlemanV3 := Vel × Vel × Vel

/-- The scaled fast offset `a - w` (with `w` clamped). -/
def carlemanEv (p : carlemanV3) : Vel := p.1 - carlemanClamp p.2.2

/-- The open set `‖a‖ > 1/2`. -/
def carlemanO : Set carlemanV3 := {p | 1 / 2 < ‖p.1‖}

/-- The domain `carlemanO` is open. -/
theorem carlemanO_open : IsOpen carlemanO := isOpen_lt continuous_const (by fun_prop)

/-- `Ev` is smooth. -/
theorem carlemanEv_contDiff : ContDiff ℝ 8 carlemanEv := by
  unfold carlemanEv
  exact contDiff_fst.sub (carlemanClamp_contDiff.comp (contDiff_snd.comp contDiff_snd))

/-- `|Ev| ≥ 1/4` on `carlemanO`. -/
theorem carlemanEv_norm_ge {p : carlemanV3} (hp : p ∈ carlemanO) : 1 / 4 ≤ ‖carlemanEv p‖ := by
  have h1 := carlemanClamp_norm p.2.2
  have h2 : ‖p.1‖ - ‖carlemanClamp p.2.2‖ ≤ ‖carlemanEv p‖ := norm_sub_norm_le _ _
  have : (1 : ℝ) / 2 < ‖p.1‖ := hp
  linarith

/-- `Ev` does not vanish on `carlemanO`. -/
theorem carlemanEv_ne {p : carlemanV3} (hp : p ∈ carlemanO) : carlemanEv p ≠ 0 := by
  intro h
  have := carlemanEv_norm_ge hp
  rw [h, norm_zero] at this
  linarith

/-- On `carlemanO`, the first component has positive inner product with `N(Ev)`. -/
theorem carlemanO_inner_pos {p : carlemanV3} (hp : p ∈ carlemanO) : 0 < ⟪p.1, carlemanN (carlemanEv p)⟫ := by
  have hE := carlemanEv_ne hp
  have ha : (1 : ℝ) / 2 < ‖p.1‖ := hp
  have hc := carlemanClamp_norm p.2.2
  unfold carlemanN
  rw [real_inner_smul_right]
  refine mul_pos (inv_pos.mpr (norm_pos_iff.mpr hE)) ?_
  unfold carlemanEv
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have : ⟪p.1, carlemanClamp p.2.2⟫ ≤ ‖p.1‖ * (1 / 5) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  nlinarith

/-- `g₁ = √(|a - w|² + |σ|²)`, the scaled `|v' - w'|`. -/
def carlemanG1 (p : carlemanV3) : ℝ := Real.sqrt (‖carlemanEv p‖ ^ 2 + ‖p.2.1‖ ^ 2)

/-- `g₂ = 1 / (|a - w| g₁)`, the scaled Carleman kernel. -/
def carlemanG2 (p : carlemanV3) : ℝ := (‖carlemanEv p‖ * carlemanG1 p)⁻¹

/-- `g₃ = Θ((|a-w|² - |σ|²)/(|a-w|² + |σ|²))`, the partition. -/
def carlemanG3 (p : carlemanV3) : ℝ :=
  carlemanTheta ((‖carlemanEv p‖ ^ 2 - ‖p.2.1‖ ^ 2) / (‖carlemanEv p‖ ^ 2 + ‖p.2.1‖ ^ 2))

/-- `g₄ = R(a, N(a - w)) σ`, the scaled slower offset. -/
def carlemanG4 (p : carlemanV3) : Vel := carlemanRot p.1 (carlemanN (carlemanEv p)) p.2.1

private theorem carleman_sq_pos {p : carlemanV3} (hp : p ∈ carlemanO) :
    0 < ‖carlemanEv p‖ ^ 2 + ‖p.2.1‖ ^ 2 := by
  have := norm_pos_iff.mpr (carlemanEv_ne hp)
  positivity

private theorem carleman_normE_contDiffAt {p : carlemanV3} (hp : p ∈ carlemanO) :
    ContDiffAt ℝ 8 (fun p => ‖carlemanEv p‖) p :=
  (contDiffAt_norm ℝ (carlemanEv_ne hp)).comp p carlemanEv_contDiff.contDiffAt

private theorem carleman_sum_contDiff :
    ContDiff ℝ 8 (fun p : carlemanV3 => ‖carlemanEv p‖ ^ 2 + ‖p.2.1‖ ^ 2) :=
  ((contDiff_norm_sq ℝ).comp carlemanEv_contDiff).add
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd))

/-- `g₁` is smooth on `carlemanO`. -/
private theorem carlemanG1_contDiffAt {p : carlemanV3} (hp : p ∈ carlemanO) : ContDiffAt ℝ 8 carlemanG1 p :=
  carleman_sum_contDiff.contDiffAt.sqrt (carleman_sq_pos hp).ne'

/-- `g₁` is positive on `carlemanO`. -/
private theorem carlemanG1_pos {p : carlemanV3} (hp : p ∈ carlemanO) : 0 < carlemanG1 p :=
  Real.sqrt_pos.mpr (carleman_sq_pos hp)

/-- `g₂` is smooth on `carlemanO`. -/
private theorem carlemanG2_contDiffAt {p : carlemanV3} (hp : p ∈ carlemanO) : ContDiffAt ℝ 8 carlemanG2 p :=
  ((carleman_normE_contDiffAt hp).mul (carlemanG1_contDiffAt hp)).inv
    (mul_pos (norm_pos_iff.mpr (carlemanEv_ne hp)) (carlemanG1_pos hp)).ne'

/-- `g₃` is smooth on `carlemanO`. -/
private theorem carlemanG3_contDiffAt {p : carlemanV3} (hp : p ∈ carlemanO) : ContDiffAt ℝ 8 carlemanG3 p := by
  have h1 : ContDiff ℝ 8 (fun p : carlemanV3 => ‖carlemanEv p‖ ^ 2 - ‖p.2.1‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp carlemanEv_contDiff).sub
      ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd))
  exact carlemanTheta_contDiff.contDiffAt.comp p
    (h1.contDiffAt.div carleman_sum_contDiff.contDiffAt (carleman_sq_pos hp).ne')

/-- Normalisation is smooth away from zero. -/
private theorem carlemanN_contDiffAt {w : Vel} (hw : w ≠ 0) : ContDiffAt ℝ 8 carlemanN w := by
  unfold carlemanN
  exact ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id

/-- `g₄` is smooth on `carlemanO`. -/
private theorem carlemanG4_contDiffAt {p : carlemanV3} (hp : p ∈ carlemanO) : ContDiffAt ℝ 8 carlemanG4 p := by
  have hN : ContDiffAt ℝ 8 (fun p => carlemanN (carlemanEv p)) p :=
    (carlemanN_contDiffAt (carlemanEv_ne hp)).comp p carlemanEv_contDiff.contDiffAt
  have ha : ContDiffAt ℝ 8 (fun p : carlemanV3 => p.1) p := contDiffAt_fst
  have hy : ContDiffAt ℝ 8 (fun p : carlemanV3 => p.2.1) p := (contDiff_fst.comp contDiff_snd).contDiffAt
  have hden : 1 + ⟪p.1, carlemanN (carlemanEv p)⟫ ≠ 0 := by
    have := carlemanO_inner_pos hp; linarith
  unfold carlemanG4 carlemanRot
  refine (hy.sub (((ha.add hN).inner ℝ hy).div (contDiffAt_const.add (ha.inner ℝ hN)) hden |>.smul
    (ha.add hN))).add ((contDiffAt_const.mul (ha.inner ℝ hy)).smul hN)

private theorem carleman_contDiffOn_of_at {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : carlemanV3 → G} (h : ∀ p ∈ carlemanO, ContDiffAt ℝ 8 g p) : ContDiffOn ℝ 8 g carlemanO :=
  fun p hp => (h p hp).contDiffWithinAt

/-- `g₁` is smooth on `carlemanO`. -/
theorem carlemanG1_contDiffOn : ContDiffOn ℝ 8 carlemanG1 carlemanO :=
  carleman_contDiffOn_of_at fun _ hp => carlemanG1_contDiffAt hp
/-- `g₂` is smooth on `carlemanO`. -/
theorem carlemanG2_contDiffOn : ContDiffOn ℝ 8 carlemanG2 carlemanO :=
  carleman_contDiffOn_of_at fun _ hp => carlemanG2_contDiffAt hp
/-- `g₃` is smooth on `carlemanO`. -/
theorem carlemanG3_contDiffOn : ContDiffOn ℝ 8 carlemanG3 carlemanO :=
  carleman_contDiffOn_of_at fun _ hp => carlemanG3_contDiffAt hp
/-- `g₄` is smooth on `carlemanO`. -/
theorem carlemanG4_contDiffOn : ContDiffOn ℝ 8 carlemanG4 carlemanO :=
  carleman_contDiffOn_of_at fun _ hp => carlemanG4_contDiffAt hp

/-- The compact set of scaled variables met on the support. -/
def carlemanK : Set carlemanV3 :=
  Metric.sphere (0 : Vel) 1 ×ˢ (Metric.closedBall (0 : Vel) 3 ×ˢ Metric.closedBall (0 : Vel) (1 / 8))

/-- `carlemanK` is compact. -/
theorem carlemanK_compact : IsCompact carlemanK :=
  (isCompact_sphere _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

/-- `carlemanK ⊆ carlemanO`. -/
theorem carlemanK_sub : carlemanK ⊆ carlemanO := fun p hp => by
  have : ‖p.1‖ = 1 := by simpa using hp.1
  show (1 : ℝ) / 2 < ‖p.1‖
  rw [this]; norm_num

/-- Uniform bounds for the derivatives of the scaled geometry on `carlemanK`. -/
theorem carleman_geo_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ 8, ∀ p ∈ carlemanK,
    ‖iteratedFDeriv ℝ i carlemanG1 p‖ ≤ C ∧ ‖iteratedFDeriv ℝ i carlemanG2 p‖ ≤ C ∧
    ‖iteratedFDeriv ℝ i carlemanG3 p‖ ≤ C ∧ ‖iteratedFDeriv ℝ i carlemanG4 p‖ ≤ C := by
  obtain ⟨C1, _, h1⟩ := carleman_bound_compact carlemanO_open carlemanG1_contDiffOn carlemanK_compact carlemanK_sub
  obtain ⟨C2, _, h2⟩ := carleman_bound_compact carlemanO_open carlemanG2_contDiffOn carlemanK_compact carlemanK_sub
  obtain ⟨C3, _, h3⟩ := carleman_bound_compact carlemanO_open carlemanG3_contDiffOn carlemanK_compact carlemanK_sub
  obtain ⟨C4, _, h4⟩ := carleman_bound_compact carlemanO_open carlemanG4_contDiffOn carlemanK_compact carlemanK_sub
  refine ⟨max (max C1 C2) (max (max C3 C4) 1), le_max_of_le_right (le_max_right _ _),
    fun i hi p hp => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h1 i hi p hp).trans (by simp)
  · exact (h2 i hi p hp).trans (by simp)
  · exact (h3 i hi p hp).trans (by simp)
  · exact (h4 i hi p hp).trans (by simp)

end BoltzmannBlowup.Torus
