module

public import BoltzmannBlowup.Torus.Regularity.CarlemanJet
public import BoltzmannBlowup.Torus.Regularity.GainNear

/-!
# The distant gain in Carleman's frame, in the moving frame (§3.2, `eq:dergain`)

For the far part `|q| ≥ 8V` of the truncated gain, differentiated at a
moving-frame point `w₀ = (y₀, v₀)`, we use Carleman's representation
`eq:carl` (2.5) (`carleman_integral_rep`) with the shift `c = (y - y₀)/τ` and the variables
`ω = (ũ, s)`: the faster outgoing velocity is `v + ũ - c`, at the
moving-frame point `(y₀ + τ ũ, v + ũ - c)` whose position is frozen, so the
phase derivatives act on it as `Z` derivatives only. The slower outgoing
velocity `v + |ũ| g₄` and the kernel depend on the phase point only through
the scaled shift `c/|ũ|` (the scaled geometry `carlemanG1 … carlemanG4` of
`Regularity.CarlemanGeometry`).

* `distantPhiF F G τ V n y₀ ũ y0 w`: the integrand, with the fast input `F` and
  the slow input `G`.
* `distantPhiF_contDiff`: it is `C⁸` in the phase point.
* `distantPhiF_eventually_zero`: it vanishes near phase points off the closed
  region `|σ|² ≤ 3|E|²`, `8V ≤ |q| ≤ 2(n+1)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The linear part of the scaled variables, `w ↦ (0, 0, w.1/(τ |ũ|))`. -/
def distantLp (τ' : ℝ) (u : Vel) : (Vel × Vel) →L[ℝ] carlemanV3 :=
  (0 : (Vel × Vel) →L[ℝ] Vel).prod ((0 : (Vel × Vel) →L[ℝ] Vel).prod
    ((‖u‖⁻¹ * τ'⁻¹) • ContinuousLinearMap.fst ℝ Vel Vel))

/-- The constant part of the scaled variables, `(â, y0/|ũ|, -y₀/(τ|ũ|))`. -/
def distantP0 (τ' : ℝ) (y₀ u y0 : Vel) : carlemanV3 :=
  (carlemanN u, ‖u‖⁻¹ • y0, -((‖u‖⁻¹ * τ'⁻¹) • y₀))

/-- The scaled variables `(â, y0/|ũ|, c/|ũ|)`, `c = (y - y₀)/τ`. -/
def distantPt (τ' : ℝ) (y₀ u y0 : Vel) (w : Vel × Vel) : carlemanV3 :=
  distantLp τ' u w + distantP0 τ' y₀ u y0

/-- The scaled variables explicitly. -/
theorem distantPt_eq (τ' : ℝ) (y₀ u y0 : Vel) (w : Vel × Vel) :
    distantPt τ' y₀ u y0 w = (carlemanN u, ‖u‖⁻¹ • y0, (‖u‖⁻¹ * τ'⁻¹) • (w.1 - y₀)) := by
  simp [distantPt, distantLp, distantP0, sub_eq_add_neg]

/-- The scaled variables lie in `carlemanO`. -/
theorem distantPt_mem_O {u : Vel} (hu : u ≠ 0) (τ' : ℝ) (y₀ y0 : Vel) (w : Vel × Vel) :
    distantPt τ' y₀ u y0 w ∈ carlemanO := by
  show (1 : ℝ) / 2 < ‖(distantPt τ' y₀ u y0 w).1‖
  rw [distantPt_eq, carlemanN_norm hu]
  norm_num

/-- The radial weight `χ_n(r) (1 - χ_V(r))` of the far part of the truncated gain. -/
def distantPsi (n : ℕ) (V r : ℝ) : ℝ :=
  Real.smoothTransition (2 - r / ((n : ℝ) + 1)) * (1 - Real.smoothTransition (2 - r / (8 * V)))

/-- The radial weight is the weight of `gainDerivPart`. -/
theorem distantPsi_eq (n : ℕ) (V : ℝ) (q : Vel) :
    gainRegCut n q * (1 - gainDerivCut V q) = distantPsi n V ‖q‖ := rfl

/-- The radial weight is smooth. -/
theorem distantPsi_contDiff (n : ℕ) (V : ℝ) : ContDiff ℝ 8 (distantPsi n V) := by
  have hs : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold distantPsi
  exact (hs.comp (contDiff_const.sub (contDiff_id.div_const _))).mul
    (contDiff_const.sub (hs.comp (contDiff_const.sub (contDiff_id.div_const _))))

/-- The radial weight vanishes on `r ≤ 8V`. -/
theorem distantPsi_eq_zero_of_le {n : ℕ} {V r : ℝ} (hV : 0 < V) (hr : r ≤ 8 * V) :
    distantPsi n V r = 0 := by
  unfold distantPsi
  have : r / (8 * V) ≤ 1 := (div_le_one (by positivity)).mpr hr
  have h1 : Real.smoothTransition (2 - r / (8 * V)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [h1, sub_self, mul_zero]

/-- The radial weight vanishes on `r ≥ 2(n+1)`. -/
theorem distantPsi_eq_zero_of_ge {n : ℕ} {V r : ℝ} (hr : 2 * ((n : ℝ) + 1) ≤ r) :
    distantPsi n V r = 0 := by
  unfold distantPsi
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  have : 2 ≤ r / ((n : ℝ) + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- The radial weight is between `0` and `1`. -/
theorem distantPsi_mem (n : ℕ) (V r : ℝ) : 0 ≤ distantPsi n V r ∧ distantPsi n V r ≤ 1 := by
  unfold distantPsi
  have h1 := Real.smoothTransition.nonneg (2 - r / ((n : ℝ) + 1))
  have h2 := Real.smoothTransition.le_one (2 - r / ((n : ℝ) + 1))
  have h3 := Real.smoothTransition.nonneg (2 - r / (8 * V))
  have h4 := Real.smoothTransition.le_one (2 - r / (8 * V))
  constructor
  · exact mul_nonneg h1 (by linarith)
  · nlinarith

/-- The kernel factor in the scaled variables, `|ũ| = λ`:
`(π λ²)⁻¹ g₂ g₃ ψ(λ g₁)`. -/
def distantK (n : ℕ) (V lam : ℝ) (p : carlemanV3) : ℝ :=
  (Real.pi * lam ^ 2)⁻¹ * carlemanG2 p * carlemanG3 p * distantPsi n V (lam * carlemanG1 p)

/-- The moving-frame point of the faster outgoing velocity `v + ũ - c`. -/
def distantFast (τ' : ℝ) (y₀ u : Vel) (w : Vel × Vel) : Vel × Vel :=
  (y₀ + τ' • u, w.2 + u - τ'⁻¹ • (w.1 - y₀))

/-- The moving-frame point of the slower outgoing velocity `v + |ũ| g₄`. -/
def distantSlow (τ' : ℝ) (y₀ u y0 : Vel) (w : Vel × Vel) : Vel × Vel :=
  (w.1 + (τ' * ‖u‖) • carlemanG4 (distantPt τ' y₀ u y0 w), w.2 + ‖u‖ • carlemanG4 (distantPt τ' y₀ u y0 w))

/-- The integrand of the far part of the gain in Carleman's frame, as a
function of the moving-frame point `w`, with the fast input `F` and the slow
input `G`. -/
def distantPhiF (F G : Vel × Vel → ℝ) (τ' V : ℝ) (n : ℕ) (y₀ u y0 : Vel) (w : Vel × Vel) : ℝ :=
  distantK n V ‖u‖ (distantPt τ' y₀ u y0 w) * F (distantFast τ' y₀ u w) * G (distantSlow τ' y₀ u y0 w)

/-- The position part of the fast point is frozen: its free-transport
position is that of `w`. -/
theorem distantFast_pos {τ' : ℝ} (hτ : τ' ≠ 0) (y₀ u : Vel) (w : Vel × Vel) :
    (distantFast τ' y₀ u w).1 - τ' • (distantFast τ' y₀ u w).2 = w.1 - τ' • w.2 := by
  simp only [distantFast, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul]
  abel

/-- The free-transport position of the slow point is that of `w`. -/
theorem distantSlow_pos (τ' : ℝ) (y₀ u y0 : Vel) (w : Vel × Vel) :
    (distantSlow τ' y₀ u y0 w).1 - τ' • (distantSlow τ' y₀ u y0 w).2 = w.1 - τ' • w.2 := by
  simp only [distantSlow, smul_add, smul_smul]
  abel

/-! ### Smoothness -/

/-- The scaled kernel with cutoffs `distantK` is `C⁸` on the open set `carlemanO`. -/
theorem distantK_contDiffOn (n : ℕ) (V lam : ℝ) : ContDiffOn ℝ 8 (distantK n V lam) carlemanO := by
  unfold distantK
  exact ((contDiffOn_const.mul carlemanG2_contDiffOn).mul carlemanG3_contDiffOn).mul
    ((distantPsi_contDiff n V).comp_contDiffOn (contDiffOn_const.mul carlemanG1_contDiffOn))

/-- The scaled geometry composed with the scaled variables is smooth. -/
private theorem distant_geo_contDiff {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {f : carlemanV3 → G'} (hf : ContDiffOn ℝ 8 f carlemanO) {u : Vel} (hu : u ≠ 0) (τ' : ℝ)
    (y₀ y0 : Vel) : ContDiff ℝ 8 (fun w => f (distantPt τ' y₀ u y0 w)) :=
  (carleman_affine_comp carlemanO_open hf (distantLp τ' u) (distantP0 τ' y₀ u y0)
    (fun w => distantPt_mem_O hu τ' y₀ y0 w)).1

/-- The phase point of the faster outgoing velocity is `C⁸` in the phase point. -/
theorem distantFast_contDiff (τ' : ℝ) (y₀ u : Vel) : ContDiff ℝ 8 (distantFast τ' y₀ u) := by
  unfold distantFast
  exact contDiff_const.prodMk ((contDiff_snd.add contDiff_const).sub
    ((contDiff_fst.sub contDiff_const).const_smul _))

/-- The phase point of the slower outgoing velocity is `C⁸` in the phase point, for `ũ ≠ 0`. -/
theorem distantSlow_contDiff {u : Vel} (hu : u ≠ 0) (τ' : ℝ) (y₀ y0 : Vel) :
    ContDiff ℝ 8 (distantSlow τ' y₀ u y0) := by
  have h4 := distant_geo_contDiff carlemanG4_contDiffOn hu τ' y₀ y0
  unfold distantSlow
  exact (contDiff_fst.add (h4.const_smul _)).prodMk (contDiff_snd.add (h4.const_smul _))

/-- The integrand is `C⁸` in the moving-frame point. -/
theorem distantPhiF_contDiff {F G : Vel × Vel → ℝ} (hF : ContDiff ℝ 8 F) (hG : ContDiff ℝ 8 G)
    {u : Vel} (hu : u ≠ 0) (τ' V : ℝ) (n : ℕ) (y₀ y0 : Vel) :
    ContDiff ℝ 8 (distantPhiF F G τ' V n y₀ u y0) := by
  unfold distantPhiF
  exact ((distant_geo_contDiff (distantK_contDiffOn n V ‖u‖) hu τ' y₀ y0).mul
    (hF.comp (distantFast_contDiff τ' y₀ u))).mul (hG.comp (distantSlow_contDiff hu τ' y₀ y0))

/-! ### The region -/

/-- The closed region of phase points where the integrand may not vanish
nearby: `|σ|² ≤ 3|E|²` and `8V ≤ λ g₁ ≤ 2(n+1)`. -/
def distantRegion (τ' V : ℝ) (n : ℕ) (y₀ u y0 : Vel) (w : Vel × Vel) : Prop :=
  ‖‖u‖⁻¹ • y0‖ ^ 2 ≤ 3 * ‖carlemanEv (distantPt τ' y₀ u y0 w)‖ ^ 2 ∧
    8 * V ≤ ‖u‖ * carlemanG1 (distantPt τ' y₀ u y0 w) ∧
    ‖u‖ * carlemanG1 (distantPt τ' y₀ u y0 w) ≤ 2 * ((n : ℝ) + 1)

/-- The scaled relative speed `carlemanG1` is continuous. -/
theorem distant_g1_continuous : Continuous carlemanG1 := by
  unfold carlemanG1
  exact Real.continuous_sqrt.comp ((carlemanEv_contDiff.continuous.norm.pow 2).add
    ((continuous_fst.comp continuous_snd).norm.pow 2))

private theorem distant_cont_E (τ' : ℝ) (y₀ u y0 : Vel) :
    Continuous (fun w => ‖carlemanEv (distantPt τ' y₀ u y0 w)‖ ^ 2) :=
  ((carlemanEv_contDiff.continuous.comp ((distantLp τ' u).continuous.add continuous_const)).norm).pow 2

private theorem distant_cont_g1 (τ' : ℝ) (y₀ u y0 : Vel) :
    Continuous (fun w => ‖u‖ * carlemanG1 (distantPt τ' y₀ u y0 w)) :=
  continuous_const.mul (distant_g1_continuous.comp ((distantLp τ' u).continuous.add continuous_const))

/-- `g₃` vanishes when `3|E|² < |σ|²`. -/
private theorem distant_g3_eq_zero {p : carlemanV3} (h : 3 * ‖carlemanEv p‖ ^ 2 < ‖p.2.1‖ ^ 2) :
    carlemanG3 p = 0 := by
  unfold carlemanG3
  apply carlemanTheta_eq_zero
  set a := ‖carlemanEv p‖ ^ 2
  set b := ‖p.2.1‖ ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 < a + b := by nlinarith
  rw [div_le_iff₀ hb]
  nlinarith

/-- Off the region the integrand vanishes near the phase point. -/
theorem distantPhiF_eventually_zero (F G : Vel × Vel → ℝ) {τ' V : ℝ} (hV : 0 < V) (n : ℕ)
    (y₀ u y0 : Vel) {w : Vel × Vel} (hw : ¬ distantRegion τ' V n y₀ u y0 w) :
    distantPhiF F G τ' V n y₀ u y0 =ᶠ[𝓝 w] fun _ => 0 := by
  unfold distantRegion at hw
  simp only [not_and_or, not_le] at hw
  have hσ : ∀ w', (distantPt τ' y₀ u y0 w').2.1 = ‖u‖⁻¹ • y0 := fun w' => by rw [distantPt_eq]
  rcases hw with h | h | h
  · refine eventually_of_mem ((isOpen_lt (continuous_const.mul (distant_cont_E τ' y₀ u y0))
      continuous_const).mem_nhds h) fun w' hw' => ?_
    have h3 : carlemanG3 (distantPt τ' y₀ u y0 w') = 0 := by
      apply distant_g3_eq_zero
      rw [hσ]
      exact hw'
    simp [distantPhiF, distantK, h3]
  · refine eventually_of_mem ((isOpen_lt (distant_cont_g1 τ' y₀ u y0) continuous_const).mem_nhds h)
      fun w' hw' => ?_
    have h0 : distantPsi n V (‖u‖ * carlemanG1 (distantPt τ' y₀ u y0 w')) = 0 :=
      distantPsi_eq_zero_of_le hV (le_of_lt hw')
    simp [distantPhiF, distantK, h0]
  · refine eventually_of_mem ((isOpen_lt continuous_const (distant_cont_g1 τ' y₀ u y0)).mem_nhds h)
      fun w' hw' => ?_
    have h0 : distantPsi n V (‖u‖ * carlemanG1 (distantPt τ' y₀ u y0 w')) = 0 :=
      distantPsi_eq_zero_of_ge (le_of_lt hw')
    simp [distantPhiF, distantK, h0]

/-- Off the region the derivatives of the integrand vanish. -/
theorem distantPhiF_iteratedFDeriv_eq_zero (F G : Vel × Vel → ℝ) {τ' V : ℝ} (hV : 0 < V) (n : ℕ)
    (y₀ u y0 : Vel) {w : Vel × Vel} (hw : ¬ distantRegion τ' V n y₀ u y0 w) (j : ℕ) :
    iteratedFDeriv ℝ j (distantPhiF F G τ' V n y₀ u y0) w = 0 := by
  rw [((distantPhiF_eventually_zero F G hV n y₀ u y0 hw).iteratedFDeriv ℝ j).eq_of_nhds]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · ext; simp
  · rw [iteratedFDeriv_const_of_ne hj.ne']; rfl

/-- On the region, with `|ũ| ≥ 1` and `|c| ≤ 1/8`, the scaled variables lie in
the compact set `carlemanK`, and `E = (ũ - c)/|ũ|`. -/
theorem distantRegion_K {τ' V : ℝ} {n : ℕ} {y₀ u y0 : Vel} {w : Vel × Vel} (hu : 1 ≤ ‖u‖)
    (hc : ‖τ'⁻¹ • (w.1 - y₀)‖ ≤ 1 / 8)
    (hreg : distantRegion τ' V n y₀ u y0 w) :
    distantPt τ' y₀ u y0 w ∈ carlemanK ∧
      carlemanEv (distantPt τ' y₀ u y0 w) = ‖u‖⁻¹ • (u - τ'⁻¹ • (w.1 - y₀)) := by
  have hu0 : 0 < ‖u‖ := by linarith
  have huu : u ≠ 0 := norm_pos_iff.mp hu0
  set c := τ'⁻¹ • (w.1 - y₀) with hc_def
  have hw3 : (‖u‖⁻¹ * τ'⁻¹) • (w.1 - y₀) = ‖u‖⁻¹ • c := by rw [hc_def, smul_smul]
  have hcn : ‖‖u‖⁻¹ • c‖ ≤ 1 / 8 := by
    rw [norm_smul, norm_inv, norm_norm]
    calc ‖u‖⁻¹ * ‖c‖ ≤ 1 * (1 / 8) :=
          mul_le_mul (inv_le_one_of_one_le₀ hu) hc (norm_nonneg _) zero_le_one
      _ = 1 / 8 := one_mul _
  have hE : carlemanEv (distantPt τ' y₀ u y0 w) = ‖u‖⁻¹ • (u - c) := by
    rw [distantPt_eq]
    unfold carlemanEv
    simp only
    rw [hw3, carlemanClamp_eq hcn, carlemanN, smul_sub]
  refine ⟨?_, hE⟩
  obtain ⟨hz2, -, -⟩ := hreg
  rw [hE] at hz2
  rw [distantPt_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp [carlemanN_norm huu]
  · have hEn : ‖‖u‖⁻¹ • (u - c)‖ ≤ 9 / 8 := by
      rw [smul_sub, show ‖u‖⁻¹ • u = carlemanN u from rfl]
      refine (norm_sub_le _ _).trans ?_
      rw [carlemanN_norm huu]; linarith
    have : ‖‖u‖⁻¹ • y0‖ ^ 2 ≤ 3 ^ 2 := by nlinarith [norm_nonneg (‖u‖⁻¹ • (u - c))]
    show ‖u‖⁻¹ • y0 ∈ Metric.closedBall (0 : Vel) 3
    rw [mem_closedBall_zero_iff]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp this
  · show (‖u‖⁻¹ * τ'⁻¹) • (w.1 - y₀) ∈ Metric.closedBall (0 : Vel) (1 / 8)
    rw [mem_closedBall_zero_iff, hw3]
    exact hcn

end BoltzmannBlowup.Torus
