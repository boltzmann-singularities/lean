module

public import BoltzmannBlowup.Torus.Fourier.LinesGeometry

/-!
# Pair estimates for lines and planes in frequency space (§4.3, `eq:time`)

For a pair of modes `(a, b)` and inputs `Ψ` satisfying the four estimates
(4.3) with constant one, we bound the time-integrated projected gain
`freqLinesH` (the angular average in the representation `η⁺ = Π_ω η`,
`η⁻ = P_ω η`) and the time-integrated loss on lines, in `L¹` and in `L²`:

* line: `C c_a b_b n_b^{-1/2}` (`freqLines_H_line`), `c_p d_j` for the loss;
* volume: `C d_a c_b` (`freqLines_H_l1`), `d_p d_j` for the loss;
* `L²`: `C e_a (b_b c_b)^{1/2}` (`freqLines_H_l2`), `e_p d_j` for the loss.

The loss uses the time integral (4.6), `eq:time` (`freqLines_loss_time`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

variable {Ψ : Lattice → Vel → ℝ≥0∞}

/-! ### The four estimates with constant one -/

/-- The pointwise bound for `M = 1`. -/
private theorem freqLines_sup (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (x : Vel) :
    Ψ k x ≤ ENNReal.ofReal (bk k) * ENNReal.ofReal (bracket x ^ (-6 : ℝ)) := by
  refine (hΨ.sup k x).trans (le_of_eq ?_)
  rw [one_mul, ENNReal.ofReal_mul (bk_pos k).le]

/-- The pointwise bound `Ψ_k ≤ b_k` for `M = 1`. -/
private theorem freqLines_sup' (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (x : Vel) :
    Ψ k x ≤ ENNReal.ofReal (bk k) := by
  refine (freqLines_sup hΨ k x).trans ?_
  calc ENNReal.ofReal (bk k) * ENNReal.ofReal (bracket x ^ (-6 : ℝ))
      ≤ ENNReal.ofReal (bk k) * ENNReal.ofReal 1 :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (freqLines_bracket_rpow_le_one x))
    _ = _ := by rw [ENNReal.ofReal_one, mul_one]

/-- The line bound for `M = 1`. -/
theorem freqLines_line (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (a u : Vel) (hu : ‖u‖ = 1) :
    ∫⁻ r : ℝ, Ψ k (a + r • u) ≤ ENNReal.ofReal (ck k) := by
  simpa only [one_mul] using hΨ.line k a u hu

/-- The `L¹` bound for `M = 1`. -/
theorem freqLines_l1 (hΨ : MajorantBounds 1 Ψ) (k : Lattice) :
    ∫⁻ ζ, Ψ k ζ ≤ ENNReal.ofReal (dk k) := by
  simpa only [one_mul] using hΨ.l1 k

/-- The `L²` bound for `M = 1`. -/
private theorem freqLines_l2 (hΨ : MajorantBounds 1 Ψ) (k : Lattice) :
    ∫⁻ ζ, Ψ k ζ ^ 2 ≤ ENNReal.ofReal (ek k) ^ 2 := by
  simpa only [one_mul] using hΨ.l2 k

/-- The pointwise bound for `Ψ_k²` for `M = 1`. -/
private theorem freqLines_sq_le (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (x : Vel) :
    Ψ k x ^ 2 ≤ ENNReal.ofReal (bk k) * Ψ k x := by
  rw [sq]; exact mul_le_mul' (freqLines_sup' hΨ k x) le_rfl

/-- The plane integral of a majorant. -/
private theorem freqLines_plane_sup (hΨ : MajorantBounds 1 Ψ) (k : Lattice) {ω : Vel} (hω : ‖ω‖ = 1)
    (x0 : Vel) :
    ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ k ((p : Vel) + x0) ≤
      ENNReal.ofReal (bk k) * freqLinesPlaneConst := by
  calc ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ k ((p : Vel) + x0)
      ≤ ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, ENNReal.ofReal (bk k) *
          ENNReal.ofReal (bracket ((p : Vel) + x0) ^ (-6 : ℝ)) :=
        lintegral_mono fun p => freqLines_sup hΨ k _
    _ = ENNReal.ofReal (bk k) * ∫⁻ p : (Submodule.span ℝ {ω})ᗮ,
          ENNReal.ofReal (bracket ((p : Vel) + x0) ^ (-6 : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (freqLines_plane_bracket hω x0)

/-- The plane integral of the square of a majorant. -/
private theorem freqLines_plane_sup_sq (hΨ : MajorantBounds 1 Ψ) (k : Lattice) {ω : Vel} (hω : ‖ω‖ = 1)
    (x0 : Vel) :
    ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ k ((p : Vel) + x0) ^ 2 ≤
      ENNReal.ofReal (bk k) ^ 2 * freqLinesPlaneConst := by
  calc ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ k ((p : Vel) + x0) ^ 2
      ≤ ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, ENNReal.ofReal (bk k) * Ψ k ((p : Vel) + x0) :=
        lintegral_mono fun p => freqLines_sq_le hΨ k _
    _ = ENNReal.ofReal (bk k) * ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ k ((p : Vel) + x0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (bk k) * (ENNReal.ofReal (bk k) * freqLinesPlaneConst) :=
        mul_le_mul' le_rfl (freqLines_plane_sup hΨ k hω x0)
    _ = _ := by ring

/-! ### Exchanging three integrals -/

/-- Moving the middle of three iterated integrals outside. -/
theorem freqLines_swap3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν]
    [SFinite ρ] {G : α → β → γ → ℝ≥0∞}
    (hG : Measurable fun q : α × β × γ => G q.1 q.2.1 q.2.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, G a b c ∂ρ ∂ν ∂μ = ∫⁻ c, ∫⁻ b, ∫⁻ a, G a b c ∂μ ∂ν ∂ρ := by
  have h1 : Measurable fun p : (α × β) × γ => G p.1.1 p.1.2 p.2 :=
    hG.comp (show Measurable fun p : (α × β) × γ => (p.1.1, p.1.2, p.2) by fun_prop)
  have h2 : ∀ b, Measurable fun p : α × γ => G p.1 b p.2 := fun b =>
    hG.comp (show Measurable fun p : α × γ => (p.1, b, p.2) by fun_prop)
  have h3 : Measurable fun p : (β × γ) × α => G p.2 p.1.1 p.1.2 :=
    hG.comp (show Measurable fun p : (β × γ) × α => (p.2, p.1.1, p.1.2) by fun_prop)
  calc ∫⁻ a, ∫⁻ b, ∫⁻ c, G a b c ∂ρ ∂ν ∂μ = ∫⁻ b, ∫⁻ a, ∫⁻ c, G a b c ∂ρ ∂μ ∂ν :=
        lintegral_lintegral_swap (h1.lintegral_prod_right' (ν := ρ)).aemeasurable
    _ = ∫⁻ b, ∫⁻ c, ∫⁻ a, G a b c ∂μ ∂ρ ∂ν :=
        lintegral_congr fun b => lintegral_lintegral_swap (h2 b).aemeasurable
    _ = _ := lintegral_lintegral_swap (h3.lintegral_prod_right' (ν := μ)).aemeasurable

/-- `(∫ g)² ≤ |I| ∫ g²` on `I = [0,2]`. -/
private theorem freqLines_cs_time {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ s in Icc (0 : ℝ) 2, g s) ^ 2 ≤ 2 * ∫⁻ s in Icc (0 : ℝ) 2, g s ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (0 : ℝ) 2))
    Real.HolderConjugate.two_two (f := fun _ => 1) (g := g) aemeasurable_const hg.aemeasurable
  simp only [Pi.mul_apply, one_mul, one_pow, ENNReal.rpow_two, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc] at h
  calc (∫⁻ s in Icc (0 : ℝ) 2, g s) ^ 2
      ≤ ((ENNReal.ofReal (2 - 0)) ^ (1 / 2 : ℝ) *
          (∫⁻ s in Icc (0 : ℝ) 2, g s ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (2 - 0) * ∫⁻ s in Icc (0 : ℝ) 2, g s ^ 2 := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
    _ = _ := by norm_num

/-- Points of the unit sphere have norm one. -/
theorem freqLines_sphere_norm (ω : sphere (0 : Vel) 1) : ‖ω.val‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using ω.property

/-! ### The projected gain -/

/-- The integrand of the projected gain for the pair `(a, b)`, at moving-frame
frequency `ζ`, time `s` and direction `ω`, with `η = ζ + τ V`:
`Ψ_a(Π_ω η - τ K_a) Ψ_b(P_ω η - τ K_b)`. -/
def freqLinesG (Ψ : Lattice → Vel → ℝ≥0∞) (a b : Lattice) (V ζ : Vel) (s : ℝ)
    (ω : sphere (0 : Vel) 1) : ℝ≥0∞ :=
  Ψ a ((ζ + τ s • V) - ⟪ζ + τ s • V, ω.val⟫ • ω.val - τ s • Kf a) *
    Ψ b (⟪ζ + τ s • V, ω.val⟫ • ω.val - τ s • Kf b)

/-- The projected gain: the angular integral of `freqLinesG`. -/
def freqLinesH (Ψ : Lattice → Vel → ℝ≥0∞) (a b : Lattice) (V : Vel) (s : ℝ) (ζ : Vel) : ℝ≥0∞ :=
  ∫⁻ ω, freqLinesG Ψ a b V ζ s ω ∂scattering

/-- Joint measurability of `freqLinesG`. -/
theorem freqLinesG_measurable (hΨ : MajorantBounds 1 Ψ) (a b : Lattice) (V : Vel) :
    Measurable fun q : Vel × ℝ × sphere (0 : Vel) 1 => freqLinesG Ψ a b V q.1 q.2.1 q.2.2 := by
  have ha := hΨ.measurable a
  have hb := hΨ.measurable b
  unfold freqLinesG τ
  fun_prop

/-- Measurability of compositions with `freqLinesG`. -/
theorem freqLinesG_measurable' (hΨ : MajorantBounds 1 Ψ) (a b : Lattice) (V : Vel) {X : Type*}
    [MeasurableSpace X] {f : X → Vel} {g : X → ℝ} {h : X → sphere (0 : Vel) 1}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => freqLinesG Ψ a b V (f x) (g x) (h x) := by
  have ha := hΨ.measurable a
  have hb := hΨ.measurable b
  unfold freqLinesG τ
  fun_prop

/-- The volume integral of `freqLinesG` separates. -/
theorem freqLinesG_volume (hΨ : MajorantBounds 1 Ψ) (a b : Lattice) (V : Vel) (s : ℝ)
    (ω : sphere (0 : Vel) 1) (n : ℕ) :
    ∫⁻ ζ, freqLinesG Ψ a b V ζ s ω ^ n =
      (∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a)) ^ n) *
        ∫⁻ t : ℝ, Ψ b (-(τ s • Kf b) + t • ω.val) ^ n := by
  have ha := hΨ.measurable a
  have hb := hΨ.measurable b
  have hω := freqLines_sphere_norm ω
  let A : Vel → ℝ≥0∞ := fun x => Ψ a (x - τ s • Kf a) ^ n
  let B : Vel → ℝ≥0∞ := fun x => Ψ b (x - τ s • Kf b) ^ n
  have hA : Measurable A := (ha.comp (by fun_prop)).pow_const n
  have hB : Measurable B := (hb.comp (by fun_prop)).pow_const n
  have h1 : ∀ ζ, freqLinesG Ψ a b V ζ s ω ^ n =
      (fun η => A (η - ⟪η, ω.val⟫ • ω.val) * B (⟪η, ω.val⟫ • ω.val)) (ζ + τ s • V) := by
    intro ζ
    simp only [freqLinesG, A, B, mul_pow]
  simp_rw [h1]
  rw [lintegral_add_right_eq_self (fun η => A (η - ⟪η, ω.val⟫ • ω.val) * B (⟪η, ω.val⟫ • ω.val))
    (τ s • V), freqLines_split hω hA hB]
  have e1 : ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, A p =
      ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a)) ^ n :=
    lintegral_congr fun p => by
      show Ψ a ((p : Vel) - τ s • Kf a) ^ n = _
      rw [sub_eq_add_neg]
  have e2 : ∫⁻ t : ℝ, B (t • ω.val) = ∫⁻ t : ℝ, Ψ b (-(τ s • Kf b) + t • ω.val) ^ n :=
    lintegral_congr fun t => by
      show Ψ b (t • ω.val - τ s • Kf b) ^ n = _
      congr 2
      abel
  rw [e1, e2]

/-! ### Projections -/

/-- The decomposition of a point of a line under the projections. -/
private theorem freqLines_proj_line (ω z V u w : Vel) (s r : ℝ) :
    (z + r • u + τ s • V) - ⟪z + r • u + τ s • V, ω⟫ • ω - w =
      ((z + τ s • V) - ⟪z + τ s • V, ω⟫ • ω - w) + r • (u - ⟪u, ω⟫ • ω) := by
  have : z + r • u + τ s • V = (z + τ s • V) + r • u := by abel
  rw [this, inner_add_left, real_inner_smul_left]
  module

/-- `|x - (x·ω)ω|² = |x|² - (x·ω)²`. -/
private theorem freqLines_norm_proj_sq {ω : Vel} (hω : ‖ω‖ = 1) (x : Vel) :
    ‖x - ⟪x, ω⟫ • ω‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, ω⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The orthogonal projection does not increase norms. -/
private theorem freqLines_norm_proj_le {ω : Vel} (hω : ‖ω‖ = 1) (x : Vel) : ‖x - ⟪x, ω⟫ • ω‖ ≤ ‖x‖ := by
  have h := freqLines_norm_proj_sq hω x
  have h2 : ‖x - ⟪x, ω⟫ • ω‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪x, ω⟫]
  nlinarith [norm_nonneg (x - ⟪x, ω⟫ • ω), norm_nonneg x]

/-- `|x| ≤ ⟨x⟩`. -/
private theorem freqLines_norm_le_bracket (x : Vel) : ‖x‖ ≤ bracket x :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- `1 ≤ ⟨x⟩`. -/
private theorem freqLines_one_le_bracket (x : Vel) : 1 ≤ bracket x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

/-- `⟨Π_ω x⟩ ≤ ⟨x⟩`. -/
private theorem freqLines_bracket_le_proj {ω : Vel} (hω : ‖ω‖ = 1) (x : Vel) :
    ENNReal.ofReal (bracket x ^ (-6 : ℝ)) ≤ (ENNReal.ofReal ‖x - ⟪x, ω⟫ • ω‖) ^ (-(1 / 2 : ℝ)) := by
  have h1 : bracket x ^ (-6 : ℝ) ≤ bracket x ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (freqLines_one_le_bracket x) (by norm_num)
  calc ENNReal.ofReal (bracket x ^ (-6 : ℝ)) ≤ ENNReal.ofReal (bracket x ^ (-(1 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal h1
    _ = (ENNReal.ofReal (bracket x)) ^ (-(1 / 2 : ℝ)) :=
        (ENNReal.ofReal_rpow_of_pos (bracket_pos x)).symm
    _ ≤ _ := freqLines_rpow_anti (by norm_num) (ENNReal.ofReal_le_ofReal
        ((freqLines_norm_proj_le hω x).trans (freqLines_norm_le_bracket x)))

/-- The component orthogonal to `ω` of `c ω - t K`. -/
private theorem freqLines_proj_P {ω : Vel} (hω : ‖ω‖ = 1) (c t : ℝ) (K : Vel) :
    (c • ω - t • K) - ⟪c • ω - t • K, ω⟫ • ω = (-t) • (K - ⟪K, ω⟫ • ω) := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
  module

/-- Inner product with the unit vector of `K`. -/
private theorem freqLines_proj_unit {K : Vel} (hK : K ≠ 0) (ω : Vel) :
    K - ⟪K, ω⟫ • ω = ‖K‖ • ((‖K‖⁻¹ • K) - ⟪‖K‖⁻¹ • K, ω⟫ • ω) := by
  have hn : ‖K‖ ≠ 0 := norm_ne_zero_iff.mpr hK
  rw [real_inner_smul_left, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hn, one_smul,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- `K / |K|` is a unit vector. -/
theorem freqLines_unit_norm {K : Vel} (hK : K ≠ 0) : ‖‖K‖⁻¹ • K‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hK)]

/-- `n_0 = 1`. -/
private theorem freqLines_nk_zero : nk 0 = 1 := by
  unfold nk bracket
  rw [freqLines_lat_zero, norm_zero]; norm_num

/-- `freqLinesBeta 0 = b_0`. -/
private theorem freqLinesBeta_zero : freqLinesBeta 0 = bk 0 := by
  unfold freqLinesBeta; rw [freqLines_nk_zero, Real.one_rpow, mul_one]

/-! ### Line estimate for the projected gain -/

/-- The line integral of `freqLinesG` at fixed time and angle. -/
private theorem freqLines_H_line_aux (hΨ : MajorantBounds 1 Ψ) (a b : Lattice) (V z u : Vel)
    (W : ℝ → sphere (0 : Vel) 1 → ℝ≥0∞)
    (hW : ∀ s ω (c : ℝ), Ψ b (c • ω.val - τ s • Kf b) ≤ W s ω) :
    ∫⁻ r : ℝ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s (z + r • u) ≤
      ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ *
        ENNReal.ofReal (ck a) * W s ω) ∂scattering := by
  have hmeas : Measurable fun q : ℝ × ℝ × sphere (0 : Vel) 1 =>
      freqLinesG Ψ a b V (z + q.1 • u) q.2.1 q.2.2 := by
    have ha := hΨ.measurable a
    have hb := hΨ.measurable b
    unfold freqLinesG τ
    fun_prop
  unfold freqLinesH
  refine (freqLines_swap3 (μ := volume) (ν := volume.restrict (Icc (0 : ℝ) 2)) (ρ := scattering)
    (G := fun r s ω => freqLinesG Ψ a b V (z + r • u) s ω) hmeas).trans_le ?_
  refine lintegral_mono fun ω => lintegral_mono fun s => ?_
  set Pu := u - ⟪u, ω.val⟫ • ω.val
  set x0 := (z + τ s • V) - ⟪z + τ s • V, ω.val⟫ • ω.val - τ s • Kf a
  have ha := hΨ.measurable a
  calc ∫⁻ r, freqLinesG Ψ a b V (z + r • u) s ω ≤ ∫⁻ r, Ψ a (x0 + r • Pu) * W s ω :=
        lintegral_mono fun r => by
          unfold freqLinesG
          rw [freqLines_proj_line]
          exact mul_le_mul' le_rfl (hW s ω _)
    _ = (∫⁻ r, Ψ a (x0 + r • Pu)) * W s ω := lintegral_mul_const _ (ha.comp (by fun_prop))
    _ ≤ ((ENNReal.ofReal ‖Pu‖)⁻¹ * ENNReal.ofReal (ck a)) * W s ω :=
        mul_le_mul' (freqLines_line_scale ha (ENNReal.ofReal_pos.mpr (ck_pos a)).ne'
          (freqLines_line hΨ a) x0 Pu) le_rfl

/-- `x⁻¹ ≤ x^{-3/2}` for the projected line direction, of norm at most one. -/
private theorem freqLines_inv_le_perp {u : Vel} (hu : ‖u‖ = 1) (ω : sphere (0 : Vel) 1) :
    (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ ≤
      (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ)) := by
  rw [← ENNReal.rpow_neg_one]
  refine ENNReal.rpow_le_rpow_of_exponent_ge ?_ (by norm_num)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((freqLines_norm_proj_le (freqLines_sphere_norm ω) u).trans hu.le)

/-- Measurability of `|τ(s)|^{-1/2}`. -/
private theorem freqLines_time_measurable : Measurable fun s : ℝ => (ENNReal.ofReal |τ s|) ^ (-(1 / 2 : ℝ)) :=
  (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (by unfold τ; fun_prop))).pow_const _

/-- Line estimate for the projected gain of the pair `(a, b)`: `C c_a b_b n_b^{-1/2}`. -/
theorem freqLines_H_line : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ (a b : Lattice) (V z u : Vel), ‖u‖ = 1 →
    ∫⁻ r : ℝ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s (z + r • u) ≤
      C * ENNReal.ofReal (ck a * freqLinesBeta b) := by
  refine ⟨ENNReal.ofReal 32, ENNReal.ofReal_ne_top, ?_⟩
  intro Ψ hΨ a b V z u hu
  have hca := (ck_pos a).le
  have hbb := (bk_pos b).le
  by_cases hb : b = 0
  · refine (freqLines_H_line_aux hΨ a b V z u (fun _ _ => ENNReal.ofReal (bk b))
      (fun s ω c => freqLines_sup' hΨ b _)).trans ?_
    calc ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ *
          ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b)) ∂scattering
        = ∫⁻ ω, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ *
            (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) * ENNReal.ofReal 2) ∂scattering := by
          refine lintegral_congr fun ω => ?_
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]; ring
      _ = (∫⁻ ω, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ ∂scattering) *
            (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) * ENNReal.ofReal 2) :=
          lintegral_mul_const' _ _ (by finiteness)
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) * ENNReal.ofReal 2) :=
          mul_le_mul' ((lintegral_mono fun ω => freqLines_inv_le_perp hu ω).trans
            (freqLines_angular_perp hu)) le_rfl
      _ ≤ _ := by
          rw [hb, freqLinesBeta_zero]
          rw [hb] at hbb
          rw [← ENNReal.ofReal_mul hca, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg hca hbb]
  · set K := Kf b with hKdef
    have hK1 : 1 ≤ ‖K‖ := freqLines_one_le_norm_Kf hb
    have hK0 : K ≠ 0 := by
      intro h; rw [h, norm_zero] at hK1; linarith
    set e := ‖K‖⁻¹ • K
    have he : ‖e‖ = 1 := freqLines_unit_norm hK0
    set T : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal |τ s|) ^ (-(1 / 2 : ℝ)) with hTdef
    set Kp : ℝ≥0∞ := (ENNReal.ofReal ‖K‖) ^ (-(1 / 2 : ℝ)) with hKpdef
    set E : sphere (0 : Vel) 1 → ℝ≥0∞ := fun ω =>
      (ENNReal.ofReal ‖e - ⟪e, ω.val⟫ • ω.val‖) ^ (-(1 / 2 : ℝ)) with hEdef
    have hT : Measurable T := freqLines_time_measurable
    have hKpn : Kp = ENNReal.ofReal (‖K‖ ^ (-(1 / 2 : ℝ))) :=
      ENNReal.ofReal_rpow_of_pos (by linarith)
    have hKp : Kp ≠ ⊤ := by rw [hKpn]; exact ENNReal.ofReal_ne_top
    have hKpn' : Kp ≤ ENNReal.ofReal (nk b ^ (-(1 / 2 : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_pos (nk_pos b)]
      exact freqLines_rpow_anti (by norm_num) (ENNReal.ofReal_le_ofReal (freqLines_nk_le_norm_Kf hb))
    have hW : ∀ s (ω : sphere (0 : Vel) 1) (c : ℝ), Ψ b (c • ω.val - τ s • Kf b) ≤
        ENNReal.ofReal (bk b) * (T s * (Kp * E ω)) := by
      intro s ω c
      have hω := freqLines_sphere_norm ω
      set x := c • ω.val - τ s • K
      have hnorm : ‖x - ⟪x, ω.val⟫ • ω.val‖ = |τ s| * (‖K‖ * ‖e - ⟪e, ω.val⟫ • ω.val‖) := by
        simp only [x]
        rw [freqLines_proj_P hω, freqLines_proj_unit hK0, smul_smul, norm_smul, Real.norm_eq_abs,
          abs_mul, abs_neg, abs_norm]
        ring
      calc Ψ b (c • ω.val - τ s • Kf b)
          ≤ ENNReal.ofReal (bk b) * ENNReal.ofReal (bracket x ^ (-6 : ℝ)) := freqLines_sup hΨ b _
        _ ≤ ENNReal.ofReal (bk b) * (ENNReal.ofReal ‖x - ⟪x, ω.val⟫ • ω.val‖) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (freqLines_bracket_le_proj hω x)
        _ = _ := by
          rw [hnorm, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    have hang : ∫⁻ ω, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ * E ω ∂scattering ≤
        ENNReal.ofReal 8 := by
      have hmu : Measurable fun ω : sphere (0 : Vel) 1 =>
          (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ)) := by fun_prop
      calc ∫⁻ ω, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ * E ω ∂scattering
          ≤ ∫⁻ ω, ((ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ)) +
              (ENNReal.ofReal ‖e - ⟪e, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ))) ∂scattering := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.rpow_neg_one]
            exact freqLines_young _ _
        _ = (∫⁻ ω, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ)) ∂scattering) +
              ∫⁻ ω, (ENNReal.ofReal ‖e - ⟪e, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ)) ∂scattering :=
            lintegral_add_left hmu _
        _ ≤ ENNReal.ofReal 4 + ENNReal.ofReal 4 :=
            add_le_add (freqLines_angular_perp hu) (freqLines_angular_perp he)
        _ = ENNReal.ofReal 8 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    refine (freqLines_H_line_aux hΨ a b V z u _ hW).trans ?_
    calc ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ *
          ENNReal.ofReal (ck a) * (ENNReal.ofReal (bk b) * (T s * (Kp * E ω)))) ∂scattering
        = ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) * Kp *
            ((ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ * E ω)) * T s) ∂scattering := by
          refine lintegral_congr fun ω => lintegral_congr fun s => ?_
          ring
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) * Kp *
            ((ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ * E ω)) * ENNReal.ofReal 4 ∂scattering := by
          refine lintegral_mono fun ω => ?_
          rw [lintegral_const_mul _ hT]
          exact mul_le_mul' le_rfl freqLines_time_rpow
      _ = (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) * Kp * ENNReal.ofReal 4) *
            ∫⁻ ω, (ENNReal.ofReal ‖u - ⟪u, ω.val⟫ • ω.val‖)⁻¹ * E ω ∂scattering := by
          rw [← lintegral_const_mul' _ _ (by finiteness)]
          refine lintegral_congr fun ω => ?_
          ring
      _ ≤ (ENNReal.ofReal (ck a) * ENNReal.ofReal (bk b) *
            ENNReal.ofReal (nk b ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal 4) * ENNReal.ofReal 8 := by
          gcongr
      _ = _ := by
          have hn := (Real.rpow_pos_of_pos (nk_pos b) (-(1 / 2 : ℝ))).le
          rw [← ENNReal.ofReal_mul hca, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          unfold freqLinesBeta
          ring

/-! ### Volume estimate for the projected gain -/

/-- `R_k ≤ n_k²`. -/
private theorem freqLines_Rk_le (k : Lattice) : Rk k ≤ nk k ^ 2 := by
  have hn := one_le_nk k
  unfold Rk
  have h1 := freqLines_Lk_rpow_le_one k (β := 1 / 16) (by norm_num)
  have h2 : nk k ^ (3 / 2 : ℝ) ≤ nk k ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [Real.rpow_two] at h2
  have h3 : 0 ≤ nk k ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos (nk_pos k) _).le
  calc nk k ^ (3 / 2 : ℝ) * Lk k ^ (-(1 / 16) : ℝ) ≤ nk k ^ (3 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ _ := by rw [mul_one]; exact h2

/-- `b_k ≤ d_k n_k³`. -/
private theorem freqLines_bk_le (k : Lattice) : bk k ≤ dk k * nk k ^ 3 := by
  have hn := nk_pos k
  have hR := Rk_pos k
  have hb := bk_pos k
  have h : dk k * nk k ^ 3 = bk k * (nk k ^ 2 / Rk k) := by
    unfold dk ck; field_simp
  rw [h]
  have : 1 ≤ nk k ^ 2 / Rk k := by rw [le_div_iff₀ hR, one_mul]; exact freqLines_Rk_le k
  nlinarith

/-- `Cp` as a real number. -/
def freqLinesCp : ℝ := freqLinesPlaneConst.toReal

/-- Nonnegativity of the plane constant. -/
theorem freqLinesCp_nonneg : 0 ≤ freqLinesCp := ENNReal.toReal_nonneg

/-- The plane constant as a real number. -/
private theorem freqLinesCp_eq : freqLinesPlaneConst = ENNReal.ofReal freqLinesCp :=
  (ENNReal.ofReal_toReal freqLinesPlaneConst_ne_top).symm

/-- The time integral of the plane integral of a majorant, by the supremum bound. -/
theorem freqLines_time_plane (hΨ : MajorantBounds 1 Ψ) (a : Lattice) {ω : Vel} (hω : ‖ω‖ = 1) :
    ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a)) ≤
      ENNReal.ofReal (2 * bk a * freqLinesCp) := by
  calc ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a))
      ≤ ∫⁻ s in Icc (0 : ℝ) 2, ENNReal.ofReal (bk a) * freqLinesPlaneConst :=
        lintegral_mono fun s => freqLines_plane_sup hΨ a hω _
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, freqLinesCp_eq, ← ENNReal.ofReal_mul (bk_pos a).le,
          ← ENNReal.ofReal_mul (by have := bk_pos a; have := freqLinesCp_nonneg; positivity)]
        congr 1; ring

/-- The time integral of the plane integral of a majorant, by sweeping. -/
theorem freqLines_time_sweep {A : Vel → ℝ≥0∞} (hA : Measurable A)
    (a : Lattice) {ω : Vel} (hω : ‖ω‖ = 1) (hK : ⟪Kf a, ω⟫ ≠ 0) :
    ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, A ((p : Vel) + -(τ s • Kf a)) ≤
      (ENNReal.ofReal |⟪Kf a, ω⟫|)⁻¹ * ∫⁻ x, A x := by
  simp_rw [← sub_eq_add_neg]
  exact freqLines_sweep hω hA hK

/-- `K·ω = |K| (K/|K|)·ω`. -/
theorem freqLines_inner_unit {K : Vel} (hK : K ≠ 0) (ω : Vel) :
    |⟪K, ω⟫| = ‖K‖ * |⟪‖K‖⁻¹ • K, ω⟫| := by
  rw [real_inner_smul_left, abs_mul, abs_inv, abs_norm, ← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hK), one_mul]

/-- Volume estimate for the projected gain of the pair `(a, b)`: `C d_a c_b`. -/
theorem freqLines_H_l1 : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ (a b : Lattice) (V : Vel),
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ ≤
      C * ENNReal.ofReal (dk a * ck b) := by
  set c := 2 * freqLinesCp + 1 with hc
  have hc1 : 1 ≤ c := by have := freqLinesCp_nonneg; linarith
  refine ⟨ENNReal.ofReal (4 * c + 2 * freqLinesCp * (bk 0 / dk 0)), ENNReal.ofReal_ne_top, ?_⟩
  intro Ψ hΨ a b V
  have hda := dk_pos a
  have hcb := ck_pos b
  have hCp := freqLinesCp_nonneg
  unfold freqLinesH
  rw [freqLines_swap3 (μ := volume) (ν := volume.restrict (Icc (0 : ℝ) 2)) (ρ := scattering)
    (G := fun ζ s ω => freqLinesG Ψ a b V ζ s ω) (freqLinesG_measurable hΨ a b V)]
  -- the inner volume integral
  have hin : ∀ ω (s : ℝ), ∫⁻ ζ, freqLinesG Ψ a b V ζ s ω ≤
      (∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a))) *
        ENNReal.ofReal (ck b) := by
    intro ω s
    have h := freqLinesG_volume hΨ a b V s ω 1
    simp only [pow_one] at h
    rw [h]
    exact mul_le_mul' le_rfl (freqLines_line hΨ b _ _ (freqLines_sphere_norm ω))
  have hJ : ∀ ω : sphere (0 : Vel) 1,
      ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ ζ, freqLinesG Ψ a b V ζ s ω ≤
        (∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a))) * ENNReal.ofReal (ck b) := by
    intro ω
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun s => hin ω s
  refine (lintegral_mono hJ).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  by_cases ha : a = 0
  · calc (∫⁻ (ω : sphere (0 : Vel) 1), (∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a))) ∂scattering) * ENNReal.ofReal (ck b)
        ≤ (∫⁻ _ω : sphere (0 : Vel) 1, ENNReal.ofReal (2 * bk a * freqLinesCp) ∂scattering) *
            ENNReal.ofReal (ck b) :=
          mul_le_mul' (lintegral_mono fun ω =>
            freqLines_time_plane hΨ a (freqLines_sphere_norm ω)) le_rfl
      _ = ENNReal.ofReal (2 * bk a * freqLinesCp) * ENNReal.ofReal (ck b) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by have := bk_pos a; positivity),
            ← ENNReal.ofReal_mul (by have := bk_pos 0; have := dk_pos 0; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          subst ha
          have hd0 := dk_pos 0
          have h1 : 0 ≤ 4 * c * (dk 0 * ck b) := by positivity
          have h2 : 2 * bk 0 * freqLinesCp * ck b =
              2 * freqLinesCp * (bk 0 / dk 0) * (dk 0 * ck b) := by
            field_simp
          nlinarith
  · have hK1 : 1 ≤ ‖Kf a‖ := freqLines_one_le_norm_Kf ha
    have hK0 : Kf a ≠ 0 := by
      intro h; rw [h, norm_zero] at hK1; linarith
    obtain ⟨e, he, hKe⟩ : ∃ e : Vel, ‖e‖ = 1 ∧ ∀ ω : Vel, |⟪Kf a, ω⟫| = ‖Kf a‖ * |⟪e, ω⟫| :=
      ⟨_, freqLines_unit_norm hK0, freqLines_inner_unit hK0⟩
    have hbd : ∀ ω : sphere (0 : Vel) 1,
        ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a)) ≤
        ENNReal.ofReal (c * dk a) * (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-(3 / 4 : ℝ)) := by
      intro ω
      have hω := freqLines_sphere_norm ω
      by_cases ht : ⟪e, ω.val⟫ = 0
      · rw [ht, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
        exact le_top
      have htp : 0 < |⟪e, ω.val⟫| := abs_pos.mpr ht
      refine freqLines_interp (K := ‖Kf a‖) (by positivity) (by linarith) htp ?_ ?_
      · refine (freqLines_time_plane hΨ a hω).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := freqLines_bk_le a
        have h2 : nk a ^ 3 ≤ ‖Kf a‖ ^ 3 :=
          pow_le_pow_left₀ (nk_pos a).le (freqLines_nk_le_norm_Kf ha) 3
        have h3 : bk a ≤ dk a * ‖Kf a‖ ^ 3 := h1.trans (mul_le_mul_of_nonneg_left h2 hda.le)
        have h4 : 0 ≤ bk a := (bk_pos a).le
        nlinarith
      · have hKw : ⟪Kf a, ω.val⟫ ≠ 0 := by
          intro h
          have := hKe ω.val
          rw [h, abs_zero] at this
          have h5 : |⟪e, ω.val⟫| = 0 := by
            rcases mul_eq_zero.mp this.symm with h6 | h6
            · rw [h6] at hK1; linarith
            · exact h6
          exact ht (abs_eq_zero.mp h5)
        refine (freqLines_time_sweep (hΨ.measurable a) a hω hKw).trans ?_
        rw [hKe]
        calc (ENNReal.ofReal (‖Kf a‖ * |⟪e, ω.val⟫|))⁻¹ * ∫⁻ x, Ψ a x
            ≤ (ENNReal.ofReal (‖Kf a‖ * |⟪e, ω.val⟫|))⁻¹ * ENNReal.ofReal (dk a) :=
              mul_le_mul' le_rfl (freqLines_l1 hΨ a)
          _ = ENNReal.ofReal (dk a / (‖Kf a‖ * |⟪e, ω.val⟫|)) := by
              rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
                div_eq_mul_inv, mul_comm]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
              (by nlinarith) (by positivity))
    calc (∫⁻ (ω : sphere (0 : Vel) 1), (∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a))) ∂scattering) * ENNReal.ofReal (ck b)
        ≤ (∫⁻ ω, ENNReal.ofReal (c * dk a) * (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-(3 / 4 : ℝ))
            ∂scattering) * ENNReal.ofReal (ck b) := mul_le_mul' (lintegral_mono hbd) le_rfl
      _ ≤ (ENNReal.ofReal (c * dk a) * ENNReal.ofReal (1 / (1 - 3 / 4))) *
            ENNReal.ofReal (ck b) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (freqLines_angular_inner he (by norm_num) (by norm_num))) le_rfl
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by have := bk_pos 0; have := dk_pos 0; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ 2 * freqLinesCp * (bk 0 / dk 0) * (dk a * ck b) := by
            have := bk_pos 0; have := dk_pos 0; positivity
          norm_num
          nlinarith [mul_pos hda hcb]

/-! ### `L²` estimate for the projected gain -/

/-- Minkowski's inequality with a bound on the `L²` norms. -/
private theorem freqLines_sq_lintegral_le' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F : X → Y → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (N : X → ℝ≥0∞)
    (hN : ∀ x, ∫⁻ y, F x y ^ 2 ∂ν ≤ N x ^ 2) :
    ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ 2 ∂ν ≤ (∫⁻ x, N x ∂μ) ^ 2 := by
  refine (freqLines_sq_lintegral_le hF).trans ?_
  refine pow_le_pow_left₀ bot_le (lintegral_mono fun x => ?_) 2
  calc (∫⁻ y, F x y ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ (N x ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hN x) (by norm_num)
    _ = N x := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `(x^{-1/2})² = x⁻¹`. -/
private theorem freqLines_sq_rpow_half (x : ℝ≥0∞) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_neg_one]; norm_num

/-- `L²` estimate for the projected gain of the pair `(a, b)`: `C e_a (b_b c_b)^{1/2}`. -/
theorem freqLines_H_l2 : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ (a b : Lattice) (V : Vel),
    ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ) ^ 2 ≤
      (C * ENNReal.ofReal (ek a * freqLinesGamma b)) ^ 2 := by
  refine ⟨ENNReal.ofReal (2 * Real.sqrt 2 + 2 * (bk 0 / ek 0) * (freqLinesCp + 1)),
    ENNReal.ofReal_ne_top, ?_⟩
  intro Ψ hΨ a b V
  have hCp := freqLinesCp_nonneg
  have hea := ek_pos a
  have hγ := freqLinesGamma_pos b
  have hγ2 : freqLinesGamma b ^ 2 = bk b * ck b := by
    unfold freqLinesGamma; rw [Real.sq_sqrt (mul_pos (bk_pos b) (ck_pos b)).le]
  unfold freqLinesH
  have hswap : ∀ ζ, ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ ω, freqLinesG Ψ a b V ζ s ω ∂scattering =
      ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω) ∂scattering := fun ζ => by
    have hm : Measurable fun q : ℝ × sphere (0 : Vel) 1 => freqLinesG Ψ a b V ζ q.1 q.2 :=
      freqLinesG_measurable' hΨ a b V measurable_const measurable_fst measurable_snd
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [hswap]
  have hg0 : Measurable fun q : (sphere (0 : Vel) 1 × Vel) × ℝ => freqLinesG Ψ a b V q.1.2 q.2 q.1.1 :=
    freqLinesG_measurable' hΨ a b V (measurable_snd.comp measurable_fst) measurable_snd
      (measurable_fst.comp measurable_fst)
  have hg : Measurable (Function.uncurry fun (ω : sphere (0 : Vel) 1) (ζ : Vel) =>
      ∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω) :=
    hg0.lintegral_prod_right'
  -- the square of the time integral at fixed direction
  have hQ : ∀ ω : sphere (0 : Vel) 1,
      ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω) ^ 2 ≤
        2 * ENNReal.ofReal (bk b * ck b) * ∫⁻ s in Icc (0 : ℝ) 2,
          ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a)) ^ 2 := by
    intro ω
    have hm1 : ∀ ζ, Measurable fun s => freqLinesG Ψ a b V ζ s ω := fun ζ =>
      freqLinesG_measurable' hΨ a b V measurable_const measurable_id measurable_const
    calc ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω) ^ 2
        ≤ ∫⁻ ζ, 2 * ∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω ^ 2 :=
          lintegral_mono fun ζ => freqLines_cs_time (hm1 ζ)
      _ = 2 * ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ ζ, freqLinesG Ψ a b V ζ s ω ^ 2 := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          congr 1
          have hm : Measurable fun q : Vel × ℝ => freqLinesG Ψ a b V q.1 q.2 ω ^ 2 :=
            (freqLinesG_measurable' hΨ a b V measurable_fst measurable_snd
              measurable_const).pow_const 2
          exact lintegral_lintegral_swap hm.aemeasurable
      _ ≤ 2 * ∫⁻ s in Icc (0 : ℝ) 2, (∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
            Ψ a ((p : Vel) + -(τ s • Kf a)) ^ 2) * ENNReal.ofReal (bk b * ck b) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun s => ?_)
          rw [freqLinesG_volume hΨ a b V s ω 2]
          refine mul_le_mul' le_rfl ?_
          calc ∫⁻ t : ℝ, Ψ b (-(τ s • Kf b) + t • ω.val) ^ 2
              ≤ ∫⁻ t : ℝ, ENNReal.ofReal (bk b) * Ψ b (-(τ s • Kf b) + t • ω.val) :=
                lintegral_mono fun t => freqLines_sq_le hΨ b _
            _ = ENNReal.ofReal (bk b) * ∫⁻ t : ℝ, Ψ b (-(τ s • Kf b) + t • ω.val) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (bk b) * ENNReal.ofReal (ck b) :=
                mul_le_mul' le_rfl (freqLines_line hΨ b _ _ (freqLines_sphere_norm ω))
            _ = _ := (ENNReal.ofReal_mul (bk_pos b).le).symm
      _ = _ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; ring
  by_cases ha : a = 0
  · set N : ℝ≥0∞ := ENNReal.ofReal (2 * freqLinesGamma b * bk a * (freqLinesCp + 1))
    have hN : ∀ ω : sphere (0 : Vel) 1,
        ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω) ^ 2 ≤ N ^ 2 := by
      intro ω
      refine (hQ ω).trans ?_
      have hP : ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a)) ^ 2 ≤
          ENNReal.ofReal (2 * bk a ^ 2 * freqLinesCp) := by
        calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 2, ENNReal.ofReal (bk a) ^ 2 * freqLinesPlaneConst :=
              lintegral_mono fun s => freqLines_plane_sup_sq hΨ a (freqLines_sphere_norm ω) _
          _ = _ := by
              rw [setLIntegral_const, Real.volume_Icc, freqLinesCp_eq,
                ← ENNReal.ofReal_pow (bk_pos a).le, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      calc 2 * ENNReal.ofReal (bk b * ck b) * ∫⁻ s in Icc (0 : ℝ) 2,
            ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a)) ^ 2
          ≤ 2 * ENNReal.ofReal (bk b * ck b) * ENNReal.ofReal (2 * bk a ^ 2 * freqLinesCp) :=
            mul_le_mul' le_rfl hP
        _ ≤ N ^ 2 := by
            have hba := (bk_pos a).le
            have hbc := (mul_pos (bk_pos b) (ck_pos b)).le
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : freqLinesCp ≤ (freqLinesCp + 1) ^ 2 := by nlinarith
            calc 2 * (bk b * ck b) * (2 * bk a ^ 2 * freqLinesCp)
                = 4 * freqLinesGamma b ^ 2 * bk a ^ 2 * freqLinesCp := by rw [hγ2]; ring
              _ ≤ 4 * freqLinesGamma b ^ 2 * bk a ^ 2 * (freqLinesCp + 1) ^ 2 := by gcongr
              _ = _ := by ring
    refine (freqLines_sq_lintegral_le' hg (fun _ => N) hN).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine pow_le_pow_left₀ bot_le ?_ 2
    rw [← ENNReal.ofReal_mul (by have := bk_pos 0; have := ek_pos 0; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    subst ha
    have he0 := ek_pos 0
    have h2 : 2 * freqLinesGamma b * bk 0 * (freqLinesCp + 1) =
        2 * (bk 0 / ek 0) * (freqLinesCp + 1) * (ek 0 * freqLinesGamma b) := by
      field_simp
    have h3 : 0 ≤ 2 * Real.sqrt 2 * (ek 0 * freqLinesGamma b) := by positivity
    nlinarith
  · have hK1 : 1 ≤ ‖Kf a‖ := freqLines_one_le_norm_Kf ha
    have hK0 : Kf a ≠ 0 := by
      intro h; rw [h, norm_zero] at hK1; linarith
    obtain ⟨e, he, hKe⟩ : ∃ e : Vel, ‖e‖ = 1 ∧ ∀ ω : Vel, |⟪Kf a, ω⟫| = ‖Kf a‖ * |⟪e, ω⟫| :=
      ⟨_, freqLines_unit_norm hK0, freqLines_inner_unit hK0⟩
    set N : sphere (0 : Vel) 1 → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal (Real.sqrt 2 * ek a * freqLinesGamma b) *
        (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-(1 / 2 : ℝ))
    have hN : ∀ ω : sphere (0 : Vel) 1,
        ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesG Ψ a b V ζ s ω) ^ 2 ≤ N ω ^ 2 := by
      intro ω
      have hω := freqLines_sphere_norm ω
      by_cases ht : ⟪e, ω.val⟫ = 0
      · have : N ω = ⊤ := by
          simp only [N]
          rw [ht, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
        rw [this]; simp
      have htp : 0 < |⟪e, ω.val⟫| := abs_pos.mpr ht
      have hKw : ⟪Kf a, ω.val⟫ ≠ 0 := by
        intro h
        have := hKe ω.val
        rw [h, abs_zero] at this
        have h5 : |⟪e, ω.val⟫| = 0 := by
          rcases mul_eq_zero.mp this.symm with h6 | h6
          · rw [h6] at hK1; linarith
          · exact h6
        exact ht (abs_eq_zero.mp h5)
      refine (hQ ω).trans ?_
      have hP : ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a)) ^ 2 ≤
          (ENNReal.ofReal |⟪e, ω.val⟫|)⁻¹ * ENNReal.ofReal (ek a) ^ 2 := by
        refine (freqLines_time_sweep (A := fun x => Ψ a x ^ 2) ((hΨ.measurable a).pow_const 2)
          a hω hKw).trans ?_
        refine mul_le_mul' ?_ (freqLines_l2 hΨ a)
        rw [hKe]
        refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
        nlinarith
      calc 2 * ENNReal.ofReal (bk b * ck b) * ∫⁻ s in Icc (0 : ℝ) 2,
            ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a)) ^ 2
          ≤ 2 * ENNReal.ofReal (bk b * ck b) *
              ((ENNReal.ofReal |⟪e, ω.val⟫|)⁻¹ * ENNReal.ofReal (ek a) ^ 2) :=
            mul_le_mul' le_rfl hP
        _ = N ω ^ 2 := by
            simp only [N]
            rw [mul_pow, freqLines_sq_rpow_half,
              ← ENNReal.ofReal_pow (show 0 ≤ Real.sqrt 2 * ek a * freqLinesGamma b by positivity),
              ← ENNReal.ofReal_pow (ek_pos a).le]
            have h7 : (Real.sqrt 2 * ek a * freqLinesGamma b) ^ 2 = 2 * (bk b * ck b) * ek a ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hγ2]; ring
            have hbc : (0 : ℝ) ≤ bk b * ck b := (mul_pos (bk_pos b) (ck_pos b)).le
            have e1 : ENNReal.ofReal (2 * (bk b * ck b) * ek a ^ 2) =
                2 * ENNReal.ofReal (bk b * ck b) * ENNReal.ofReal (ek a ^ 2) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat]
            rw [h7, e1]
            ring
    refine (freqLines_sq_lintegral_le' hg N hN).trans ?_
    refine pow_le_pow_left₀ bot_le ?_ 2
    calc ∫⁻ ω, N ω ∂scattering
        = ENNReal.ofReal (Real.sqrt 2 * ek a * freqLinesGamma b) *
            ∫⁻ ω, (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-(1 / 2 : ℝ)) ∂scattering :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.sqrt 2 * ek a * freqLinesGamma b) *
            ENNReal.ofReal (1 / (1 - 1 / 2)) :=
          mul_le_mul' le_rfl (freqLines_angular_inner he (by norm_num) (by norm_num))
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by have := bk_pos 0; have := ek_pos 0; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ 2 * (bk 0 / ek 0) * (freqLinesCp + 1) * (ek a * freqLinesGamma b) := by
            have := bk_pos 0; have := ek_pos 0; positivity
          norm_num
          nlinarith [mul_pos hea hγ]

/-! ### The loss -/

/-- (4.6): the time integral of `Φ_j(t, 0)` is `O(d_j)`. -/
theorem freqLines_loss_time : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ j : Lattice,
    ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) ≤ ENNReal.ofReal (C * dk j) := by
  refine ⟨1 + 2 * (bk 0 / dk 0), by have := bk_pos 0; have := dk_pos 0; positivity, ?_⟩
  intro Ψ hΨ j
  have hdj := dk_pos j
  by_cases hj : j = 0
  · calc ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j))
        ≤ ∫⁻ s in Icc (0 : ℝ) 2, ENNReal.ofReal (bk j) :=
          lintegral_mono fun s => freqLines_sup' hΨ j _
      _ = ENNReal.ofReal (bk j * 2) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (bk_pos j).le]; norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          subst hj
          have h2 : bk 0 * 2 = 2 * (bk 0 / dk 0) * dk 0 := by field_simp
          rw [h2]
          nlinarith
  · have hK := freqLines_nk_le_norm_Kf hj
    have hn := nk_pos j
    calc ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j))
        ≤ ∫⁻ s, Ψ j (-(Kf j) + s • Kf j) := by
          refine (lintegral_mono fun s => le_of_eq ?_).trans (setLIntegral_le_lintegral _ _)
          congr 1
          simp only [τ]
          module
      _ ≤ (ENNReal.ofReal ‖Kf j‖)⁻¹ * ENNReal.ofReal (ck j) :=
          freqLines_line_scale (hΨ.measurable j) (ENNReal.ofReal_pos.mpr (ck_pos j)).ne'
            (freqLines_line hΨ j) _ _
      _ = ENNReal.ofReal (ck j / ‖Kf j‖) := by
          rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
            div_eq_mul_inv, mul_comm]
      _ ≤ ENNReal.ofReal (dk j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold dk
          exact div_le_div_of_nonneg_left (ck_pos j).le hn hK
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ 2 * (bk 0 / dk 0) * dk j := by
            have := bk_pos 0; have := dk_pos 0; positivity
          nlinarith

/-- Line bound for one loss pair. -/
theorem freqLines_loss_line (hΨ : MajorantBounds 1 Ψ) (p j : Lattice) (z u : Vel) (hu : ‖u‖ = 1) :
    ∫⁻ r : ℝ, ∫⁻ s in Icc (0 : ℝ) 2, Ψ p (z + r • u + τ s • Kf j) * Ψ j (-(τ s • Kf j)) ≤
      ENNReal.ofReal (ck p) * ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) := by
  have hp := hΨ.measurable p
  have hj := hΨ.measurable j
  have hm : Measurable (Function.uncurry fun (r s : ℝ) =>
      Ψ p (z + r • u + τ s • Kf j) * Ψ j (-(τ s • Kf j))) := by
    unfold Function.uncurry τ; fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  calc ∫⁻ r, Ψ p (z + r • u + τ s • Kf j) * Ψ j (-(τ s • Kf j))
      = (∫⁻ r, Ψ p ((z + τ s • Kf j) + r • u)) * Ψ j (-(τ s • Kf j)) := by
        rw [← lintegral_mul_const (f := fun r : ℝ => Ψ p ((z + τ s • Kf j) + r • u)) _
          (hp.comp (by fun_prop))]
        refine lintegral_congr fun r => ?_
        rw [add_right_comm]
    _ ≤ _ := mul_le_mul' (freqLines_line hΨ p _ u hu) le_rfl

/-- `L¹` bound for one loss pair. -/
theorem freqLines_loss_l1 (hΨ : MajorantBounds 1 Ψ) (p j : Lattice) :
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, Ψ p (ζ + τ s • Kf j) * Ψ j (-(τ s • Kf j)) ≤
      ENNReal.ofReal (dk p) * ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) := by
  have hp := hΨ.measurable p
  have hj := hΨ.measurable j
  have hm : Measurable (Function.uncurry fun (ζ : Vel) (s : ℝ) =>
      Ψ p (ζ + τ s • Kf j) * Ψ j (-(τ s • Kf j))) := by
    unfold Function.uncurry τ; fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  rw [lintegral_mul_const (f := fun ζ => Ψ p (ζ + τ s • Kf j)) _ (hp.comp (by fun_prop)),
    lintegral_add_right_eq_self (fun ζ => Ψ p ζ) (τ s • Kf j)]
  exact mul_le_mul' (freqLines_l1 hΨ p) le_rfl

/-- `L²` bound for one loss pair. -/
theorem freqLines_loss_l2 (hΨ : MajorantBounds 1 Ψ) (p j : Lattice) :
    ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, Ψ p (ζ + τ s • Kf j) * Ψ j (-(τ s • Kf j))) ^ 2 ≤
      (ENNReal.ofReal (ek p) * ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j))) ^ 2 := by
  have hp := hΨ.measurable p
  have hj := hΨ.measurable j
  have hm : Measurable (Function.uncurry fun (s : ℝ) (ζ : Vel) =>
      Ψ p (ζ + τ s • Kf j) * Ψ j (-(τ s • Kf j))) := by
    unfold Function.uncurry τ; fun_prop
  refine (freqLines_sq_lintegral_le' (μ := volume.restrict (Icc (0 : ℝ) 2)) hm
    (fun s => ENNReal.ofReal (ek p) * Ψ j (-(τ s • Kf j))) fun s => ?_).trans ?_
  · simp_rw [mul_pow]
    rw [lintegral_mul_const (f := fun ζ => Ψ p (ζ + τ s • Kf j) ^ 2) _
        ((hp.comp (by fun_prop)).pow_const 2),
      lintegral_add_right_eq_self (fun ζ => Ψ p ζ ^ 2) (τ s • Kf j)]
    exact mul_le_mul' (freqLines_l2 hΨ p) le_rfl
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end BoltzmannBlowup.Torus
