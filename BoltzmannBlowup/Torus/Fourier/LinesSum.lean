module

public import BoltzmannBlowup.Torus.Fourier.LinesPair

/-!
# Lines and planes in frequency space: summation over the pairs (§4.3, `eq:four`)

The source majorant is dominated by a sum over `p` of a projected gain for
the pair `(p, k - p)` (ordered so that the larger frequency comes first) and
a loss; the pair estimates of `Fourier.LinesPair` are summed with the
convolution lemma. This gives the last three bounds of (4.3) for the source.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

variable {Ψ : Lattice → Vel → ℝ≥0∞}

/-- The convolution lemma with an `ℝ≥0∞`-valued sequence and a disjunctive
hypothesis. -/
theorem freqLines_conv_e {X Y : Lattice → ℝ} {u : Lattice → ℝ≥0∞} {C : ℝ} (k : Lattice)
    (hC : 0 ≤ C) (hX : FreqLinesQM X C) (hX0 : ∀ p, 0 ≤ X p) (hY0 : ∀ p, 0 ≤ Y p)
    (hY : Summable Y)
    (hu : ∀ p, (‖lat (k - p)‖ ≤ ‖lat p‖ ∧ u p ≤ ENNReal.ofReal (X p * Y (k - p))) ∨
      (‖lat p‖ ≤ ‖lat (k - p)‖ ∧ u p ≤ ENNReal.ofReal (X (k - p) * Y p))) :
    ∑' p, u p ≤ ENNReal.ofReal (C * X k * (2 * ∑' p, Y p)) := by
  have hYs : Summable fun p => Y (k - p) := by
    have : (fun p => Y (k - p)) = Y ∘ (Equiv.subLeft k) := rfl
    rw [this, (Equiv.subLeft k).summable_iff]; exact hY
  have hYt : ∑' p, Y (k - p) = ∑' p, Y p := by
    have : (fun p => Y (k - p)) = Y ∘ (Equiv.subLeft k) := rfl
    rw [this]; exact (Equiv.subLeft k).tsum_eq Y
  have hXk : 0 ≤ C * X k := mul_nonneg hC (hX0 k)
  have hb : ∀ p, u p ≤ ENNReal.ofReal (C * X k * (Y p + Y (k - p))) := by
    intro p
    rcases hu p with ⟨h, h1⟩ | ⟨h, h1⟩
    · have h2 : ‖lat k‖ ≤ 2 * ‖lat p‖ := by
        rcases freqLines_norm_le_two_max k p with h3 | h3
        · exact h3
        · linarith
      have h4 := hX p k h2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      calc X p * Y (k - p) ≤ C * X k * Y (k - p) := mul_le_mul_of_nonneg_right h4 (hY0 _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hY0 p]) hXk
    · have h2 : ‖lat k‖ ≤ 2 * ‖lat (k - p)‖ := by
        rcases freqLines_norm_le_two_max k p with h3 | h3
        · linarith
        · exact h3
      have h4 := hX (k - p) k h2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      calc X (k - p) * Y p ≤ C * X k * Y p := mul_le_mul_of_nonneg_right h4 (hY0 _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hY0 (k - p)]) hXk
  have hs : Summable fun p => C * X k * (Y p + Y (k - p)) := (hY.add hYs).mul_left _
  calc ∑' p, u p ≤ ∑' p, ENNReal.ofReal (C * X k * (Y p + Y (k - p))) := tsum_le_tsum hb
    _ = ENNReal.ofReal (∑' p, C * X k * (Y p + Y (k - p))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg hXk
          (add_nonneg (hY0 _) (hY0 _))) hs).symm
    _ = _ := by rw [tsum_mul_left, (hY.tsum_add hYs), hYt]; ring_nf

/-! ### The gain in the projection representation -/

/-- `postV η 0 (-σ) = postW η 0 σ`. -/
private theorem freqLines_postV_neg (η σ : Vel) : postV η 0 (-σ) = postW η 0 σ := by
  unfold postV postW
  simp [smul_neg, sub_eq_add_neg]

/-- The gain integrand of `bobylevMajorant` is bounded by twice the projected gain,
in the order `(p, k - p)`. -/
theorem freqLines_gain_le₁ (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ∫⁻ σ, Ψ p (postV (ζ + τ s • Kf k) 0 σ.val - τ s • Kf p) *
      Ψ (k - p) (postW (ζ + τ s • Kf k) 0 σ.val - τ s • Kf (k - p)) ∂scattering ≤
      2 * freqLinesH Ψ p (k - p) (Kf k) s ζ := by
  have hp := hΨ.measurable p
  have hq := hΨ.measurable (k - p)
  exact freqLines_reflection_le (ζ + τ s • Kf k)
    (F := fun x y => Ψ p (x - τ s • Kf p) * Ψ (k - p) (y - τ s • Kf (k - p)))
    (by unfold Function.uncurry; fun_prop)

/-- The gain integrand of `bobylevMajorant` is bounded by twice the projected gain,
in the order `(k - p, p)`. -/
theorem freqLines_gain_le₂ (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ∫⁻ σ, Ψ p (postV (ζ + τ s • Kf k) 0 σ.val - τ s • Kf p) *
      Ψ (k - p) (postW (ζ + τ s • Kf k) 0 σ.val - τ s • Kf (k - p)) ∂scattering ≤
      2 * freqLinesH Ψ (k - p) p (Kf k) s ζ := by
  have hp := hΨ.measurable p
  have hq := hΨ.measurable (k - p)
  set η := ζ + τ s • Kf k
  have hm : Measurable fun σ : sphere (0 : Vel) 1 =>
      Ψ (k - p) (postV η 0 σ.val - τ s • Kf (k - p)) * Ψ p (postW η 0 σ.val - τ s • Kf p) := by
    unfold postV postW; fun_prop
  have h1 := measurePreserving_scattering_neg.lintegral_comp hm
  have h2 : ∀ σ : sphere (0 : Vel) 1, Ψ (k - p) (postV η 0 (-σ).val - τ s • Kf (k - p)) *
      Ψ p (postW η 0 (-σ).val - τ s • Kf p) =
      Ψ p (postV η 0 σ.val - τ s • Kf p) * Ψ (k - p) (postW η 0 σ.val - τ s • Kf (k - p)) := by
    intro σ
    have e1 : postV η 0 (-σ).val = postW η 0 σ.val := by
      rw [coe_neg_sphere, freqLines_postV_neg]
    have e2 : postW η 0 (-σ).val = postV η 0 σ.val := by
      rw [coe_neg_sphere, ← freqLines_postV_neg, neg_neg]
    rw [e1, e2, mul_comm]
  simp only [h2] at h1
  rw [h1]
  exact freqLines_reflection_le η
    (F := fun x y => Ψ (k - p) (x - τ s • Kf (k - p)) * Ψ p (y - τ s • Kf p))
    (by unfold Function.uncurry; fun_prop)

/-! ### The dominating sequence -/

/-- The ordered pair `(p, k - p)` or `(k - p, p)`, with the larger frequency first. -/
def freqLinesOrd (k p : Lattice) : Lattice × Lattice :=
  if ‖lat (k - p)‖ ≤ ‖lat p‖ then (p, k - p) else (k - p, p)

/-- The projected gain term for the pair `p`. -/
def freqLinesGain (Ψ : Lattice → Vel → ℝ≥0∞) (k p : Lattice) (s : ℝ) (ζ : Vel) : ℝ≥0∞ :=
  2 * freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s ζ

/-- The loss term for the pair `p`. -/
private def freqLinesLoss (Ψ : Lattice → Vel → ℝ≥0∞) (k p : Lattice) (s : ℝ) (ζ : Vel) : ℝ≥0∞ :=
  Ψ p (ζ + τ s • Kf (k - p)) * Ψ (k - p) (-(τ s • Kf (k - p)))

/-- The time-integrated majorant of the `p`-th term of the source majorant. -/
private def freqLinesU (Ψ : Lattice → Vel → ℝ≥0∞) (k p : Lattice) (ζ : Vel) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) 2, (freqLinesGain Ψ k p s ζ + freqLinesLoss Ψ k p s ζ)

/-- Joint measurability of the projected gain. -/
private theorem freqLinesH_measurable (hΨ : MajorantBounds 1 Ψ) (a b : Lattice) (V : Vel) :
    Measurable fun q : ℝ × Vel => freqLinesH Ψ a b V q.1 q.2 := by
  unfold freqLinesH
  have h : Measurable fun x : (ℝ × Vel) × sphere (0 : Vel) 1 =>
      freqLinesG Ψ a b V x.1.2 x.1.1 x.2 :=
    freqLinesG_measurable' hΨ a b V (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.lintegral_prod_right'

/-- Joint measurability of the gain term. -/
theorem freqLinesGain_measurable (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) :
    Measurable fun q : ℝ × Vel => freqLinesGain Ψ k p q.1 q.2 := by
  unfold freqLinesGain
  exact (freqLinesH_measurable hΨ _ _ _).const_mul _

/-- Joint measurability of the loss term. -/
private theorem freqLinesLoss_measurable (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) :
    Measurable fun q : ℝ × Vel => freqLinesLoss Ψ k p q.1 q.2 := by
  have h1 := hΨ.measurable p
  have h2 := hΨ.measurable (k - p)
  unfold freqLinesLoss τ
  fun_prop

/-- Measurability of `freqLinesU`. -/
private theorem freqLinesU_measurable (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) :
    Measurable (freqLinesU Ψ k p) := by
  unfold freqLinesU
  have h : Measurable fun q : Vel × ℝ => freqLinesGain Ψ k p q.2 q.1 + freqLinesLoss Ψ k p q.2 q.1 :=
    ((freqLinesGain_measurable hΨ k p).comp measurable_swap).add
      ((freqLinesLoss_measurable hΨ k p).comp measurable_swap)
  exact h.lintegral_prod_right'

/-- The `bobylevMajorant` at `η = ζ + τ K_k` is dominated term by term. -/
private theorem freqLines_bobylev_le (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (s : ℝ) (ζ : Vel) :
    bobylevMajorant Ψ k s (ζ + τ s • Kf k) ≤
      ∑' p, (freqLinesGain Ψ k p s ζ + freqLinesLoss Ψ k p s ζ) := by
  unfold bobylevMajorant
  refine tsum_le_tsum fun p => add_le_add ?_ (le_of_eq ?_)
  · unfold freqLinesGain freqLinesOrd
    split_ifs
    · exact freqLines_gain_le₁ hΨ k p s ζ
    · exact freqLines_gain_le₂ hΨ k p s ζ
  · unfold freqLinesLoss
    congr 2
    rw [freqLines_Kf_sub, smul_sub]
    abel

/-- The source majorant is dominated by `∑' p, freqLinesU`. -/
private theorem freqLines_source_le (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (ζ : Vel) :
    sourceMajorant Ψ k ζ ≤ ∑' p, freqLinesU Ψ k p ζ := by
  unfold sourceMajorant freqLinesU
  refine (lintegral_mono fun s => freqLines_bobylev_le hΨ k s ζ).trans (le_of_eq ?_)
  refine lintegral_tsum fun p => ?_
  exact (((freqLinesGain_measurable hΨ k p).add (freqLinesLoss_measurable hΨ k p)).comp
    (measurable_id.prodMk measurable_const)).aemeasurable

/-! ### The pair estimates with a common constant -/

/-- Absorbing a finite constant into a real one. -/
theorem freqLines_const_le {C : ℝ≥0∞} (hC : C ≠ ⊤) {A x : ℝ} (hA : C.toReal ≤ A) (hx : 0 ≤ x) :
    C * ENNReal.ofReal x ≤ ENNReal.ofReal (A * x) := by
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA hx)

/-- The pair and loss estimates with one constant. -/
private theorem freqLines_consts : ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞}, MajorantBounds 1 Ψ →
    (∀ (a b : Lattice) (V z u : Vel), ‖u‖ = 1 →
      ∫⁻ r : ℝ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s (z + r • u) ≤
        ENNReal.ofReal (A * (ck a * freqLinesBeta b))) ∧
    (∀ (a b : Lattice) (V : Vel), ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ ≤
        ENNReal.ofReal (A * (dk a * ck b))) ∧
    (∀ (a b : Lattice) (V : Vel), ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ) ^ 2 ≤
        ENNReal.ofReal (A * (ek a * freqLinesGamma b)) ^ 2) ∧
    (∀ j : Lattice, ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) ≤ ENNReal.ofReal (A * dk j)) := by
  obtain ⟨C1, hC1, h1⟩ := freqLines_H_line
  obtain ⟨C2, hC2, h2⟩ := freqLines_H_l1
  obtain ⟨C3, hC3, h3⟩ := freqLines_H_l2
  obtain ⟨Cl, hCl, hl⟩ := freqLines_loss_time
  have t1 := (ENNReal.toReal_nonneg (a := C1))
  have t2 := (ENNReal.toReal_nonneg (a := C2))
  have t3 := (ENNReal.toReal_nonneg (a := C3))
  refine ⟨C1.toReal + C2.toReal + C3.toReal + Cl, by positivity, fun {Ψ} hΨ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b V z u hu
    exact (h1 hΨ a b V z u hu).trans (freqLines_const_le hC1 (by linarith)
      (mul_pos (ck_pos a) (freqLinesBeta_pos b)).le)
  · intro a b V
    exact (h2 hΨ a b V).trans (freqLines_const_le hC2 (by linarith)
      (mul_pos (dk_pos a) (ck_pos b)).le)
  · intro a b V
    exact (h3 hΨ a b V).trans (pow_le_pow_left₀ bot_le (freqLines_const_le hC3 (by linarith)
      (mul_pos (ek_pos a) (freqLinesGamma_pos b)).le) 2)
  · intro j
    exact (hl hΨ j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith) (dk_pos j).le))

/-! ### Splitting the `p`-th term -/

/-- `freqLinesU` splits into its gain and loss parts. -/
private theorem freqLinesU_eq (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) (ζ : Vel) :
    freqLinesU Ψ k p ζ = 2 * (∫⁻ s in Icc (0 : ℝ) 2,
        freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s ζ) +
      ∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s ζ := by
  unfold freqLinesU freqLinesGain
  have hm : Measurable fun s => freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s ζ :=
    (freqLinesH_measurable hΨ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k)).comp
      (f := fun s : ℝ => (s, ζ)) (measurable_id.prodMk measurable_const)
  rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul _ hm]

/-- Measurability of time integrals along a measurable map. -/
theorem freqLines_int_measurable {Y : Type*} [MeasurableSpace Y] {f : ℝ × Vel → ℝ≥0∞}
    (hf : Measurable f) {φ : Y → Vel} (hφ : Measurable φ) :
    Measurable fun y => ∫⁻ s in Icc (0 : ℝ) 2, f (s, φ y) := by
  have h : Measurable fun q : Y × ℝ => f (q.2, φ q.1) := hf.comp (by fun_prop)
  exact h.lintegral_prod_right'

/-- Integrals of `freqLinesU` split into gain and loss parts. -/
private theorem freqLinesU_int (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {φ : Y → Vel} (hφ : Measurable φ) :
    ∫⁻ y, freqLinesU Ψ k p (φ y) ∂μ = 2 * (∫⁻ y, (∫⁻ s in Icc (0 : ℝ) 2,
        freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s (φ y)) ∂μ) +
      ∫⁻ y, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s (φ y)) ∂μ := by
  simp_rw [freqLinesU_eq hΨ]
  have hm : Measurable fun y => ∫⁻ s in Icc (0 : ℝ) 2,
      freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s (φ y) :=
    freqLines_int_measurable (freqLinesH_measurable hΨ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k)) hφ
  rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul _ hm]

/-- `x ≤ y²` gives `x^{1/2} ≤ y`. -/
private theorem freqLines_sqrt_le {x y : ℝ≥0∞} (h : x ≤ y ^ 2) : x ^ (1 / 2 : ℝ) ≤ y := by
  calc x ^ (1 / 2 : ℝ) ≤ (y ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = y := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- Minkowski for the gain and loss parts of `freqLinesU`. -/
private theorem freqLinesU_l2 (hΨ : MajorantBounds 1 Ψ) (k p : Lattice) :
    (∫⁻ ζ, freqLinesU Ψ k p ζ ^ 2) ^ (1 / 2 : ℝ) ≤
      2 * ((∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2,
        freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s ζ) ^ 2) ^ (1 / 2 : ℝ)) +
      (∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s ζ) ^ 2) ^ (1 / 2 : ℝ) := by
  have hm : Measurable fun ζ => ∫⁻ s in Icc (0 : ℝ) 2,
      freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s ζ :=
    freqLines_int_measurable (freqLinesH_measurable hΨ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k))
      measurable_id
  have hl : Measurable fun ζ => ∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s ζ :=
    freqLines_int_measurable (freqLinesLoss_measurable hΨ k p) measurable_id
  have h := ENNReal.lintegral_Lp_add_le (μ := volume) (hm.const_mul 2).aemeasurable
    hl.aemeasurable (p := 2) (by norm_num)
  simp only [ENNReal.rpow_two, Pi.add_apply] at h
  simp_rw [freqLinesU_eq hΨ]
  refine h.trans (add_le_add (le_of_eq ?_) le_rfl)
  simp_rw [mul_pow]
  rw [lintegral_const_mul _ (hm.pow_const 2), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ### Summation -/

/-- Combining the gain and loss bounds. -/
private theorem freqLines_comb {g L : ℝ≥0∞} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hg : g ≤ ENNReal.ofReal x) (hL : L ≤ ENNReal.ofReal y * ENNReal.ofReal z) :
    2 * g + L ≤ ENNReal.ofReal (2 * x + y * z) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul hy, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul' le_rfl hg) hL

/-- The line estimate for `M = 1`. -/
private theorem freqLines_sum_line (hΨ : MajorantBounds 1 Ψ) {A : ℝ} (hA : 0 ≤ A)
    (h1 : ∀ (a b : Lattice) (V z u : Vel), ‖u‖ = 1 →
      ∫⁻ r : ℝ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s (z + r • u) ≤
        ENNReal.ofReal (A * (ck a * freqLinesBeta b)))
    (hl : ∀ j : Lattice, ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) ≤
      ENNReal.ofReal (A * dk j))
    (k : Lattice) (z u : Vel) (hu : ‖u‖ = 1) :
    ∫⁻ r : ℝ, sourceMajorant Ψ k (z + r • u) ≤
      ENNReal.ofReal (2 ^ ((9 / 2 : ℝ) + 67 / 80) * ck k *
        (2 * ∑' p, (2 * A * freqLinesBeta p + A * ck p))) := by
  calc ∫⁻ r : ℝ, sourceMajorant Ψ k (z + r • u)
      ≤ ∫⁻ r : ℝ, ∑' p, freqLinesU Ψ k p (z + r • u) :=
        lintegral_mono fun r => freqLines_source_le hΨ k _
    _ = ∑' p, ∫⁻ r : ℝ, freqLinesU Ψ k p (z + r • u) :=
        lintegral_tsum fun p => ((freqLinesU_measurable hΨ k p).comp (by fun_prop)).aemeasurable
    _ ≤ _ := by
      refine freqLines_conv_e k (by positivity) freqLines_qm_ck (fun p => (ck_pos p).le)
        (fun p => by have := freqLinesBeta_pos p; have := ck_pos p; positivity)
        (((freqLinesBeta_summable.mul_left (2 * A))).add (freqLines_ck_summable.mul_left A))
        fun p => ?_
      have he := freqLinesU_int hΨ k p (μ := volume) (φ := fun r : ℝ => z + r • u) (by fun_prop)
      rw [he]
      have hL : ∫⁻ r : ℝ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s (z + r • u) ≤
          ENNReal.ofReal (ck p) * ENNReal.ofReal (A * dk (k - p)) := by
        unfold freqLinesLoss
        exact (freqLines_loss_line hΨ p (k - p) z u hu).trans (mul_le_mul' le_rfl (hl _))
      have hg := h1 (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) z u hu
      have hcp := ck_pos p
      have hcq := ck_pos (k - p)
      have hdq := freqLines_dk_le_ck (k - p)
      have hbp := freqLinesBeta_pos p
      have hbq := freqLinesBeta_pos (k - p)
      by_cases h : ‖lat (k - p)‖ ≤ ‖lat p‖
      · have ho : freqLinesOrd k p = (p, k - p) := by unfold freqLinesOrd; simp [h]
        simp only [ho] at hg ⊢
        refine Or.inl ⟨h, (freqLines_comb (by positivity) hcp.le
          (mul_nonneg hA (dk_pos _).le) hg hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := mul_le_mul_of_nonneg_left hdq (mul_nonneg hcp.le hA)
        nlinarith
      · have ho : freqLinesOrd k p = (k - p, p) := by unfold freqLinesOrd; simp [h]
        simp only [ho] at hg ⊢
        refine Or.inr ⟨(not_le.mp h).le, (freqLines_comb (by positivity) hcp.le
          (mul_nonneg hA (dk_pos _).le) hg hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := mul_le_mul_of_nonneg_left hdq (mul_nonneg hcp.le hA)
        nlinarith

/-- The volume estimate for `M = 1`. -/
theorem freqLines_sum_l1 (hΨ : MajorantBounds 1 Ψ) {A : ℝ} (hA : 0 ≤ A)
    (h2 : ∀ (a b : Lattice) (V : Vel), ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ ≤
        ENNReal.ofReal (A * (dk a * ck b)))
    (hl : ∀ j : Lattice, ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) ≤
      ENNReal.ofReal (A * dk j))
    (k : Lattice) :
    ∫⁻ ζ, sourceMajorant Ψ k ζ ≤
      ENNReal.ofReal (2 ^ ((11 / 2 : ℝ) + 67 / 80) * dk k * (2 * ∑' p, (3 * A * ck p))) := by
  calc ∫⁻ ζ, sourceMajorant Ψ k ζ
      ≤ ∫⁻ ζ, ∑' p, freqLinesU Ψ k p ζ := lintegral_mono fun ζ => freqLines_source_le hΨ k ζ
    _ = ∑' p, ∫⁻ ζ, freqLinesU Ψ k p ζ :=
        lintegral_tsum fun p => (freqLinesU_measurable hΨ k p).aemeasurable
    _ ≤ _ := by
      refine freqLines_conv_e k (by positivity) freqLines_qm_dk (fun p => (dk_pos p).le)
        (fun p => by have := ck_pos p; positivity)
        (freqLines_ck_summable.mul_left (3 * A)) fun p => ?_
      have he := freqLinesU_int hΨ k p (μ := volume) (φ := fun ζ : Vel => ζ) measurable_id
      rw [he]
      have hL : ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s ζ ≤
          ENNReal.ofReal (dk p) * ENNReal.ofReal (A * dk (k - p)) := by
        unfold freqLinesLoss
        exact (freqLines_loss_l1 hΨ p (k - p)).trans (mul_le_mul' le_rfl (hl _))
      have hg := h2 (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k)
      have hcp := ck_pos p
      have hcq := ck_pos (k - p)
      have hdp := dk_pos p
      have hdq := dk_pos (k - p)
      have hdcq := freqLines_dk_le_ck (k - p)
      have hdcp := freqLines_dk_le_ck p
      by_cases h : ‖lat (k - p)‖ ≤ ‖lat p‖
      · have ho : freqLinesOrd k p = (p, k - p) := by unfold freqLinesOrd; simp [h]
        simp only [ho] at hg ⊢
        refine Or.inl ⟨h, (freqLines_comb (by positivity) hdp.le
          (mul_nonneg hA hdq.le) hg hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := mul_le_mul_of_nonneg_left hdcq (mul_nonneg hdp.le hA)
        nlinarith
      · have ho : freqLinesOrd k p = (k - p, p) := by unfold freqLinesOrd; simp [h]
        simp only [ho] at hg ⊢
        refine Or.inr ⟨(not_le.mp h).le, (freqLines_comb (by positivity) hdp.le
          (mul_nonneg hA hdq.le) hg hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := mul_le_mul_of_nonneg_left hdcp (mul_nonneg hdq.le hA)
        nlinarith

/-- The `L²` estimate for `M = 1`. -/
private theorem freqLines_sum_l2 (hΨ : MajorantBounds 1 Ψ) {A : ℝ} (hA : 0 ≤ A)
    (h3 : ∀ (a b : Lattice) (V : Vel), ∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ) ^ 2 ≤
        ENNReal.ofReal (A * (ek a * freqLinesGamma b)) ^ 2)
    (hl : ∀ j : Lattice, ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) ≤
      ENNReal.ofReal (A * dk j))
    (k : Lattice) :
    ∫⁻ ζ, sourceMajorant Ψ k ζ ^ 2 ≤
      ENNReal.ofReal (2 ^ ((21 / 4 : ℝ) + 129 / 160) * ek k *
        (2 * ∑' p, (2 * A * freqLinesGamma p + A * ek p))) ^ 2 := by
  calc ∫⁻ ζ, sourceMajorant Ψ k ζ ^ 2
      ≤ ∫⁻ ζ, (∑' p, freqLinesU Ψ k p ζ) ^ 2 :=
        lintegral_mono fun ζ => pow_le_pow_left₀ bot_le (freqLines_source_le hΨ k ζ) 2
    _ ≤ (∑' p, (∫⁻ ζ, freqLinesU Ψ k p ζ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        freqLines_sq_tsum_le fun p => freqLinesU_measurable hΨ k p
    _ ≤ _ := by
      refine pow_le_pow_left₀ bot_le ?_ 2
      refine freqLines_conv_e k (by positivity) freqLines_qm_ek (fun p => (ek_pos p).le)
        (fun p => by have := freqLinesGamma_pos p; have := ek_pos p; positivity)
        ((freqLinesGamma_summable.mul_left (2 * A)).add (freqLines_ek_summable.mul_left A))
        fun p => ?_
      have hL : (∫⁻ ζ, (∫⁻ s in Icc (0 : ℝ) 2, freqLinesLoss Ψ k p s ζ) ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (ek p) * ENNReal.ofReal (A * dk (k - p)) := by
        refine freqLines_sqrt_le ?_
        unfold freqLinesLoss
        exact (freqLines_loss_l2 hΨ p (k - p)).trans
          (pow_le_pow_left₀ bot_le (mul_le_mul' le_rfl (hl _)) 2)
      have hg := freqLines_sqrt_le (h3 (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k))
      have hU := freqLinesU_l2 hΨ k p
      have hep := ek_pos p
      have heq := ek_pos (k - p)
      have hdq := dk_pos (k - p)
      have hgp := freqLinesGamma_pos p
      have hgq := freqLinesGamma_pos (k - p)
      have hdeq := freqLines_dk_le_ek (k - p)
      by_cases h : ‖lat (k - p)‖ ≤ ‖lat p‖
      · have ho : freqLinesOrd k p = (p, k - p) := by unfold freqLinesOrd; simp [h]
        simp only [ho] at hg hU ⊢
        refine Or.inl ⟨h, hU.trans <| (freqLines_comb (by positivity) hep.le
          (mul_nonneg hA hdq.le) hg hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := mul_le_mul_of_nonneg_left hdeq (mul_nonneg hep.le hA)
        nlinarith
      · have ho : freqLinesOrd k p = (k - p, p) := by unfold freqLinesOrd; simp [h]
        simp only [ho] at hg hU ⊢
        refine Or.inr ⟨(not_le.mp h).le, hU.trans <| (freqLines_comb (by positivity) hep.le
          (mul_nonneg hA hdq.le) hg hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := mul_le_mul_of_nonneg_left hdeq (mul_nonneg hep.le hA)
        nlinarith

/-! ### The estimate for `M = 1` and scaling -/

/-- The three estimates of §4.3 for `M = 1`. -/
private theorem freqLines_main_one : ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ k,
    (∀ a u : Vel, ‖u‖ = 1 →
      ∫⁻ r : ℝ, sourceMajorant Ψ k (a + r • u) ≤ ENNReal.ofReal (B * ck k)) ∧
    ∫⁻ ζ, sourceMajorant Ψ k ζ ≤ ENNReal.ofReal (B * dk k) ∧
    ∫⁻ ζ, sourceMajorant Ψ k ζ ^ 2 ≤ ENNReal.ofReal (B * ek k) ^ 2 := by
  obtain ⟨A, hA, hcon⟩ := freqLines_consts
  set Bc := 2 ^ ((9 / 2 : ℝ) + 67 / 80) * (2 * ∑' p, (2 * A * freqLinesBeta p + A * ck p))
  set Bd := 2 ^ ((11 / 2 : ℝ) + 67 / 80) * (2 * ∑' p, (3 * A * ck p))
  set Be := 2 ^ ((21 / 4 : ℝ) + 129 / 160) * (2 * ∑' p, (2 * A * freqLinesGamma p + A * ek p))
  have hBc : 0 ≤ Bc := by
    have : 0 ≤ ∑' p, (2 * A * freqLinesBeta p + A * ck p) := tsum_nonneg fun p => by
      have := freqLinesBeta_pos p; have := ck_pos p; positivity
    positivity
  have hBd : 0 ≤ Bd := by
    have : 0 ≤ ∑' p, (3 * A * ck p) := tsum_nonneg fun p => by have := ck_pos p; positivity
    positivity
  have hBe : 0 ≤ Be := by
    have : 0 ≤ ∑' p, (2 * A * freqLinesGamma p + A * ek p) := tsum_nonneg fun p => by
      have := freqLinesGamma_pos p; have := ek_pos p; positivity
    positivity
  refine ⟨Bc + Bd + Be, by positivity, fun {Ψ} hΨ k => ?_⟩
  obtain ⟨h1, h2, h3, hl⟩ := hcon hΨ
  refine ⟨fun a u hu => (freqLines_sum_line hΨ hA h1 hl k a u hu).trans ?_,
    (freqLines_sum_l1 hΨ hA h2 hl k).trans ?_,
    (freqLines_sum_l2 hΨ hA h3 hl k).trans (pow_le_pow_left₀ bot_le ?_ 2)⟩
  · refine ENNReal.ofReal_le_ofReal ?_
    have := ck_pos k
    have e : 2 ^ ((9 / 2 : ℝ) + 67 / 80) * ck k *
        (2 * ∑' p, (2 * A * freqLinesBeta p + A * ck p)) = Bc * ck k := by simp only [Bc]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) this.le
  · refine ENNReal.ofReal_le_ofReal ?_
    have := dk_pos k
    have e : 2 ^ ((11 / 2 : ℝ) + 67 / 80) * dk k * (2 * ∑' p, (3 * A * ck p)) = Bd * dk k := by
      simp only [Bd]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) this.le
  · refine ENNReal.ofReal_le_ofReal ?_
    have := ek_pos k
    have e : 2 ^ ((21 / 4 : ℝ) + 129 / 160) * ek k *
        (2 * ∑' p, (2 * A * freqLinesGamma p + A * ek p)) = Be * ek k := by simp only [Be]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) this.le

/-- Scaling of the four bounds. -/
theorem freqLines_bounds_smul {M c : ℝ} (h : MajorantBounds M Ψ) (hc : 0 ≤ c) :
    MajorantBounds (c * M) (fun k ζ => ENNReal.ofReal c * Ψ k ζ) where
  measurable k := (h.measurable k).const_mul _
  sup k ζ := by
    refine (mul_le_mul' le_rfl (h.sup k ζ)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc]
    ring_nf
  line k a u hu := by
    have hm : Measurable (fun r : ℝ => Ψ k (a + r • u)) := (h.measurable k).comp (by fun_prop)
    rw [lintegral_const_mul _ hm]
    refine (mul_le_mul' le_rfl (h.line k a u hu)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc]
    ring_nf
  l1 k := by
    rw [lintegral_const_mul _ (h.measurable k)]
    refine (mul_le_mul' le_rfl (h.l1 k)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc]
    ring_nf
  l2 k := by
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ ((h.measurable k).pow_const 2)]
    refine (mul_le_mul' le_rfl (h.l2 k)).trans (le_of_eq ?_)
    rw [← mul_pow, ← ENNReal.ofReal_mul hc]
    ring_nf

/-- The source majorant is quadratic. -/
private theorem freqLines_source_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice)
    (ζ : Vel) :
    sourceMajorant (fun p ζ => c * Ψ p ζ) k ζ = c ^ 2 * sourceMajorant Ψ k ζ := by
  have hb : ∀ s η, bobylevMajorant (fun p ζ => c * Ψ p ζ) k s η = c ^ 2 * bobylevMajorant Ψ k s η := by
    intro s η
    unfold bobylevMajorant
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext p
    have : ∀ a b : ℝ≥0∞, c * a * (c * b) = c ^ 2 * (a * b) := fun a b => by ring
    simp_rw [this]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc), mul_add]
  unfold sourceMajorant
  simp_rw [hb]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]

/-- §4.3 with general `M`. -/
theorem freqLines_main : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞),
    0 ≤ M → MajorantBounds M Ψ → ∀ k,
    (∀ a u : Vel, ‖u‖ = 1 →
      ∫⁻ r : ℝ, sourceMajorant Ψ k (a + r • u) ≤ ENNReal.ofReal (C * M ^ 2 * ck k)) ∧
    ∫⁻ ζ, sourceMajorant Ψ k ζ ≤ ENNReal.ofReal (C * M ^ 2 * dk k) ∧
    ∫⁻ ζ, sourceMajorant Ψ k ζ ^ 2 ≤ ENNReal.ofReal (C * M ^ 2 * ek k) ^ 2 := by
  obtain ⟨B, hB, hmain⟩ := freqLines_main_one
  refine ⟨B, hB, fun M Ψ hM hΨ k => ?_⟩
  rcases hM.eq_or_lt with hM0 | hMpos
  · subst hM0
    have h0 : ∀ p x, Ψ p x = 0 := fun p x =>
      le_antisymm ((hΨ.sup p x).trans (by simp)) bot_le
    have hs : ∀ ζ, sourceMajorant Ψ k ζ = 0 := by
      intro ζ
      unfold sourceMajorant bobylevMajorant
      simp [h0]
    simp [hs]
  · set Ψ' : Lattice → Vel → ℝ≥0∞ := fun p ζ => ENNReal.ofReal M⁻¹ * Ψ p ζ
    have hΨ' : MajorantBounds 1 Ψ' := by
      have := freqLines_bounds_smul hΨ (inv_nonneg.mpr hM)
      rwa [inv_mul_cancel₀ hMpos.ne'] at this
    have hΨe : Ψ = fun p ζ => ENNReal.ofReal M * Ψ' p ζ := by
      funext p ζ
      simp only [Ψ']
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM, mul_inv_cancel₀ hMpos.ne', ENNReal.ofReal_one,
        one_mul]
    have hsc : ∀ ζ, sourceMajorant Ψ k ζ = ENNReal.ofReal (M ^ 2) * sourceMajorant Ψ' k ζ := by
      intro ζ
      rw [hΨe, freqLines_source_smul _ ENNReal.ofReal_ne_top, ENNReal.ofReal_pow hM]
    obtain ⟨hl, h1, h2⟩ := hmain hΨ' k
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    refine ⟨fun a u hu => ?_, ?_, ?_⟩
    · simp_rw [hsc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (hl a u hu)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hM2]
      ring_nf
    · simp_rw [hsc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hM2]
      ring_nf
    · simp_rw [hsc, mul_pow]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine (mul_le_mul' le_rfl h2).trans (le_of_eq ?_)
      rw [← mul_pow, ← ENNReal.ofReal_mul hM2]
      ring_nf

end BoltzmannBlowup.Torus
