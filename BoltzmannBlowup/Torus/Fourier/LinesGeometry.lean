module

public import BoltzmannBlowup.Torus.Fourier.LinesSequence
public import BoltzmannBlowup.Collision.RadialSphere
public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Torus.Fourier.Reflection

/-!
# Geometry of lines and planes in frequency space (§4.3, `eq:four`)

* `freqLines_sq_tsum_le`, `freqLines_sq_lintegral_le`: Minkowski's inequality for
  `L²` norms of sums and integrals of non-negative functions.
* `freqLines_frame`, `freqLines_split`: orthogonal coordinates `η = t ω + p`, and the
  separation of `A(Π_ω η) B(P_ω η)`.
* `freqLines_sweep`: the planes `ω^⊥ - τ V` sweep the volume with Jacobian
  `|V·ω|`.
* `freqLines_plane_bracket`: the plane integral of `⟨·⟩^{-6}` is bounded
  uniformly.
* Angular integrals of `|e·ω|^{-α}` (`α < 1`) and `|Π_ω e|^{-3/2}`, the time
  integral of `|τ|^{-1/2}`, and the rescaling of line integrals.
* `freqLines_reflection_le`: the representation of the angular average by
  `η⁺ = Π_ω η`, `η⁻ = P_ω η` with density `2|η̂·ω| ≤ 2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Minkowski's inequality -/

/-- Minkowski's inequality for the `L²` norm of a countable sum. -/
theorem freqLines_sq_tsum_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ι : Type*}
    [Countable ι] {f : ι → Y → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y, (∑' i, f i y) ^ 2 ∂ν ≤ (∑' i, (∫⁻ y, f i y ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
  have hcs : ∀ i j, ∫⁻ y, f i y * f j y ∂ν ≤
      (∫⁻ y, f i y ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ y, f j y ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
    intro i j
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (hf i).aemeasurable (hf j).aemeasurable
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using h
  calc ∫⁻ y, (∑' i, f i y) ^ 2 ∂ν = ∫⁻ y, ∑' i, ∑' j, f i y * f j y ∂ν := by
        refine lintegral_congr fun y => ?_
        rw [sq, ← ENNReal.tsum_mul_right]
        congr 1; funext i
        rw [← ENNReal.tsum_mul_left]
    _ = ∑' i, ∑' j, ∫⁻ y, f i y * f j y ∂ν := by
        rw [lintegral_tsum (f := fun i y => ∑' j, f i y * f j y) fun i =>
          (Measurable.tsum fun j => (hf i).mul (hf j)).aemeasurable]
        congr 1; funext i
        exact lintegral_tsum (f := fun j y => f i y * f j y)
          fun j => ((hf i).mul (hf j)).aemeasurable
    _ ≤ ∑' i, ∑' j, (∫⁻ y, f i y ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ y, f j y ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
        tsum_le_tsum fun i => tsum_le_tsum fun j => hcs i j
    _ = _ := by
        rw [sq, ← ENNReal.tsum_mul_right]
        congr 1; funext i
        rw [← ENNReal.tsum_mul_left]

/-- Minkowski's inequality for the `L²` norm of an integral. -/
theorem freqLines_sq_lintegral_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F : X → Y → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ 2 ∂ν ≤ (∫⁻ x, (∫⁻ y, F x y ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ) ^ 2 := by
  set n := fun x => (∫⁻ y, F x y ^ 2 ∂ν) ^ (1 / 2 : ℝ) with hn_def
  have hFx : ∀ x, Measurable (F x) := fun x => hF.comp measurable_prodMk_left
  have hFy : ∀ y, Measurable fun x => F x y := fun y => hF.comp measurable_prodMk_right
  have hn : Measurable n := by
    have h1 : Measurable fun x => ∫⁻ y, F x y ^ 2 ∂ν :=
      (hF.pow_const 2).lintegral_prod_right' (f := fun q => F q.1 q.2 ^ 2)
    exact h1.pow_const _
  have hcs : ∀ x x', ∫⁻ y, F x y * F x' y ∂ν ≤ n x * n x' := by
    intro x x'
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (hFx x).aemeasurable (hFx x').aemeasurable
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using h
  have hG : Measurable fun q : (Y × X) × X => F q.1.2 q.1.1 * F q.2 q.1.1 := by
    have h1 : Measurable fun q : (Y × X) × X => F q.1.2 q.1.1 :=
      hF.comp (measurable_snd.comp measurable_fst |>.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable fun q : (Y × X) × X => F q.2 q.1.1 :=
      hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact h1.mul h2
  have hG' : ∀ x, Measurable fun q : X × Y => F x q.2 * F q.1 q.2 := by
    intro x
    exact ((hFx x).comp measurable_snd).mul (hF.comp (measurable_fst.prodMk measurable_snd))
  calc ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ 2 ∂ν = ∫⁻ y, ∫⁻ x, ∫⁻ x', F x y * F x' y ∂μ ∂μ ∂ν := by
        refine lintegral_congr fun y => ?_
        rw [sq, lintegral_lintegral_mul (hFy y).aemeasurable (hFy y).aemeasurable]
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ x', F x y * F x' y ∂μ ∂ν ∂μ :=
        lintegral_lintegral_swap (hG.lintegral_prod_right' (ν := μ)).aemeasurable
    _ = ∫⁻ x, ∫⁻ x', ∫⁻ y, F x y * F x' y ∂ν ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        exact lintegral_lintegral_swap ((hG' x).comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ x, ∫⁻ x', n x * n x' ∂μ ∂μ :=
        lintegral_mono fun x => lintegral_mono fun x' => hcs x x'
    _ = _ := by rw [lintegral_lintegral_mul hn.aemeasurable hn.aemeasurable, sq]

/-! ### Orthogonal coordinates -/

/-- Orthogonal coordinates `x = t ω + p` along a unit vector `ω`. -/
private theorem freqLines_frame {ω : Vel} (hω : ‖ω‖ = 1) {f : Vel → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Vel, f x) =
      ∫⁻ t : ℝ, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, f (t • ω + (p : Vel)) := by
  let K := Submodule.span ℝ {ω}
  let l : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton ω hω
  let L : Vel ≃ᵐ K × Kᗮ := K.orthogonalDecomposition.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (K × Kᗮ)).symm
  have hL : MeasurePreserving L volume volume :=
    K.orthogonalDecomposition.measurePreserving.trans (WithLp.volume_preserving_ofLp K Kᗮ)
  have hLs (q : K × Kᗮ) : L.symm q = (q.1 : Vel) + q.2 := by
    simp [L]
  have hf' : Measurable (fun q : K × Kᗮ => f ((q.1 : Vel) + q.2)) :=
    hf.comp (show Measurable (fun q : K × Kᗮ => (q.1 : Vel) + q.2) by fun_prop)
  have h := hL.symm.lintegral_comp hf
  simp only [hLs] at h
  rw [← h, Measure.volume_eq_prod, lintegral_prod _ hf'.aemeasurable,
    ← l.measurePreserving.lintegral_comp (hf'.lintegral_prod_right' (ν := volume))]
  rfl

/-- Vectors of `ω^⊥` are orthogonal to `ω`. -/
private theorem freqLines_inner_orth {ω : Vel} (p : (Submodule.span ℝ {ω})ᗮ) : ⟪(p : Vel), ω⟫ = 0 := by
  have h := p.property
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h
  rwa [real_inner_comm]

/-- Inner product with `ω` in the frame `t ω + p`. -/
private theorem freqLines_inner_frame {ω : Vel} (hω : ‖ω‖ = 1) (t : ℝ)
    (p : (Submodule.span ℝ {ω})ᗮ) : ⟪t • ω + (p : Vel), ω⟫ = t := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω,
    freqLines_inner_orth p]
  ring

/-- Separation of variables in orthogonal coordinates. -/
theorem freqLines_split {ω : Vel} (hω : ‖ω‖ = 1) {A B : Vel → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) :
    ∫⁻ η, A (η - ⟪η, ω⟫ • ω) * B (⟪η, ω⟫ • ω) =
      (∫⁻ p : (Submodule.span ℝ {ω})ᗮ, A p) * ∫⁻ t : ℝ, B (t • ω) := by
  rw [freqLines_frame hω (by fun_prop)]
  simp_rw [freqLines_inner_frame hω, add_sub_cancel_left]
  have hA' : Measurable fun p : (Submodule.span ℝ {ω})ᗮ => A p := hA.comp measurable_subtype_coe
  simp_rw [lintegral_mul_const _ hA']
  exact lintegral_const_mul _ (by fun_prop)

/-- Translation within the plane `ω^⊥`. -/
private theorem freqLines_plane_translate {ω : Vel} {f : Vel → ℝ≥0∞} (q : (Submodule.span ℝ {ω})ᗮ) :
    ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, f ((p : Vel) + q) =
      ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, f p :=
  lintegral_add_right_eq_self (fun p : (Submodule.span ℝ {ω})ᗮ => f p) q

/-- The planes `ω^⊥ - τ V`, `0 ≤ s ≤ 2`, sweep the volume with Jacobian `|V·ω|`. -/
theorem freqLines_sweep {ω : Vel} (hω : ‖ω‖ = 1) {A : Vel → ℝ≥0∞} (hA : Measurable A) {V : Vel}
    (hV : ⟪V, ω⟫ ≠ 0) :
    ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, A ((p : Vel) - τ s • V) ≤
      (ENNReal.ofReal |⟪V, ω⟫|)⁻¹ * ∫⁻ x, A x := by
  set c := ⟪V, ω⟫ with hc
  have hq : V - c • ω ∈ (Submodule.span ℝ {ω})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hω, real_inner_comm, ← hc]
    ring
  let q : (Submodule.span ℝ {ω})ᗮ := ⟨V - c • ω, hq⟩
  let g : ℝ → ℝ≥0∞ := fun t => ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, A (t • ω + (p : Vel))
  have hg : Measurable g :=
    (hA.comp (by fun_prop : Measurable fun z : ℝ × (Submodule.span ℝ {ω})ᗮ =>
      z.1 • ω + (z.2 : Vel))).lintegral_prod_right'
  have hstep : ∀ s, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, A ((p : Vel) - τ s • V) =
      g (c * (s - 1)) := by
    intro s
    have h1 : ∀ p : (Submodule.span ℝ {ω})ᗮ, (p : Vel) - τ s • V =
        (c * (s - 1)) • ω + (((p - τ s • q : (Submodule.span ℝ {ω})ᗮ)) : Vel) := by
      intro p
      simp only [q, τ, Submodule.coe_sub, Submodule.coe_smul]
      module
    simp_rw [h1]
    exact lintegral_sub_right_eq_self
      (fun p : (Submodule.span ℝ {ω})ᗮ => A ((c * (s - 1)) • ω + (p : Vel))) (τ s • q)
  calc ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, A ((p : Vel) - τ s • V)
      = ∫⁻ s in Icc (0 : ℝ) 2, g (c * (s - 1)) := lintegral_congr fun s => hstep s
    _ ≤ ∫⁻ s, g (c * (s - 1)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s, g (c * s) := lintegral_sub_right_eq_self (fun s => g (c * s)) 1
    _ = ∫⁻ t, g t ∂(Measure.map (c * ·) volume) :=
        (lintegral_map hg (measurable_const_mul c)).symm
    _ = ENNReal.ofReal |c⁻¹| * ∫⁻ t, g t := by
        rw [Real.map_volume_mul_left hV, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
        rw [← freqLines_frame hω hA, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hV)]

/-! ### Brackets -/

/-- `⟨x⟩^{-6} = (1 + |x|²)^{-3}`. -/
private theorem freqLines_bracket_rpow_six (x : Vel) :
    bracket x ^ (-6 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
  unfold bracket
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * -6 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]

/-- `⟨x⟩^{-6} ≤ 1`. -/
theorem freqLines_bracket_rpow_le_one (x : Vel) : bracket x ^ (-6 : ℝ) ≤ 1 := by
  rw [freqLines_bracket_rpow_six]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖]))

/-- The constant in the plane integral of `⟨·⟩^{-6}`. -/
def freqLinesPlaneConst : ℝ≥0∞ := 8 * ∫⁻ x : Vel, ENNReal.ofReal (bracket x ^ (-6 : ℝ))

/-- The plane constant is finite. -/
theorem freqLinesPlaneConst_ne_top : freqLinesPlaneConst ≠ ⊤ := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Vel) (μ := volume) (r := 6)
    (by simp [Vel]; norm_num)
  have heq : (fun x : Vel => bracket x ^ (-6 : ℝ)) = fun x => (1 + ‖x‖ ^ 2) ^ (-6 / 2 : ℝ) := by
    funext x; unfold bracket; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  unfold freqLinesPlaneConst
  have h2 : ∫⁻ x : Vel, ENNReal.ofReal (bracket x ^ (-6 : ℝ)) =
      ∫⁻ x : Vel, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-6 / 2 : ℝ)) :=
    lintegral_congr fun x => by rw [congrFun heq x]
  rw [h2]
  exact ENNReal.mul_ne_top (by norm_num) hi.lintegral_lt_top.ne

/-- The plane integral of `⟨·⟩^{-6}` is bounded uniformly in the plane. -/
theorem freqLines_plane_bracket {ω : Vel} (hω : ‖ω‖ = 1) (x0 : Vel) :
    ∫⁻ p : (Submodule.span ℝ {ω})ᗮ, ENNReal.ofReal (bracket ((p : Vel) + x0) ^ (-6 : ℝ)) ≤
      freqLinesPlaneConst := by
  set W := (Submodule.span ℝ {ω})ᗮ
  have hq : x0 - ⟪x0, ω⟫ • ω ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hω, real_inner_comm]
    ring
  let q : W := ⟨x0 - ⟪x0, ω⟫ • ω, hq⟩
  have h1 : ∀ p : W, bracket ((p : Vel) + x0) ^ (-6 : ℝ) ≤
      bracket ((p : Vel) + (q : Vel)) ^ (-6 : ℝ) := by
    intro p
    rw [freqLines_bracket_rpow_six, freqLines_bracket_rpow_six]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 3)
    have hpq : ⟪(p : Vel) + (q : Vel), ω⟫ = 0 := by
      rw [inner_add_left, freqLines_inner_orth p, freqLines_inner_orth q, add_zero]
    have hsplit : (p : Vel) + x0 = ((p : Vel) + (q : Vel)) + ⟪x0, ω⟫ • ω := by
      simp only [q]; abel
    have hn : ‖(p : Vel) + x0‖ ^ 2 = ‖(p : Vel) + (q : Vel)‖ ^ 2 + ⟪x0, ω⟫ ^ 2 := by
      rw [hsplit, norm_add_sq_real ((p : Vel) + (q : Vel)) (⟪x0, ω⟫ • ω),
        real_inner_smul_right, hpq, norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [hn]
    nlinarith [sq_nonneg ⟪x0, ω⟫]
  have h2 : ∀ p : W, ENNReal.ofReal (bracket (p : Vel) ^ (-6 : ℝ)) ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, 8 * ENNReal.ofReal (bracket (t • ω + (p : Vel)) ^ (-6 : ℝ)) := by
    intro p
    have hvol : (volume (Ioo (0 : ℝ) 1)) = 1 := by simp [Real.volume_Ioo]
    calc ENNReal.ofReal (bracket (p : Vel) ^ (-6 : ℝ))
        = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (bracket (p : Vel) ^ (-6 : ℝ)) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [freqLines_bracket_rpow_six, freqLines_bracket_rpow_six]
          have hn : ‖t • ω + (p : Vel)‖ ^ 2 = t ^ 2 + ‖(p : Vel)‖ ^ 2 := by
            rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm, freqLines_inner_orth p,
              norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs]
            ring
          rw [hn]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have hp := sq_nonneg ‖(p : Vel)‖
          have hA : 0 < (1 + ‖(p : Vel)‖ ^ 2) ^ 3 := by positivity
          have hB : 0 < (1 + (t ^ 2 + ‖(p : Vel)‖ ^ 2)) ^ 3 := by positivity
          rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hA hB, one_mul]
          calc (1 + (t ^ 2 + ‖(p : Vel)‖ ^ 2)) ^ 3 ≤ (2 * (1 + ‖(p : Vel)‖ ^ 2)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 3
            _ = 8 * (1 + ‖(p : Vel)‖ ^ 2) ^ 3 := by ring
  have hm : Measurable fun x : Vel => ENNReal.ofReal (bracket x ^ (-6 : ℝ)) := by
    unfold bracket; fun_prop
  calc ∫⁻ p : W, ENNReal.ofReal (bracket ((p : Vel) + x0) ^ (-6 : ℝ))
      ≤ ∫⁻ p : W, ENNReal.ofReal (bracket ((p : Vel) + (q : Vel)) ^ (-6 : ℝ)) :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (h1 p)
    _ = ∫⁻ p : W, ENNReal.ofReal (bracket (p : Vel) ^ (-6 : ℝ)) :=
        freqLines_plane_translate (f := fun x => ENNReal.ofReal (bracket x ^ (-6 : ℝ))) q
    _ ≤ ∫⁻ p : W, ∫⁻ t in Ioo (0 : ℝ) 1,
          8 * ENNReal.ofReal (bracket (t • ω + (p : Vel)) ^ (-6 : ℝ)) := lintegral_mono h2
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ p : W,
          8 * ENNReal.ofReal (bracket (t • ω + (p : Vel)) ^ (-6 : ℝ)) := by
        refine lintegral_lintegral_swap ?_
        exact ((hm.comp (by fun_prop : Measurable fun z : W × ℝ => z.2 • ω + (z.1 : Vel))).const_mul
          8).aemeasurable
    _ ≤ ∫⁻ t, ∫⁻ p : W, 8 * ENNReal.ofReal (bracket (t • ω + (p : Vel)) ^ (-6 : ℝ)) :=
        setLIntegral_le_lintegral _ _
    _ = freqLinesPlaneConst := by
        unfold freqLinesPlaneConst
        rw [freqLines_frame hω hm, ← lintegral_const_mul _ ?_]
        · congr 1; funext t
          exact lintegral_const_mul 8
            (hm.comp (by fun_prop : Measurable fun p : W => t • ω + (p : Vel)))
        · exact (hm.comp (by fun_prop : Measurable fun z : ℝ × W => z.1 • ω + (z.2 : Vel))
            ).lintegral_prod_right'

/-! ### One-dimensional integrals -/

/-- Negative powers reverse the order. -/
theorem freqLines_rpow_anti {x y : ℝ≥0∞} {z : ℝ} (hz : 0 ≤ z) (h : x ≤ y) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h hz)

/-- `∫₀¹ t^{-α} dt = 1/(1-α)`. -/
private theorem freqLines_unit_rpow {α : ℝ} (_h0 : 0 ≤ α) (h1 : α < 1) :
    ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal t) ^ (-α) = ENNReal.ofReal (1 / (1 - α)) := by
  have hcongr : ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal t) ^ (-α) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-α)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht => ENNReal.ofReal_rpow_of_pos ht.1
  have hint : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioo 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -α)
      (by linarith)).1
    exact this.mono_set Ioo_subset_Ioc_self
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht =>
      Real.rpow_nonneg ht.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith))]
  congr 1
  rw [Real.one_rpow, Real.zero_rpow (by linarith)]
  ring_nf

/-- The reflection `t ↦ 1 - t` preserves integrals over `(0, 1)`. -/
private theorem freqLines_reflect_unit (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (0 : ℝ) 1, h (1 - t) = ∫⁻ t in Ioo (0 : ℝ) 1, h t := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have : ∀ t : ℝ, (Ioo (0 : ℝ) 1).indicator (fun t => h (1 - t)) t =
      (Ioo (0 : ℝ) 1).indicator h (1 - t) := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [indicator_of_mem ht, indicator_of_mem ht']
    · have ht' : 1 - t ∉ Ioo (0 : ℝ) 1 := fun h' => ht ⟨by linarith [h'.2], by linarith [h'.1]⟩
      rw [indicator_of_notMem ht, indicator_of_notMem ht']
  simp_rw [this]
  exact lintegral_sub_left_eq_self ((Ioo (0 : ℝ) 1).indicator h) 1

/-- An integral over `(-1, 1)` is bounded by its two halves. -/
private theorem freqLines_symm_split (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, h t ≤
      (∫⁻ t in Ioo (0 : ℝ) 1, h t) + ∫⁻ t in Ioo (0 : ℝ) 1, h (-t) := by
  have hsub : Ioo (-1 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 ∪ Ioc (-1) 0 := by
    intro t ht
    by_cases h0 : 0 < t
    · exact Or.inl ⟨h0, ht.2⟩
    · exact Or.inr ⟨ht.1, not_lt.mp h0⟩
  have hneg : ∫⁻ t in Ioc (-1 : ℝ) 0, h t = ∫⁻ t in Ioo (0 : ℝ) 1, h (-t) := by
    rw [← setLIntegral_congr (Ioo_ae_eq_Ico (μ := volume) (a := (0 : ℝ)) (b := 1)).symm]
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ico]
    have : ∀ t : ℝ, (Ico (0 : ℝ) 1).indicator (fun t => h (-t)) t =
        (Ioc (-1 : ℝ) 0).indicator h (0 - t) := by
      intro t
      by_cases ht : t ∈ Ico (0 : ℝ) 1
      · have ht' : 0 - t ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [indicator_of_mem ht, indicator_of_mem ht', zero_sub]
      · have ht' : 0 - t ∉ Ioc (-1 : ℝ) 0 := fun h' =>
          ht ⟨by linarith [h'.2], by linarith [h'.1]⟩
        rw [indicator_of_notMem ht, indicator_of_notMem ht']
    simp_rw [this]
    exact (lintegral_sub_left_eq_self ((Ioc (-1 : ℝ) 0).indicator h) 0).symm
  calc ∫⁻ t in Ioo (-1 : ℝ) 1, h t ≤ ∫⁻ t in Ioo (0 : ℝ) 1 ∪ Ioc (-1) 0, h t :=
        lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ = _ := by rw [hneg]

/-- `∫_{-1}^1 |t|^{-α} dt ≤ 2/(1-α)`. -/
private theorem freqLines_abs_rpow {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-α) ≤ 2 * ENNReal.ofReal (1 / (1 - α)) := by
  refine (freqLines_symm_split _).trans (le_of_eq ?_)
  have e1 : ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-α) =
      ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal t) ^ (-α) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [abs_of_pos ht.1]
  have e2 : ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal |-t|) ^ (-α) =
      ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal t) ^ (-α) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [abs_neg, abs_of_pos ht.1]
  rw [e1, e2, freqLines_unit_rpow h0 h1, two_mul]

/-- Angular integral of `|e·ω|^{-α}` for `α < 1`. -/
theorem freqLines_angular_inner {e : Vel} (he : ‖e‖ = 1) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∫⁻ ω, (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-α) ∂scattering ≤ ENNReal.ofReal (1 / (1 - α)) := by
  rw [lintegral_scattering_inner he (F := fun t => (ENNReal.ofReal |t|) ^ (-α)) (by fun_prop)]
  calc ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo (-1 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-α)
      ≤ ENNReal.ofReal (1 / 2) * (2 * ENNReal.ofReal (1 / (1 - α))) :=
        mul_le_mul' le_rfl (freqLines_abs_rpow h0 h1)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- Norm of the component of `e` orthogonal to `ω`. -/
private theorem freqLines_norm_perp {e ω : Vel} (he : ‖e‖ = 1) (hω : ‖ω‖ = 1) :
    ‖e - ⟪e, ω⟫ • ω‖ = Real.sqrt (1 - ⟪e, ω⟫ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, real_inner_smul_right, norm_smul, hω,
    he, Real.norm_eq_abs, mul_one, sq_abs]
  ring_nf

/-- Angular integral of `|Π_ω e|^{-3/2}`. -/
theorem freqLines_angular_perp {e : Vel} (he : ‖e‖ = 1) :
    ∫⁻ ω, (ENNReal.ofReal ‖e - ⟪e, ω.val⟫ • ω.val‖) ^ (-(3 / 2 : ℝ)) ∂scattering ≤
      ENNReal.ofReal 4 := by
  have hω : ∀ ω : sphere (0 : Vel) 1, ‖ω.val‖ = 1 := fun ω => by
    simpa only [mem_sphere, dist_zero_right] using ω.property
  simp_rw [freqLines_norm_perp he (hω _)]
  rw [lintegral_scattering_inner he
    (F := fun t => (ENNReal.ofReal (Real.sqrt (1 - t ^ 2))) ^ (-(3 / 2 : ℝ))) (by fun_prop)]
  set F := fun t : ℝ => (ENNReal.ofReal (Real.sqrt (1 - t ^ 2))) ^ (-(3 / 2 : ℝ))
  have hF : ∀ t ∈ Ioo (0 : ℝ) 1, F t ≤ (ENNReal.ofReal (1 - t)) ^ (-(3 / 4 : ℝ)) := by
    intro t ht
    have h1 : (ENNReal.ofReal (1 - t)) ^ (-(3 / 4 : ℝ)) =
        (ENNReal.ofReal (Real.sqrt (1 - t))) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by linarith [ht.2]) (by norm_num),
        ← ENNReal.rpow_mul]
      norm_num
    rw [h1]
    refine freqLines_rpow_anti (by norm_num) (ENNReal.ofReal_le_ofReal ?_)
    exact Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
  have hF' : ∀ t ∈ Ioo (0 : ℝ) 1, F (-t) ≤ (ENNReal.ofReal (1 - t)) ^ (-(3 / 4 : ℝ)) := by
    intro t ht
    have : F (-t) = F t := by simp only [F, neg_sq]
    rw [this]; exact hF t ht
  have hI : ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal (1 - t)) ^ (-(3 / 4 : ℝ)) = ENNReal.ofReal 4 := by
    rw [freqLines_reflect_unit (fun t => (ENNReal.ofReal t) ^ (-(3 / 4 : ℝ))),
      freqLines_unit_rpow (by norm_num) (by norm_num)]
    norm_num
  calc ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo (-1 : ℝ) 1, F t
      ≤ ENNReal.ofReal (1 / 2) * ((∫⁻ t in Ioo (0 : ℝ) 1, F t) + ∫⁻ t in Ioo (0 : ℝ) 1, F (-t)) :=
        mul_le_mul' le_rfl (freqLines_symm_split F)
    _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal 4 + ENNReal.ofReal 4) := by
        rw [← hI]
        exact mul_le_mul' le_rfl (add_le_add (setLIntegral_mono' measurableSet_Ioo hF)
          (setLIntegral_mono' measurableSet_Ioo hF'))
    _ = ENNReal.ofReal 4 := by
        rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- The time integral of `|τ|^{-1/2}` over `[0,2]`. -/
theorem freqLines_time_rpow :
    ∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal |τ s|) ^ (-(1 / 2 : ℝ)) ≤ ENNReal.ofReal 4 := by
  have h1 : ∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal |τ s|) ^ (-(1 / 2 : ℝ)) =
      ∫⁻ t in Icc (-1 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    have : ∀ s : ℝ, (Icc (0 : ℝ) 2).indicator
        (fun s => (ENNReal.ofReal |τ s|) ^ (-(1 / 2 : ℝ))) s =
        (Icc (-1 : ℝ) 1).indicator (fun t => (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ))) (1 - s) := by
      intro s
      by_cases hs : s ∈ Icc (0 : ℝ) 2
      · have hs' : 1 - s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [indicator_of_mem hs, indicator_of_mem hs']
        rfl
      · have hs' : 1 - s ∉ Icc (-1 : ℝ) 1 := fun h' =>
          hs ⟨by linarith [h'.2], by linarith [h'.1]⟩
        rw [indicator_of_notMem hs, indicator_of_notMem hs']
    simp_rw [this]
    exact lintegral_sub_left_eq_self _ 1
  rw [h1, ← setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1))]
  refine (freqLines_abs_rpow (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Rescaling of line integrals. -/
theorem freqLines_line_scale {A : Vel → ℝ≥0∞} (hA : Measurable A) {L : ℝ≥0∞} (hL : L ≠ 0)
    (hline : ∀ a u : Vel, ‖u‖ = 1 → ∫⁻ r : ℝ, A (a + r • u) ≤ L) (x v : Vel) :
    ∫⁻ r : ℝ, A (x + r • v) ≤ (ENNReal.ofReal ‖v‖)⁻¹ * L := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_mul hL]
    exact le_top
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  let g : ℝ → ℝ≥0∞ := fun r => A (x + r • u)
  have hg : Measurable g := hA.comp (by fun_prop)
  have he : ∀ r : ℝ, x + r • v = x + (‖v‖ * r) • u := by
    intro r
    simp only [u, smul_smul]
    congr 2
    field_simp
  calc ∫⁻ r : ℝ, A (x + r • v) = ∫⁻ r : ℝ, g (‖v‖ * r) := lintegral_congr fun r => by rw [he]
    _ = ∫⁻ t, g t ∂(Measure.map (‖v‖ * ·) volume) :=
        (lintegral_map hg (measurable_const_mul _)).symm
    _ = ENNReal.ofReal |‖v‖⁻¹| * ∫⁻ t, g t := by
        rw [Real.map_volume_mul_left hn.ne', lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal |‖v‖⁻¹| * L := mul_le_mul' le_rfl (hline x u hu)
    _ = _ := by rw [abs_of_pos (inv_pos.mpr hn), ENNReal.ofReal_inv_of_pos hn]

/-! ### Elementary inequalities -/

/-- Young's inequality `x^{-1} y^{-1/2} ≤ x^{-3/2} + y^{-3/2}`. -/
theorem freqLines_young (x y : ℝ≥0∞) :
    x ^ (-(1 : ℝ)) * y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) + y ^ (-(3 / 2 : ℝ)) := by
  set X := x ^ (-(1 / 2 : ℝ))
  set Y := y ^ (-(1 / 2 : ℝ))
  have e1 : x ^ (-(1 : ℝ)) = X ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have e2 : x ^ (-(3 / 2 : ℝ)) = X ^ 3 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have e3 : y ^ (-(3 / 2 : ℝ)) = Y ^ 3 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [e1, e2, e3]
  rcases le_total X Y with h | h
  · calc X ^ 2 * Y ≤ Y ^ 2 * Y := mul_le_mul' (pow_le_pow_left₀ bot_le h 2) le_rfl
      _ = Y ^ 3 := by ring
      _ ≤ _ := le_add_self
  · calc X ^ 2 * Y ≤ X ^ 2 * X := mul_le_mul' le_rfl h
      _ = X ^ 3 := by ring
      _ ≤ _ := le_self_add

/-- The interpolation `min(D K³, D/(K t)) ≤ D t^{-3/4}`. -/
theorem freqLines_interp {f : ℝ≥0∞} {D K t : ℝ} (hD : 0 < D) (hK : 0 < K) (ht : 0 < t)
    (h1 : f ≤ ENNReal.ofReal (D * K ^ 3)) (h2 : f ≤ ENNReal.ofReal (D / (K * t))) :
    f ≤ ENNReal.ofReal D * (ENNReal.ofReal t) ^ (-(3 / 4 : ℝ)) := by
  have hmin : f ≤ ENNReal.ofReal (min (D * K ^ 3) (D / (K * t))) := by
    rw [ENNReal.ofReal_min]; exact le_min h1 h2
  refine hmin.trans ?_
  rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul hD.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := D * K ^ 3
  set y := D / (K * t)
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hgm : min x y ≤ x ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      calc x = x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hx]; norm_num
        _ ≤ _ := by gcongr
    · rw [min_eq_right h]
      calc y = y ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hy]; norm_num
        _ ≤ _ := by gcongr
  refine hgm.trans (le_of_eq ?_)
  have hK3 : (K ^ 3) ^ (1 / 4 : ℝ) = K ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
  simp only [x, y]
  rw [Real.mul_rpow hD.le (by positivity), hK3, Real.div_rpow hD.le (by positivity),
    Real.mul_rpow hK.le ht.le, Real.rpow_neg ht.le]
  have hKp : 0 < K ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hK _
  have htp : 0 < t ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
  have hD1 : D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ) = D := by
    rw [← Real.rpow_add hD]; norm_num
  rw [div_eq_mul_inv (D ^ (3 / 4 : ℝ)), mul_inv]
  calc D ^ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * (D ^ (3 / 4 : ℝ) * ((K ^ (3 / 4 : ℝ))⁻¹ *
        (t ^ (3 / 4 : ℝ))⁻¹))
      = (D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ)) * (K ^ (3 / 4 : ℝ) * (K ^ (3 / 4 : ℝ))⁻¹) *
          (t ^ (3 / 4 : ℝ))⁻¹ := by ring
    _ = _ := by rw [hD1, mul_inv_cancel₀ hKp.ne', mul_one]

/-! ### The representation by projections -/

/-- The angular average of Bobylev's gain is equivalently obtained with
`η⁺ = Π_ω η = η - (η·ω)ω`, `η⁻ = P_ω η = (η·ω)ω` and the measure
`2|η̂·ω| dω̄` (§4.3: the reflection `ω ↦ σ = η̂ - 2(η̂·ω)ω` pushes
`2|η̂·ω| dω̄` forward to `dσ̄`, since the cosine `1 - 2(η̂·ω)²` of the
scattering angle is uniform on `[-1,1]` under it and the azimuth is
preserved). We use the bound of the density by `2`. At `η = 0` both sides
reduce to `F(0,0)` and `2F(0,0)`. -/
theorem freqLines_reflection_le (η : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ σ, F (postV η 0 σ.val) (postW η 0 σ.val) ∂scattering ≤
      2 * ∫⁻ ω, F (η - ⟪η, ω.val⟫ • ω.val) (⟪η, ω.val⟫ • ω.val) ∂scattering :=
  reflection_freqLines η hF

end BoltzmannBlowup.Torus
