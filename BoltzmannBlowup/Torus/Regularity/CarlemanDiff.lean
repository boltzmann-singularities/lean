module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Differentiating under the integral sign on an open set (§3.2, `eq:dergain`)

Analytic infrastructure for the core estimate `gainReg_core_cauchy`.

* `carleman_sm_fderiv`, `carleman_sm_iteratedFDeriv`: the phase derivatives of an
  integrand that is measurable in the integration variable are strongly
  measurable (difference quotients).
* `carleman_iteratedFDeriv_integral`: on an open set, the iterated derivatives of
  a parametric integral are the integrals of the iterated derivatives, under a
  uniform integrable bound.
* `carlemanJet`: pointwise jet bounds `‖D^i f‖ ≤ a κ^i`, `i ≤ 8`, with the product
  and composition rules.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

section Measurability

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]

/-- A continuous linear map on a finite-dimensional space is the sum of its
values on a basis tensored with the coordinate functionals. -/
private theorem carleman_clm_basis (L : E →L[ℝ] F) :
    L = ∑ i, ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)) (L (Module.finBasis ℝ E i)) := by
  ext e
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have h := (Module.finBasis ℝ E).sum_repr e
  conv_lhs => rw [← h]
  rw [map_sum]
  simp

/-- The derivative in the phase variable of an integrand that is strongly
measurable in the integration variable near the point is strongly measurable. -/
theorem carleman_sm_fderiv {h : Ω → E → F} {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (hd : ∀ ω, DifferentiableAt ℝ (h ω) z)
    (hm : ∀ z' ∈ U, StronglyMeasurable (fun ω => h ω z')) :
    StronglyMeasurable (fun ω => fderiv ℝ (h ω) z) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have happ : ∀ e : E, StronglyMeasurable (fun ω => fderiv ℝ (h ω) z e) := by
    intro e
    set a : ℕ → ℝ := fun n => δ / ((‖e‖ + 1) * ((n : ℝ) + 2)) with ha
    have ha0 : ∀ n, 0 < a n := fun n => by simp only [ha]; positivity
    have hmem : ∀ n, z + a n • e ∈ U := by
      intro n
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (ha0 n).le]
      simp only [ha]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : ‖e‖ < (‖e‖ + 1) * ((n : ℝ) + 2) := by nlinarith [norm_nonneg e]
      nlinarith
    have hlim : Tendsto a atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (ha0 n).ne'⟩
      have : Tendsto (fun n : ℕ => δ / (‖e‖ + 1) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (δ / (‖e‖ + 1) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      simp only [ha]; field_simp
    have hsm : ∀ n, StronglyMeasurable (fun ω => (a n)⁻¹ • (h ω (z + a n • e) - h ω z)) :=
      fun n => ((hm (z + a n • e) (hmem n)).sub (hm z hz)).const_smul ((a n)⁻¹)
    refine stronglyMeasurable_of_tendsto (f := fun n ω => (a n)⁻¹ • (h ω (z + a n • e) - h ω z))
      atTop hsm ?_
    rw [tendsto_pi_nhds]
    intro ω
    have hD : HasDerivAt (fun t : ℝ => h ω (z + t • e)) (fderiv ℝ (h ω) z e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
      have h2 : HasFDerivAt (h ω) (fderiv ℝ (h ω) z) (z + (0 : ℝ) • e) := by
        simpa using (hd ω).hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hD).comp hlim
    refine hs.congr fun n => ?_
    simp
  rw [funext fun ω => carleman_clm_basis (fderiv ℝ (h ω) z)]
  refine Finset.stronglyMeasurable_fun_sum (M := E →L[ℝ] F) _ fun i _ => ?_
  exact (ContinuousLinearMap.continuous _).comp_stronglyMeasurable (happ _)

/-- Phase derivatives of order `≤ N` of an integrand `C^N` on an open set and
measurable in the integration variable are strongly measurable. -/
theorem carleman_sm_iteratedFDeriv {N : ℕ} {Φ : E → Ω → F} {U : Set E} (hU : IsOpen U)
    (hs : ∀ ω, ContDiffOn ℝ N (fun z => Φ z ω) U)
    (hm : ∀ z ∈ U, StronglyMeasurable (fun ω => Φ z ω)) :
    ∀ j ≤ N, ∀ z ∈ U, StronglyMeasurable (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) := by
  intro j
  induction j with
  | zero =>
    intro _ z hz
    have : (fun ω => iteratedFDeriv ℝ 0 (fun z => Φ z ω) z) =
        fun ω => (continuousMultilinearCurryFin0 ℝ E F).symm (Φ z ω) := by
      funext ω; rw [iteratedFDeriv_zero_eq_comp]; rfl
    rw [this]
    exact (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable (hm z hz)
  | succ j ih =>
    intro hj z hz
    have hdiff : ∀ ω, ∀ z' ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun z => Φ z ω)) z' := by
      intro ω z' hz'
      have h1 := (hs ω).differentiableOn_iteratedFDerivWithin (m := j)
        (by exact_mod_cast Nat.lt_of_succ_le hj) hU.uniqueDiffOn
      have h2 : DifferentiableOn ℝ (iteratedFDeriv ℝ j (fun z => Φ z ω)) U :=
        h1.congr fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm
      exact h2.differentiableAt (hU.mem_nhds hz')
    have hf := carleman_sm_fderiv (h := fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω)) hU hz
      (fun ω => hdiff ω z hz) (fun z' hz' => ih (Nat.le_of_succ_le hj) z' hz')
    have : (fun ω => iteratedFDeriv ℝ (j + 1) (fun z => Φ z ω) z) =
        fun ω => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
          (fderiv ℝ (iteratedFDeriv ℝ j (fun z => Φ z ω)) z) := by
      funext ω
      rw [fderiv_iteratedFDeriv]
      simp
    rw [this]
    exact (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable hf

end Measurability

section Integral

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Differentiation under the integral sign, to order `N`, on an open set:
if the integrand is `C^N` on `U` for every value of the integration variable,
its phase derivatives are a.e. strongly measurable, and they are bounded on `U`
by one integrable function, then the derivatives of the integral are the
integrals of the derivatives on `U`. -/
theorem carleman_iteratedFDeriv_integral {N : ℕ} {Φ : E → Ω → F} {U : Set E} (hU : IsOpen U)
    (hs : ∀ ω, ContDiffOn ℝ N (fun z => Φ z ω) U)
    (hm : ∀ j ≤ N, ∀ z ∈ U, AEStronglyMeasurable
      (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) μ)
    {b : Ω → ℝ} (hb : Integrable b μ)
    (hbd : ∀ j ≤ N, ∀ z ∈ U, ∀ ω, ‖iteratedFDeriv ℝ j (fun z => Φ z ω) z‖ ≤ b ω) :
    ∀ j ≤ N, ∀ z ∈ U, iteratedFDeriv ℝ j (fun z => ∫ ω, Φ z ω ∂μ) z =
      ∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) z ∂μ := by
  have hint : ∀ j ≤ N, ∀ z ∈ U, Integrable (fun ω => iteratedFDeriv ℝ j (fun z => Φ z ω) z) μ :=
    fun j hj z hz => hb.mono' (hm j hj z hz) (Eventually.of_forall fun ω => hbd j hj z hz ω)
  set L := fun j : ℕ => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
  have hdiff : ∀ j < N, ∀ ω, ∀ z ∈ U,
      HasFDerivAt (fun z => iteratedFDeriv ℝ j (fun z => Φ z ω) z)
        (L j (iteratedFDeriv ℝ (j + 1) (fun z => Φ z ω) z)) z := by
    intro j hj ω z hz
    have h1 := (hs ω).differentiableOn_iteratedFDerivWithin (m := j) (by exact_mod_cast hj)
      hU.uniqueDiffOn
    have h2 : DifferentiableOn ℝ (iteratedFDeriv ℝ j (fun z => Φ z ω)) U :=
      h1.congr fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm
    have h3 := (h2.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at h3
    exact h3
  have hG : ∀ j < N, ∀ z ∈ U, HasFDerivAt (fun z => ∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) z ∂μ)
      (∫ ω, L j (iteratedFDeriv ℝ (j + 1) (fun z => Φ z ω) z) ∂μ) z := by
    intro j hj z hz
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := b) (hU.mem_nhds hz)
      (eventually_of_mem (hU.mem_nhds hz) fun z' hz' => hm j hj.le z' hz') (hint j hj.le z hz) ?_
      (Eventually.of_forall fun ω z' hz' => ?_) hb (Eventually.of_forall fun ω z' hz' =>
        hdiff j hj ω z' hz')
    · exact (LinearIsometryEquiv.continuous (L j)).comp_aestronglyMeasurable (hm (j + 1) hj z hz)
    · rw [LinearIsometryEquiv.norm_map]
      exact hbd (j + 1) hj z' hz' ω
  intro j
  induction j with
  | zero =>
    intro _ z _
    rw [iteratedFDeriv_zero_eq_comp]
    have he : ∀ ω, iteratedFDeriv ℝ 0 (fun z => Φ z ω) z =
        (continuousMultilinearCurryFin0 ℝ E F).symm (Φ z ω) := by
      intro ω; rw [iteratedFDeriv_zero_eq_comp]; rfl
    simp_rw [he]
    have hc0 := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv (fun ω => Φ z ω)
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc0
    rw [hc0]
    rfl
  | succ j ih =>
    intro hj z hz
    have hev : iteratedFDeriv ℝ j (fun z => ∫ ω, Φ z ω ∂μ) =ᶠ[𝓝 z]
        fun z => ∫ ω, iteratedFDeriv ℝ j (fun z => Φ z ω) z ∂μ :=
      eventually_of_mem (hU.mem_nhds hz) fun z' hz' => ih (Nat.le_of_succ_le hj) z' hz'
    have h1 : iteratedFDeriv ℝ (j + 1) (fun z => ∫ ω, Φ z ω ∂μ) z =
        (L j).symm (fderiv ℝ (iteratedFDeriv ℝ j (fun z => ∫ ω, Φ z ω ∂μ)) z) := by
      rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [h1, hev.fderiv_eq, (hG j (Nat.lt_of_succ_le hj) z hz).fderiv]
    have := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F)
      (L j).toContinuousLinearEquiv (fun ω => iteratedFDeriv ℝ (j + 1) (fun z => Φ z ω) z)
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
    rw [this, LinearIsometryEquiv.symm_apply_apply]

end Integral


section Jets

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A jet bound at `z`: the derivatives of order `i ≤ 8` are at most `a κ^i`. -/
def carlemanJet (f : E → F) (z : E) (a κ : ℝ) : Prop :=
  ∀ i ≤ 8, ‖iteratedFDeriv ℝ i f z‖ ≤ a * κ ^ i

/-- Jet bounds can be weakened. -/
theorem carlemanJet.mono {f : E → F} {z : E} {a κ a' κ' : ℝ} (h : carlemanJet f z a κ) (hκ : 0 ≤ κ)
    (ha : a ≤ a') (hκ' : κ ≤ κ') (ha' : 0 ≤ a') : carlemanJet f z a' κ' := fun i hi =>
  (h i hi).trans (mul_le_mul ha (pow_le_pow_left₀ hκ hκ' i) (by positivity) ha')

/-- Leibniz rule for jet bounds. -/
theorem carlemanJet.mul {f g : E → ℝ} (hf : ContDiff ℝ 8 f) (hg : ContDiff ℝ 8 g) {z : E}
    {a b κ μ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (h1 : carlemanJet f z a κ)
    (h2 : carlemanJet g z b μ) : carlemanJet (fun y => f y * g y) z (a * b) (κ + μ) := by
  intro n hn
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast hn)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ *
        ‖iteratedFDeriv ℝ (n - i) g z‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (a * κ ^ i) * (b * μ ^ (n - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := Finset.mem_range.mp hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 i (by omega)) (by positivity))
          (h2 (n - i) (by omega)) (norm_nonneg _) (by positivity)
    _ = a * b * (κ + μ) ^ n := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Faà di Bruno for jet bounds. -/
theorem carlemanJet.comp {g : F → G} {f : E → F} (hg : ContDiff ℝ 8 g) (hf : ContDiff ℝ 8 f)
    {z : E} {a κ K : ℝ} (ha : 0 ≤ a) (hκ : 1 ≤ κ) (hK : 0 ≤ K) (h1 : carlemanJet g (f z) a κ)
    (h2 : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i f z‖ ≤ K ^ i) :
    carlemanJet (g ∘ f) z ((Nat.factorial 8 : ℝ) * a) (κ * K) := by
  intro n hn
  have h := norm_iteratedFDeriv_comp_le hg hf (by exact_mod_cast hn) z (C := a * κ ^ n)
    (fun i hi => (h1 i (hi.trans hn)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hκ hi) ha)) (fun i hi1 hi2 => h2 i hi1 (hi2.trans hn))
  refine h.trans ?_
  have hf8 : (n.factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_le hn
  rw [mul_pow]
  have : 0 ≤ a * κ ^ n * K ^ n := by positivity
  nlinarith

/-- The iterated derivatives of a continuous linear map vanish from order two on. -/
theorem carleman_iteratedFDeriv_clm (L : E →L[ℝ] F) (z : E) :
    ∀ i, 2 ≤ i → iteratedFDeriv ℝ i L z = 0 := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 + 1 := ⟨i - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right]
  have : fderiv ℝ (L : E → F) = fun _ => L := by funext y; exact L.fderiv
  rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  exact LinearIsometryEquiv.map_zero _

/-- The first derivative of a continuous linear map has the norm of the map. -/
theorem carleman_norm_iteratedFDeriv_one_clm (L : E →L[ℝ] F) (z : E) :
    ‖iteratedFDeriv ℝ 1 L z‖ = ‖L‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, L.fderiv]

/-- Composition with an affine map whose range lies in an open set where the
outer function is `C^8`. -/
theorem carleman_affine_comp {g : F → G} {O : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ 8 g O)
    (L : E →L[ℝ] F) (p₀ : F) (hmap : ∀ z, L z + p₀ ∈ O) :
    ContDiff ℝ 8 (fun z => g (L z + p₀)) ∧ ∀ i ≤ 8, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z => g (L z + p₀)) z‖ ≤
        ‖iteratedFDeriv ℝ i g (L z + p₀)‖ * ‖L‖ ^ i := by
  have hcd : ContDiff ℝ 8 (fun z => g (L z + p₀)) :=
    hg.comp_contDiff (L.contDiff.add contDiff_const) hmap
  refine ⟨hcd, fun i hi z => ?_⟩
  set O' := (fun y => y + p₀) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (continuous_id.add continuous_const)
  have hg' : ContDiffOn ℝ 8 (fun y => g (y + p₀)) O' :=
    hg.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => hy
  have hpre : (L : E → F) ⁻¹' O' = univ := eq_univ_of_forall fun z => hmap z
  have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right L hg' hO'.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) (x := z) (hmap z) (i := i) (by exact_mod_cast hi)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen i hO' (hmap z)] at h1
  have h2 : (fun y => g (y + p₀)) ∘ L = fun z => g (L z + p₀) := rfl
  rw [h2] at h1
  rw [h1, iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- Derivatives of a function `C^8` on an open set are bounded on a compact subset. -/
theorem carleman_bound_compact {g : F → G} {O K : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ 8 g O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 8, ∀ p ∈ K, ‖iteratedFDeriv ℝ i g p‖ ≤ C := by
  have hb : ∀ i : Fin 9, ∃ C : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ i g p‖ ≤ C := by
    intro i
    have hc : ContinuousOn (iteratedFDeriv ℝ i g) O :=
      (hg.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast (Nat.lt_succ_iff.mp i.2))
        hO.uniqueDiffOn).congr fun y hy => (iteratedFDerivWithin_of_isOpen i hO hy).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hKO)
  choose C hC using hb
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i hi p hp => ?_⟩
  have := hC ⟨i, by omega⟩ p hp
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ (⟨i, by omega⟩ : Fin 9))))

/-- The derivatives of the smooth transition are bounded. -/
theorem carleman_st_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ 8, ∀ x : ℝ,
    ‖iteratedFDeriv ℝ i Real.smoothTransition x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hC⟩ := carleman_bound_compact isOpen_univ
    (Real.smoothTransition.contDiff (n := 8)).contDiffOn (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (subset_univ _)
  refine ⟨max C₀ 1, le_max_right _ _, fun i hi x => ?_⟩
  rcases lt_or_ge x 0 with h0 | h0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      eventually_of_mem (isOpen_Iio.mem_nhds h0) fun y hy =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    simp
  rcases le_or_gt x 1 with h1 | h1
  · exact (hC i hi x ⟨h0, h1⟩).trans (le_max_left _ _)
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun y hy =>
        Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne hpos.ne']; simp

end Jets

end BoltzmannBlowup.Torus
