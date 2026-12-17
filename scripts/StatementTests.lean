module

public import Challenge

/-!
# Independent checks of the kinetic focusing statement

These examples use only the standalone definitions and Mathlib. They
check that the limiting filters and quantifier ranges are nonempty,
that the integral formulas are meaningful under the stated hypotheses,
and that the conclusions give small data and an admissible competitor.
They also test the decay and asymptotic statements in physical coordinates.
-/

open LandauChallenge MeasureTheory Set Filter Topology
open scoped SchwartzMap

example : (volume : Measure X) = (volume : Measure V).prod (volume : Measure V) := rfl
example : NeBot (𝓝[<] (1 : ℝ)) := inferInstance
example : NeBot (𝓝[>] (0 : ℝ)) := inferInstance
example (ε₀ : ℝ) (hp : 0 < ε₀) : (Ioc 0 ε₀).Nonempty := ⟨ε₀, hp, le_rfl⟩

-- The Schwartz test identities determine a unique Sobolev element.
example (F : X → ℝ) (u v : H2) (hu : Represents F u) (hv : Represents F v) :
    u = v := by
  apply BesselPotentialSpace.ext
  ext φ : 1
  exact (hu φ).trans (hv φ).symm

-- Cᵦ² makes every such Schwartz pairing absolutely integrable.
example (F : X → ℝ) (A : ℝ) (hF : CbTwo F A) (φ : 𝓢(WithLp 2 X, ℂ)) :
    Integrable (fun z : WithLp 2 X => φ z * (F z.ofLp : ℂ)) := by
  have hc := hF.1.continuous
  refine φ.integrable.mul_bdd (c := A) (g := fun z : WithLp 2 X => (F z.ofLp : ℂ))
    (by fun_prop) (.of_forall fun z => ?_)
  simpa only [Complex.norm_real, norm_iteratedFDeriv_zero] using hF.2 0 (Nat.zero_le 2) z.ofLp

-- The weighted L¹ norm in the limit is a genuine integral at every time.
example (M : ℝ → ℝ) (ε C A : ℝ) (f : Gas) (F : X → ℝ) (c : ℝ)
    (hf : Solution M ε C A f F c) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Integrable (fun z : X => (1 + ‖z.2‖ ^ 2) * |f t z.1 z.2 - F z|) (volume.prod volume) := by
  obtain ⟨h₀, _, h₂⟩ := hf.conserved t ht
  have hi := ((h₀.1.add h₂.1).sub hf.trace.2.2.1).abs
  refine hi.congr (.of_forall (fun z => ?_))
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [← add_mul, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z.2‖ ^ 2)]

-- Any witnesses of the theorem give arbitrarily small initial norms.
example (h : KineticFocusing) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ C * ε < δ ∧ InitialBounds ε C ∧
     ∃ M A f F c, Solution M ε C A f F c := by
  obtain ⟨M, _, ε₀, C, A, hε₀, hC, _, hε⟩ := h
  obtain ⟨ε, hp, hb⟩ := exists_between (lt_min hε₀ (show 0 < δ / C by positivity))
  obtain ⟨he, he'⟩ := lt_min_iff.mp hb
  obtain ⟨i, f, F, c, sol⟩ := hε ε ⟨hp, he.le⟩
  exact ⟨ε, C, hp, (lt_div_iff₀' hC).mp he', i, M, A, f, F, c, sol⟩

-- The Fourier transform in Remark 2 has L¹ input at almost every velocity.
example (F : X → ℝ) (he : Integrable (fun z : X => ‖z.2‖ ^ 2 * F z)) :
    ∀ᵐ v : V, Integrable (fun x : V => (F (x, v) : ℂ)) := by
  have hv : ∀ᵐ v : V, v ≠ 0 := by simp [ae_iff]
  filter_upwards [hv, he.prod_left_ae] with v hv hi
  have hc : Integrable (fun x : V => F (x, v)) := by
    refine (hi.div_const (‖v‖ ^ 2)).congr (.of_forall fun x => ?_)
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  exact hc.ofReal

-- The comparison class is inhabited by the solution itself. The same
-- envelope constant even works for every slab.
example (M : ℝ → ℝ) (ε C A : ℝ) (f : Gas) (F : X → ℝ) (c : ℝ)
    (he : 0 < ε) (hc : 0 < C) (hi : InitialBounds ε C) (hf : Solution M ε C A f F c) :
    ∃ g : Gas, (∀ x v, g 0 x v = initial ε (x, v)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ g t x v) ∧
      DifferentiableOn ℝ (fun p : ℝ × X => g p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, ContDiff ℝ 2 (g t x)) ∧ Equation g ∧
      (∃ B₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
        g t x v ≤ B₀ * P (x + (1 - t) • v) v) := by
  refine ⟨f, hf.data, fun t ht x v => (hf.positive t ht x v).le,
    hf.smooth.differentiableOn (by simp), ?_, hf.equation, (C * ε + 1) * ε, ?_⟩
  · intro t ht x
    obtain ⟨_, h, _⟩ := hf.regular t ht
    exact h.comp (contDiff_const.prodMk contDiff_id)
  · intro t ht x v
    have hp : 0 < ε * P (x + (1 - t) • v) v := by
      simpa only [initial, sub_add_cancel] using hi.1 (x + (1 - t) • v - v, v)
    have hv : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hl := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hh := (le_abs_self _).trans ((hf.profile t ht x v).trans
      (mul_le_of_le_one_right (mul_pos hc he).le hl))
    rw [mul_assoc]
    exact (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp hh)

-- The relative profile bound gives the rapid velocity decay used in §4.1.
-- This estimate works uniformly on each compact set in space and time.
example (M : ℝ → ℝ) (ε C A : ℝ) (f : Gas) (F : X → ℝ) (c : ℝ)
    (he : 0 < ε) (hc : 0 < C) (hi : InitialBounds ε C) (hf : Solution M ε C A f F c)
    (T : ℝ) (hT : T < 1) (R : ℝ) (k : ℕ) :
    ∃ B₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, ‖x‖ ≤ R → ∀ v : V,
      ‖v‖ ^ k * |f t x v| ≤ B₀ := by
  let δ := 1 - T
  have hδ : 0 < δ := sub_pos.mpr hT
  refine ⟨(C * ε + 1) * ε * (k.factorial / δ ^ k) * Real.exp (1 + R),
    fun t ht x hx v => ?_⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT⟩
  let y := x + (1 - t) • v
  have hp : 0 < ε * P y v := by
    simpa only [initial, sub_add_cancel] using hi.1 (y - v, v)
  have hv : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hl : 1 ≤ L (bracket v) := by
    simpa only [Real.log_exp, L] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (zero_le_one.trans hv))
  have hb : B (bracket v) ≤ 1 := div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hv) (Real.one_le_rpow hl (by norm_num)))
  have hφ : 0 ≤ Phi (D (bracket v) • y) := by unfold Phi; positivity
  have hu : P y v ≤ Real.exp (1 - bracket y) := by
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_of_le_one_left hφ hb).trans (div_le_self zero_le_one
        (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))))
  have hr := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h := (le_abs_self _).trans ((hf.profile t ht' x v).trans
    (mul_le_of_le_one_right (mul_pos hc he).le hr))
  have hf' : |f t x v| ≤ (C * ε + 1) * ε * Real.exp (1 - bracket y) := by
    rw [abs_of_pos (hf.positive t ht' x v), mul_assoc]
    exact ((div_le_iff₀ hp).mp (sub_le_iff_le_add.mp h)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu he.le) (by positivity))
  have hs : δ * ‖v‖ ≤ bracket y + R := by
    have hn : (1 - t) * ‖v‖ ≤ ‖y‖ + ‖x‖ := by
      simpa only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht'.2)] using norm_sub_le y x
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 1) (norm_nonneg v)).trans
      (hn.trans (add_le_add ?_ hx))
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hpow : ‖v‖ ^ k ≤ k.factorial / δ ^ k * Real.exp (δ * ‖v‖) := by
    have ha := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp (δ * ‖v‖) (by positivity) k)
    rwa [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow,
      mul_comm (k.factorial : ℝ)]
  refine (mul_le_mul hpow hf' (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, mul_comm _ ((C * ε + 1) * ε), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs])) (by positivity)

open scoped Real RealInnerProductSpace

-- The directional limit in (1.5) gives the full matrix limit in the
-- standard coordinates of Euclidean three-space.
example (M : ℝ → ℝ) (ε c : ℝ) (f : Gas) (F : X → ℝ)
    (h : Singularities M ε c f F) :
    let k₀ := 105 * π ^ 2 / 32
    Tendsto (fun t : ℝ => Matrix.of fun i j : Fin 3 =>
      fderiv ℝ (fderiv ℝ (fun x => f t x 0)) 0 (e i) (e j) / √(Real.log (M (1 - t))))
      (𝓝[<] 1) (𝓝 ((4 * k₀ * c * ε ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  intro k₀
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [k₀, Matrix.smul_apply, Matrix.one_apply, e, EuclideanSpace.inner_single_left,
    PiLp.single_apply, eq_comm] using h.2.1 (e i) (e j)

-- The same limit holds in the operator norm on continuous bilinear
-- forms. Evaluation into the space of all functions is an embedding
-- since the domain of this linear map is finite-dimensional.
example (M : ℝ → ℝ) (ε c : ℝ) (f : Gas) (F : X → ℝ)
    (h : Singularities M ε c f F) :
    let k₀ := 105 * π ^ 2 / 32
    Tendsto (fun t : ℝ => (√(Real.log (M (1 - t))))⁻¹ •
      fderiv ℝ (fderiv ℝ (fun x => f t x 0)) 0)
      (𝓝[<] 1) (𝓝 ((4 * k₀ * c * ε ^ 2) • (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ))) := by
  intro k₀
  let eval : (V →L[ℝ] V →L[ℝ] ℝ) →ₗ[ℝ] (V → V → ℝ) :=
    { toFun := fun B x y => B x y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Injective eval := by
    intro B C hBC
    exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y =>
      congrFun (congrFun hBC x) y
  have hk : LinearMap.ker eval = ⊥ := by
    exact (LinearMap.ker_eq_bot (R := ℝ) (R₂ := ℝ)
      (M := V →L[ℝ] V →L[ℝ] ℝ) (M₂ := V → V → ℝ) (f := eval)).mpr he
  have he' : IsClosedEmbedding eval := LinearMap.isClosedEmbedding_of_injective
    (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] ℝ) (F := V → V → ℝ) (f := eval) hk
  rw [he'.isEmbedding.tendsto_nhds_iff]
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro y
  change Tendsto (fun t : ℝ => (√(Real.log (M (1 - t))))⁻¹ *
      fderiv ℝ (fderiv ℝ (fun x => f t x 0)) 0 x y)
      (𝓝[<] 1) (𝓝 (4 * k₀ * c * ε ^ 2 * ⟪x, y⟫))
  simpa only [k₀, div_eq_inv_mul] using h.2.1 x y
