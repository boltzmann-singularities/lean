module

public import BoltzmannBlowup.Torus.Regularity.JetNorm
public import BoltzmannBlowup.Torus.Regularity.Symbol
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The free datum in the moving frame (§3.1)

In the moving frame the free part `signedSlabMap d 0` of the signed
iteration `eq:signed` (2.9) is the time-independent
lattice sum `d B(v) ∑ₖ exp(-A(v)|y-k|²)`. Its weighted jet (position
directions rescaled by `D(V)⁻¹`) through order eight is bounded by
`C d B(v) ∑ₖ exp(-D(v)²|y-k|²/4) = C d H ≤ C d W_*`, with `H` of `eq:weights` (2.2):

* `jetEst_iteratedFDeriv_tsum_local`: derivatives of a series may be taken
  termwise at a point if the derivatives of the terms have summable bounds
  on a neighbourhood (localisation by a bump function);
* `jetEst_term_deriv_le`: the derivatives of one rescaled Gaussian term, by
  Leibniz' rule and Faà di Bruno's bound, with the symbol bounds of
  `Torus/Regularity/Symbol.lean`;
* `jetEst_free_jet`: the bound for the weighted jet norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace ContDiff

namespace BoltzmannBlowup.Torus

/-! ### Termwise differentiation of series, locally -/

section Local

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Termwise iterated derivatives of a series at a point, from summable bounds
for the derivatives of the terms on a closed ball around the point. -/
theorem jetEst_iteratedFDeriv_tsum_local {f : ι → E → ℝ} {N : ℕ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {z₀ : E} {r : ℝ} (hr : 0 < r) {u : ℕ → ι → ℝ}
    (hu : ∀ k ≤ N, Summable (u k))
    (hb : ∀ k ≤ N, ∀ i, ∀ z ∈ Metric.closedBall z₀ r, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ u k i) :
    iteratedFDeriv ℝ N (fun z => ∑' i, f i z) z₀ = ∑' i, iteratedFDeriv ℝ N (f i) z₀ := by
  let χ : ContDiffBump z₀ := ⟨r / 2, r, by positivity, by linarith⟩
  have hχc : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  have hχb : ∀ a : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ a (χ : E → ℝ) z‖ ≤ C := fun a =>
    (hχc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv a)
  choose Cχ hCχ using hχb
  set g : ι → E → ℝ := fun i z => χ z * f i z with hg
  have hgc : ∀ i, ContDiff ℝ ∞ (g i) := fun i => hχc.mul (hf i)
  have hu0 : ∀ k ≤ N, ∀ i, 0 ≤ u k i := fun k hk i =>
    (norm_nonneg _).trans (hb k hk i z₀ (Metric.mem_closedBall_self hr.le))
  set v : ℕ → ι → ℝ := fun k i =>
    ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * |Cχ a| * u (k - a) i
  have hv : ∀ k ≤ N, Summable (v k) := fun k hk =>
    summable_sum fun a _ => (hu (k - a) (by omega)).mul_left _
  have hgb : ∀ k ≤ N, ∀ i z, ‖iteratedFDeriv ℝ k (g i) z‖ ≤ v k i := by
    intro k hk i z
    by_cases hz : z ∈ Metric.closedBall z₀ r
    · refine (norm_iteratedFDeriv_mul_le hχc (hf i) z (by exact_mod_cast le_top)).trans ?_
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      gcongr
      · exact (hCχ a z).trans (le_abs_self _)
      · exact hb (k - a) (by omega) i z hz
    · have hns : z ∉ tsupport (g i) := fun h => hz (by
        have := tsupport_mul_subset_left h
        rwa [χ.tsupport_eq] at this)
      have h0 : iteratedFDeriv ℝ k (g i) z = 0 :=
        Function.notMem_support.mp fun h => hns (support_iteratedFDeriv_subset k h)
      rw [h0, norm_zero]
      exact Finset.sum_nonneg fun a ha => by
        have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have := hu0 (k - a) (by omega) i
        positivity
  have hT := iteratedFDeriv_tsum (N := (N : ℕ∞)) (f := g) (v := v)
    (fun i => (hgc i).of_le (by exact_mod_cast le_top))
    (fun k hk => hv k (by exact_mod_cast hk)) (fun k i z hk => hgb k (by exact_mod_cast hk) i z)
    (k := N) le_rfl
  have hev : ∀ᶠ z in 𝓝 z₀, χ z = 1 := by
    filter_upwards [Metric.ball_mem_nhds z₀ (show (0 : ℝ) < r / 2 by positivity)] with z hz
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have he1 : (fun z => ∑' i, g i z) =ᶠ[𝓝 z₀] (fun z => ∑' i, f i z) := by
    filter_upwards [hev] with z hz
    simp only [hg, hz, one_mul]
  have he2 : ∀ i, g i =ᶠ[𝓝 z₀] f i := fun i => by
    filter_upwards [hev] with z hz
    simp only [hg, hz, one_mul]
  rw [← (he1.iteratedFDeriv ℝ N).eq_of_nhds, hT]
  exact tsum_congr fun i => ((he2 i).iteratedFDeriv ℝ N).eq_of_nhds

end Local

/-! ### Derivatives of one Gaussian term -/

/-- `max(x,1)⁸ e^{-x} ≤ C e^{-x/2}` for `x ≥ 0`. -/
private theorem jetEst_max_pow_mul_exp_le {x : ℝ} (hx : 0 ≤ x) :
    max x 1 ^ 8 * Real.exp (-x) ≤ 10321921 * Real.exp (-(x / 2)) := by
  have h1 : max x 1 ^ 8 ≤ x ^ 8 + 1 := by
    rcases le_total x 1 with h | h
    · rw [max_eq_right h]; norm_num; positivity
    · rw [max_eq_left h]; linarith
  have h2 : x ^ 8 ≤ 10321920 * Real.exp (x / 2) := by
    have := Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) 8
    norm_num [Nat.factorial] at this
    nlinarith
  have h3 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
  have e : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-(x / 2))
  have e2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc max x 1 ^ 8 * Real.exp (-x) ≤ (10321921 * Real.exp (x / 2)) * Real.exp (-x) := by
        gcongr; linarith
    _ = 10321921 * (Real.exp (x / 2) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
        rw [e]; ring
    _ = _ := by rw [e2]; ring

/-- Derivatives of `|u|²`, weighted by powers of `c`. -/
private theorem jetEst_normSq_deriv_le {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (u : Vel) :
    ‖iteratedFDeriv ℝ b (fun u : Vel => ‖u‖ ^ 2) u‖ * c ^ b ≤
      ‖u‖ ^ 2 + 2 * c * ‖u‖ + 2 * c ^ 2 := by
  obtain ⟨L, hLdef⟩ : ∃ L : Vel →L[ℝ] Vel →L[ℝ] ℝ, L = (2 : ℝ) • innerSL ℝ := ⟨_, rfl⟩
  have hfd : fderiv ℝ (fun v : Vel => ‖v‖ ^ 2) = fun v => L v := by
    funext v
    rw [(hasStrictFDerivAt_norm_sq v).hasFDerivAt.fderiv, hLdef]
    ext w; simp; rfl
  have hfd2 : fderiv ℝ (fderiv ℝ (fun v : Vel => ‖v‖ ^ 2)) = fun _ => L := by
    rw [hfd]; funext v; exact L.fderiv
  have hLv : ∀ v, ‖L v‖ = 2 * ‖v‖ := by
    intro v
    rw [hLdef, smul_apply, norm_smul, innerSL_apply_norm,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => (hLv v).le
  have hu := norm_nonneg u
  match b with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg c]
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hfd, hLv]
    nlinarith [sq_nonneg c, sq_nonneg ‖u‖]
  | m + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfd2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [norm_iteratedFDeriv_zero]
      have : ‖L‖ * c ^ (0 + 2) ≤ 2 * c ^ 2 := by
        rw [zero_add]; exact mul_le_mul_of_nonneg_right hL (by positivity)
      nlinarith [sq_nonneg ‖u‖]
    · rw [iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply, norm_zero, zero_mul]; positivity

/-- Derivatives of `|c y - p|²`. -/
private theorem jetEst_q_deriv_le {c : ℝ} (hc : 0 ≤ c) (p : Vel) (b : ℕ) (y : Vel) :
    ‖iteratedFDeriv ℝ b (fun y : Vel => ‖c • y - p‖ ^ 2) y‖ ≤
      ‖c • y - p‖ ^ 2 + 2 * c * ‖c • y - p‖ + 2 * c ^ 2 := by
  set S : Vel →L[ℝ] Vel := c • ContinuousLinearMap.id ℝ Vel
  have hS : ‖S‖ ≤ c := by
    refine (norm_smul_le c (ContinuousLinearMap.id ℝ Vel)).trans ?_
    rw [Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le
  have hsmooth : ContDiff ℝ ∞ (fun u : Vel => ‖u - p‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have he : (fun y : Vel => ‖c • y - p‖ ^ 2) = (fun u : Vel => ‖u - p‖ ^ 2) ∘ S := by
    funext y; simp [S]
  rw [he, S.iteratedFDeriv_comp_right hsmooth y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hsub := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun u : Vel => ‖u‖ ^ 2) b p (S y)

  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsub]
  have hSy : S y - p = c • y - p := by simp [S]
  rw [hSy]
  calc ‖iteratedFDeriv ℝ b (fun u : Vel => ‖u‖ ^ 2) (c • y - p)‖ * ‖S‖ ^ b
      ≤ ‖iteratedFDeriv ℝ b (fun u : Vel => ‖u‖ ^ 2) (c • y - p)‖ * c ^ b := by
        gcongr
    _ ≤ _ := jetEst_normSq_deriv_le hc b _

/-- Derivatives of a function of the velocity, as a function on phase space. -/
private theorem jetEst_snd_deriv_le {h : Vel → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℕ) (z : Vel × Vel) :
    ‖iteratedFDeriv ℝ a (fun z : Vel × Vel => h z.2) z‖ ≤ ‖iteratedFDeriv ℝ a h z.2‖ := by
  have e : (fun z : Vel × Vel => h z.2) = h ∘ (ContinuousLinearMap.snd ℝ Vel Vel) := rfl
  rw [e, (ContinuousLinearMap.snd ℝ Vel Vel).iteratedFDeriv_comp_right hh z
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ ‖iteratedFDeriv ℝ a h ((ContinuousLinearMap.snd ℝ Vel Vel) z)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _)
          (ContinuousLinearMap.norm_snd_le ℝ Vel Vel)) (norm_nonneg _)
    _ = _ := by simp

/-- Derivatives of a function of the position, as a function on phase space. -/
private theorem jetEst_fst_deriv_le {h : Vel → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℕ) (z : Vel × Vel) :
    ‖iteratedFDeriv ℝ a (fun z : Vel × Vel => h z.1) z‖ ≤ ‖iteratedFDeriv ℝ a h z.1‖ := by
  have e : (fun z : Vel × Vel => h z.1) = h ∘ (ContinuousLinearMap.fst ℝ Vel Vel) := rfl
  rw [e, (ContinuousLinearMap.fst ℝ Vel Vel).iteratedFDeriv_comp_right hh z
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ ‖iteratedFDeriv ℝ a h ((ContinuousLinearMap.fst ℝ Vel Vel) z)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _)
          (ContinuousLinearMap.norm_fst_le ℝ Vel Vel)) (norm_nonneg _)
    _ = _ := by simp

private theorem jetEst_q_contDiff (c : ℝ) (p : Vel) :
    ContDiff ℝ ∞ (fun y : Vel => ‖c • y - p‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (((contDiff_const (c := c)).smul contDiff_id).sub contDiff_const)

private theorem jetEst_expo_contDiff (c : ℝ) (p : Vel) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => A z.2 * ‖c • z.1 - p‖ ^ 2) :=
  (jetEst_sym_A.smooth.comp contDiff_snd).mul ((jetEst_q_contDiff c p).comp contDiff_fst)

/-- Derivatives of the Gaussian factor `exp(-A(v)|c y - p|²)` through order eight. -/
private theorem jetEst_gauss_deriv_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, 0 ≤ c → ∀ (p : Vel) (z : Vel × Vel)
    (n : ℕ), n ≤ 8 →
      ‖iteratedFDeriv ℝ n (fun z : Vel × Vel => Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2))) z‖ ≤
        K * Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2)) *
          max (A z.2 * (‖c • z.1 - p‖ ^ 2 + 2 * c * ‖c • z.1 - p‖ + 2 * c ^ 2)) 1 ^ 8 := by
  obtain ⟨KA, hKA, hbA⟩ := jetEst_sym_A.bound
  set K' := max KA 1
  have hK'1 : 1 ≤ K' := le_max_right _ _
  refine ⟨40320 * (2 * K') ^ 8, by positivity, fun c hc p z n hn => ?_⟩
  set f : Vel × Vel → ℝ := fun z => A z.2 * ‖c • z.1 - p‖ ^ 2 with hf
  set g : ℝ → ℝ := fun t => Real.exp (-1 * t)
  have hfe : (fun z : Vel × Vel => Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2))) = g ∘ f := by
    funext w; simp only [g, f, Function.comp_apply]; ring_nf
  set x := f z
  set u := ‖c • z.1 - p‖
  set Qb := u ^ 2 + 2 * c * u + 2 * c ^ 2
  set M := max (A z.2 * Qb) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hAz := A_pos z.2
  have hQb : 0 ≤ Qb := by positivity
  set Dm := 2 * K' * M
  have hDm : 1 ≤ Dm := by
    have : 1 ≤ K' * M := one_le_mul_of_one_le_of_one_le hK'1 hM1
    simp only [Dm]; nlinarith
  have hgc : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hfc : ContDiff ℝ ∞ f := jetEst_expo_contDiff c p
  have h := norm_iteratedFDeriv_comp_le (n := n) hgc hfc (by exact_mod_cast le_top) z
    (C := Real.exp (-x)) (D := Dm) ?_ ?_
  · rw [hfe]
    refine h.trans ?_
    have hfac : (n ! : ℝ) ≤ 40320 := by
      have : n ! ≤ 8 ! := Nat.factorial_le hn
      exact_mod_cast this
    have hDn : Dm ^ n ≤ Dm ^ 8 := pow_le_pow_right₀ hDm hn
    calc (n ! : ℝ) * Real.exp (-x) * Dm ^ n ≤ 40320 * Real.exp (-x) * Dm ^ 8 := by gcongr
      _ = _ := by simp only [Dm, x, f]; ring
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp only [g]
    rw [iteratedDeriv_exp_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [x]
  · intro i hi1 hin
    have hA' : ContDiff ℝ ∞ (fun z : Vel × Vel => A z.2) := jetEst_sym_A.smooth.comp contDiff_snd
    have hq' : ContDiff ℝ ∞ (fun z : Vel × Vel => ‖c • z.1 - p‖ ^ 2) :=
      (jetEst_q_contDiff c p).comp contDiff_fst
    refine (norm_iteratedFDeriv_mul_le hA' hq' z (by exact_mod_cast le_top)).trans ?_
    calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
          ‖iteratedFDeriv ℝ a (fun z : Vel × Vel => A z.2) z‖ *
          ‖iteratedFDeriv ℝ (i - a) (fun z : Vel × Vel => ‖c • z.1 - p‖ ^ 2) z‖
        ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (K' * A z.2) * Qb := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          gcongr
          · refine (jetEst_snd_deriv_le jetEst_sym_A.smooth a z).trans ?_
            exact (hbA a (by omega) z.2).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hAz.le)
          · refine (jetEst_fst_deriv_le (jetEst_q_contDiff c p) (i - a) z).trans ?_
            exact jetEst_q_deriv_le hc p (i - a) z.1
      _ = (2 : ℝ) ^ i * (K' * (A z.2 * Qb)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have : (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) = 2 ^ i := by
            exact_mod_cast Nat.sum_range_choose i
          rw [this]; ring
      _ ≤ (2 : ℝ) ^ i * (K' * M) ^ i := by
          gcongr
          calc K' * (A z.2 * Qb) ≤ K' * M := by gcongr; exact le_max_left _ _
            _ ≤ (K' * M) ^ i :=
                le_self_pow₀ (one_le_mul_of_one_le_of_one_le hK'1 hM1) (by omega)
      _ = Dm ^ i := by simp only [Dm]; rw [← mul_pow, mul_assoc]

/-- The rescaled Gaussian term `d B(v) exp(-A(v)|c y - p|²)`. -/
def jetEstTerm (d c : ℝ) (p : Vel) (z : Vel × Vel) : ℝ :=
  d * B z.2 * Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2))

/-- Smoothness of the Gaussian term. -/
private theorem jetEst_term_contDiff (d c : ℝ) (p : Vel) : ContDiff ℝ ∞ (jetEstTerm d c p) :=
  (contDiff_const.mul (jetEst_sym_B.smooth.comp contDiff_snd)).mul
    (Real.contDiff_exp.comp (jetEst_expo_contDiff c p).neg)

/-- Derivatives of the Gaussian term through order eight. -/
theorem jetEst_term_deriv_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ d c : ℝ, 0 ≤ d → 0 ≤ c → ∀ (p : Vel)
    (z : Vel × Vel) (n : ℕ), n ≤ 8 →
      ‖iteratedFDeriv ℝ n (jetEstTerm d c p) z‖ ≤
        K * d * B z.2 * Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2)) *
          max (A z.2 * (‖c • z.1 - p‖ ^ 2 + 2 * c * ‖c • z.1 - p‖ + 2 * c ^ 2)) 1 ^ 8 := by
  obtain ⟨KB, hKB, hbB⟩ := jetEst_sym_B.bound
  obtain ⟨KG, hKG, hbG⟩ := jetEst_gauss_deriv_le
  refine ⟨256 * KB * KG, by positivity, fun d c hd hc p z n hn => ?_⟩
  set G : Vel × Vel → ℝ := fun z => Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2))
  have hGc : ContDiff ℝ ∞ G := Real.contDiff_exp.comp (jetEst_expo_contDiff c p).neg
  have hBc : ContDiff ℝ ∞ (fun z : Vel × Vel => B z.2) := jetEst_sym_B.smooth.comp contDiff_snd
  have he : jetEstTerm d c p = d • (fun z : Vel × Vel => B z.2 * G z) := by
    funext w; simp only [jetEstTerm, G, Pi.smul_apply, smul_eq_mul]; ring
  rw [he, iteratedFDeriv_const_smul_apply ((hBc.mul hGc).contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg hd]
  set E := Real.exp (-(A z.2 * ‖c • z.1 - p‖ ^ 2))
  set M := max (A z.2 * (‖c • z.1 - p‖ ^ 2 + 2 * c * ‖c • z.1 - p‖ + 2 * c ^ 2)) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hE := (Real.exp_pos (-(A z.2 * ‖c • z.1 - p‖ ^ 2))).le
  have hBz := (B_pos z.2).le
  have hsum : ‖iteratedFDeriv ℝ n (fun z : Vel × Vel => B z.2 * G z) z‖ ≤
      256 * KB * KG * B z.2 * E * M ^ 8 := by
    refine (norm_iteratedFDeriv_mul_le hBc hGc z (by exact_mod_cast le_top)).trans ?_
    calc ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) *
          ‖iteratedFDeriv ℝ a (fun z : Vel × Vel => B z.2) z‖ * ‖iteratedFDeriv ℝ (n - a) G z‖
        ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (KB * B z.2) * (KG * E * M ^ 8) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          gcongr
          · exact (jetEst_snd_deriv_le jetEst_sym_B.smooth a z).trans (hbB a (by omega) z.2)
          · exact hbG c hc p z (n - a) (by omega)
      _ = (2 : ℝ) ^ n * (KB * KG * B z.2 * E * M ^ 8) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have : (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ)) = 2 ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [this]; ring
      _ ≤ 256 * (KB * KG * B z.2 * E * M ^ 8) := by
          gcongr
          calc (2 : ℝ) ^ n ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hn
            _ = 256 := by norm_num
      _ = _ := by ring
  calc d * ‖iteratedFDeriv ℝ n (fun z : Vel × Vel => B z.2 * G z) z‖
      ≤ d * (256 * KB * KG * B z.2 * E * M ^ 8) := mul_le_mul_of_nonneg_left hsum hd
    _ = _ := by ring

/-! ### The weighted jet of the free datum -/

private theorem jetEst_scaled_arith {Dv u : ℝ} (hD : 1 ≤ Dv) (hu : 0 ≤ u) :
    (1 + Dv ^ 2) * (u ^ 2 + 2 * Dv⁻¹ * u + 2 * Dv⁻¹ ^ 2) ≤
      9 * max ((1 + Dv ^ 2) * u ^ 2) 1 := by
  have hD0 : 0 < Dv := by linarith
  set m := max ((1 + Dv ^ 2) * u ^ 2) 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmx : (1 + Dv ^ 2) * u ^ 2 ≤ m := le_max_left _ _
  have h1 : (1 + Dv ^ 2) * Dv⁻¹ ^ 2 ≤ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
  have h2 : (1 + Dv ^ 2) * Dv⁻¹ ≤ 2 * Dv := by
    rw [← div_eq_mul_inv, div_le_iff₀ hD0]; nlinarith
  have h3 : Dv * u ≤ m := by
    rcases le_total (Dv * u) 1 with h | h
    · linarith
    · have : Dv * u ≤ (Dv * u) ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
  have h4 : (1 + Dv ^ 2) * (2 * Dv⁻¹ * u) ≤ 4 * m := by
    have : (1 + Dv ^ 2) * (2 * Dv⁻¹ * u) = 2 * u * ((1 + Dv ^ 2) * Dv⁻¹) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * u)]
  nlinarith

/-- The weighted derivatives of one term of the free datum in the moving frame,
with position directions rescaled by `D(V)⁻¹`. -/
private theorem jetEst_term_scaled_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, 0 ≤ d → ∀ (p : Vel) (w : Vel × Vel)
    (j : ℕ), j ≤ 8 →
      ‖(iteratedFDeriv ℝ j (jetEstTerm d 1 p) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        K * d * B w.2 * Real.exp (-(D w.2 ^ 2 * ‖w.1 - p‖ ^ 2 / 4)) := by
  obtain ⟨K, hK, hb⟩ := jetEst_term_deriv_le
  refine ⟨K * 9 ^ 8 * 10321921, by positivity, fun d hd p w j hj => ?_⟩
  have hD1 := one_le_D w.2
  have hD0 : D w.2 ≠ 0 := by linarith
  set c := (D w.2)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set z : Vel × Vel := (D w.2 • w.1, w.2)
  have hcz : c • z.1 = w.1 := by simp only [z, c, smul_smul, inv_mul_cancel₀ hD0, one_smul]
  have hz : frameScale c z = w := by
    simp only [frameScale, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [hcz]
  have hcomp : jetEstTerm d c p = jetEstTerm d 1 p ∘ frameScale c := by
    funext y
    simp [jetEstTerm, frameScale]
  have h := (frameScale c).iteratedFDeriv_comp_right (jetEst_term_contDiff d 1 p) z (i := j)
    (by exact_mod_cast le_top)
  rw [← hcomp, hz] at h
  rw [← h]
  refine (hb d c hd hc0 p z j hj).trans ?_
  have hz2 : z.2 = w.2 := rfl
  rw [hcz, hz2]
  set u := ‖w.1 - p‖
  have hu := norm_nonneg (w.1 - p)
  set x := A w.2 * u ^ 2
  have hx : 0 ≤ x := by have := A_pos w.2; positivity
  have hM : max (A w.2 * (u ^ 2 + 2 * c * u + 2 * c ^ 2)) 1 ≤ 9 * max x 1 := by
    refine max_le ?_ (by have := le_max_right x 1; linarith)
    exact jetEst_scaled_arith hD1 hu
  have hBd : 0 ≤ d * B w.2 := mul_nonneg hd (B_pos w.2).le
  have hE := jetEst_max_pow_mul_exp_le hx
  have hexp : Real.exp (-(x / 2)) ≤ Real.exp (-(D w.2 ^ 2 * u ^ 2 / 4)) := by
    refine Real.exp_le_exp.mpr ?_
    simp only [x, A]
    nlinarith [sq_nonneg u, sq_nonneg (D w.2), mul_nonneg (sq_nonneg (D w.2)) (sq_nonneg u)]
  calc K * d * B w.2 * Real.exp (-x) * max (A w.2 * (u ^ 2 + 2 * c * u + 2 * c ^ 2)) 1 ^ 8
      ≤ K * d * B w.2 * Real.exp (-x) * (9 * max x 1) ^ 8 := by
        have := (B_pos w.2).le
        gcongr
    _ = K * 9 ^ 8 * (d * B w.2) * (max x 1 ^ 8 * Real.exp (-x)) := by ring
    _ ≤ K * 9 ^ 8 * (d * B w.2) * (10321921 * Real.exp (-(x / 2))) := by gcongr
    _ ≤ K * 9 ^ 8 * (d * B w.2) * (10321921 * Real.exp (-(D w.2 ^ 2 * u ^ 2 / 4))) := by gcongr
    _ = _ := by ring

/-- Local summable bounds for the unscaled terms of the free datum. -/
private theorem jetEst_term_local_le (d : ℝ) (hd : 0 ≤ d) (w₀ : Vel × Vel) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k ≤ 8, ∀ (i : Lattice), ∀ z ∈ Metric.closedBall w₀ 1,
      ‖iteratedFDeriv ℝ k (jetEstTerm d 1 (lat i)) z‖ ≤ C * Real.exp (-(‖lat i‖ ^ 2 / 4)) := by
  obtain ⟨K, hK, hb⟩ := jetEst_term_deriv_le
  have hcpt := isCompact_closedBall w₀ 1
  obtain ⟨Bm, hBm⟩ := hcpt.exists_bound_of_continuousOn
    (B_continuous.comp continuous_snd).continuousOn
  have hAc : Continuous A := by
    unfold A; exact continuous_const.add (D_continuous.pow 2)
  obtain ⟨Am, hAm⟩ := hcpt.exists_bound_of_continuousOn (hAc.comp continuous_snd).continuousOn
  set ρ := ‖w₀‖ + 1
  refine ⟨K * d * max Bm 0 * 5 ^ 8 * max Am 1 ^ 8 * 10321921 * Real.exp (ρ ^ 2 / 2),
    by positivity, fun k hk i z hz => ?_⟩
  refine (hb d 1 hd zero_le_one (lat i) z k hk).trans ?_
  rw [one_smul]
  set u := ‖z.1 - lat i‖
  have hu := norm_nonneg (z.1 - lat i)
  have hA1 : 1 ≤ A z.2 := by unfold A; nlinarith [sq_nonneg (D z.2)]
  have hBz : B z.2 ≤ max Bm 0 := by
    have := hBm z hz; rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have hAz : A z.2 ≤ max Am 1 := by
    have := hAm z hz; rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have hB0 := (B_pos z.2).le
  have hM : max (A z.2 * (u ^ 2 + 2 * 1 * u + 2 * 1 ^ 2)) 1 ≤ 5 * max Am 1 * max (u ^ 2) 1 := by
    have hm1 : 1 ≤ max (u ^ 2) 1 := le_max_right _ _
    have hmu : u ^ 2 ≤ max (u ^ 2) 1 := le_max_left _ _
    have hA' : 1 ≤ max Am 1 := le_max_right _ _
    have hq : u ^ 2 + 2 * 1 * u + 2 * 1 ^ 2 ≤ 5 * max (u ^ 2) 1 := by nlinarith
    refine max_le ?_ (by nlinarith)
    calc A z.2 * (u ^ 2 + 2 * 1 * u + 2 * 1 ^ 2) ≤ max Am 1 * (5 * max (u ^ 2) 1) :=
          mul_le_mul hAz hq (by positivity) (by positivity)
      _ = _ := by ring
  have hex : Real.exp (-(A z.2 * u ^ 2)) ≤ Real.exp (-(u ^ 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hE := jetEst_max_pow_mul_exp_le (sq_nonneg u)
  have hρ : ‖z.1‖ ≤ ρ := by
    have h1 : ‖z - w₀‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
    have h2 : ‖z.1 - w₀.1‖ ≤ ‖z - w₀‖ := norm_fst_le (z - w₀)
    have h3 : ‖w₀.1‖ ≤ ‖w₀‖ := norm_fst_le w₀
    have := norm_le_insert' z.1 w₀.1
    simp only [ρ]; linarith [norm_sub_norm_le z.1 w₀.1]
  have hlat : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (ρ ^ 2 / 2) * Real.exp (-(‖lat i‖ ^ 2 / 4)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : ‖lat i‖ ≤ u + ‖z.1‖ := by
      calc ‖lat i‖ = ‖z.1 - (z.1 - lat i)‖ := by congr 1; abel
        _ ≤ ‖z.1‖ + u := norm_sub_le _ _
        _ = u + ‖z.1‖ := add_comm _ _
    have hz1 := norm_nonneg z.1
    have h2 : ‖lat i‖ ^ 2 ≤ 2 * u ^ 2 + 2 * ρ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (u - ‖z.1‖)]
    nlinarith
  calc K * d * B z.2 * Real.exp (-(A z.2 * u ^ 2)) *
        max (A z.2 * (u ^ 2 + 2 * 1 * u + 2 * 1 ^ 2)) 1 ^ 8
      ≤ K * d * max Bm 0 * Real.exp (-(u ^ 2)) * (5 * max Am 1 * max (u ^ 2) 1) ^ 8 := by
        gcongr
    _ = K * d * max Bm 0 * 5 ^ 8 * max Am 1 ^ 8 * (max (u ^ 2) 1 ^ 8 * Real.exp (-(u ^ 2))) := by
        ring
    _ ≤ K * d * max Bm 0 * 5 ^ 8 * max Am 1 ^ 8 * (10321921 * Real.exp (-(u ^ 2 / 2))) := by
        gcongr
    _ ≤ K * d * max Bm 0 * 5 ^ 8 * max Am 1 ^ 8 *
          (10321921 * (Real.exp (ρ ^ 2 / 2) * Real.exp (-(‖lat i‖ ^ 2 / 4)))) := by gcongr
    _ = _ := by ring

/-- Summability of `exp(-|k|²/4)` over the lattice. -/
private theorem jetEst_lat_summable : Summable (fun i : Lattice => Real.exp (-(‖lat i‖ ^ 2 / 4))) := by
  refine (theta_summable (c := 1 / 4) (by norm_num) 0).congr fun i => ?_
  rw [zero_sub, norm_neg]; ring_nf

/-- In the moving frame the free part of the signed map is the lattice sum of
the Gaussian terms. -/
private theorem jetEst_movingFrame_free (d : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    movingFrame (signedSlabMap d 0) t = fun w => ∑' k : Lattice, jetEstTerm d 1 (lat k) w := by
  funext w
  simp only [movingFrame, signedSlabMap, ite_eq_left ht, collisionRhs_zero, integral_zero, add_zero,
    free, datum, jetEstTerm, one_smul]
  refine tsum_congr fun k => ?_
  have : w.1 - τ t • w.2 - t • w.2 + w.2 = w.1 := by unfold τ; module
  rw [this]

/-- The free datum differentiated in the moving frame costs `C d H ≤ C d W_*`. -/
theorem jetEst_free_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 ≤ d → ∀ t ∈ Ico (0 : ℝ) 1,
    jetNorm (signedSlabMap d 0) t ≤ ENNReal.ofReal (C * d) := by
  obtain ⟨K, hK, hb⟩ := jetEst_term_scaled_le
  refine ⟨K, hK, fun d hd t ht => ?_⟩
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  rw [← volterra_norm_eight]
  refine volterra_norm_le fun j _ hj8 w => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨Cl, hCl, hloc⟩ := jetEst_term_local_le d hd w
  unfold volterraTerm
  rw [jetEst_movingFrame_free d ht2]
  have hT := jetEst_iteratedFDeriv_tsum_local (N := j) (f := fun k : Lattice => jetEstTerm d 1 (lat k))
    (fun k => jetEst_term_contDiff d 1 (lat k)) (z₀ := w) one_pos
    (u := fun _ i => Cl * Real.exp (-(‖lat i‖ ^ 2 / 4)))
    (fun _ _ => jetEst_lat_summable.mul_left Cl) (fun k hk i z hz => hloc k (hk.trans hj8) i z hz)
  rw [hT]
  set T : Lattice → ContinuousMultilinearMap ℝ (fun _ : Fin j => Vel × Vel) ℝ :=
    fun k => iteratedFDeriv ℝ j (jetEstTerm d 1 (lat k)) w
  have hTs : Summable T := Summable.of_norm_bounded (jetEst_lat_summable.mul_left Cl)
    fun i => hloc j hj8 i w (Metric.mem_closedBall_self zero_le_one)
  set Φ := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w.2)⁻¹)
  have hmap : (∑' k, T k).compContinuousLinearMap (fun _ => frameScale (D w.2)⁻¹) =
      ∑' k, (T k).compContinuousLinearMap (fun _ => frameScale (D w.2)⁻¹) := by
    have := Φ.map_tsum hTs
    simpa only [Φ, ContinuousMultilinearMap.compContinuousLinearMapL_apply] using this
  rw [hmap]
  have hD2 : 0 < D w.2 ^ 2 / 4 := D_sq_div_pos w.2
  have hg : Summable fun k : Lattice =>
      K * d * B w.2 * Real.exp (-(D w.2 ^ 2 * ‖w.1 - lat k‖ ^ 2 / 4)) := by
    refine ((theta_summable hD2 w.1).mul_left (K * d * B w.2)).congr fun k => ?_
    congr 2; ring
  have hle : ∀ k, ‖(T k).compContinuousLinearMap (fun _ => frameScale (D w.2)⁻¹)‖ ≤
      K * d * B w.2 * Real.exp (-(D w.2 ^ 2 * ‖w.1 - lat k‖ ^ 2 / 4)) :=
    fun k => hb d hd (lat k) w j hj8
  have hnorm := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg)
  have hsum := Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg) hg
  have hH : ∑' k : Lattice, K * d * B w.2 * Real.exp (-(D w.2 ^ 2 * ‖w.1 - lat k‖ ^ 2 / 4)) =
      K * d * H t (w.1 - τ t • w.2) w.2 := by
    rw [tsum_mul_left, H]
    simp only [sub_add_cancel]
    ring
  have hW := Wstar_pos t (w.1 - τ t • w.2) w.2
  have hHW : H t (w.1 - τ t • w.2) w.2 ≤ Wstar t (w.1 - τ t • w.2) w.2 :=
    le_add_of_nonneg_right (Pstar_pos _).le
  rw [div_le_iff₀ hW]
  calc _ ≤ _ := hnorm
    _ ≤ _ := hsum
    _ = K * d * H t (w.1 - τ t • w.2) w.2 := hH
    _ ≤ K * d * Wstar t (w.1 - τ t • w.2) w.2 := by gcongr

end BoltzmannBlowup.Torus
