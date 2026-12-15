module

public import BoltzmannBlowup.Torus.Regularity.JetNorm
public import BoltzmannBlowup.Torus.Construction.GainBound
public import BoltzmannBlowup.Torus.Regularity.PlaneStar

/-!
# The order-zero collision estimate with mixed weights (§3.1)

If `|f| ≤ R W` and `|f| ≤ m W_*` at time `s ≤ S < 1`, then
`|Q(f,f)| ≤ C_S R m W_*`. In the gain the faster outgoing velocity is
bounded by `m W_*` and the slower by `R W`; in Carleman's representation
the faster velocity lies on the plane, where the plane estimate `eq:plane` (2.4) for `W_*`
(`jetEst_plane_star`, exponent `7/3 = 1 + 4/3`) applies, and the potential
estimate for `W` gives `V^{-2}`, so the gain is `≲ R m P_*`. The loss is
`|f(v)| ρ_{|f|} ≤ m W_* R ρ_W` and `ρ_W ≲ K ≤ C_S`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The plane estimate (2.4) for the weight `W_*` with `δ = 4/3`, away
from the focus. On the shell `Σ_R` one has `P_* ≤ R^{-13/3}` and
`H ≤ R^{-3} θ(R^{4/3}/4, x + τ u)`; on the plane `p + L` the image
`x + τ (p + L) ∩ B_{2R}` is a disc of radius `2|τ|R` in an affine plane, the
lattice points within distance `1` of it number `O((|τ|R + 1)²)`, each
contributing `O(τ^{-2} R^{-4/3})` (Gaussian of width `R^{-2/3}` on the
plane), and the others are exponentially small; with `|τ| ≥ 1 - S` this is
`O_S(R^{2/3})`, hence `O_S(R^{-7/3})` in all. -/
theorem jetEst_plane_star : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (x p : Vel) (R : ℝ),
    1 ≤ R → ∀ L : Submodule ℝ Vel, Module.finrank ℝ L = 2 →
      ∫⁻ y : L, (shell R).indicator (fun u => ENNReal.ofReal (Wstar t x u)) (p + y) ≤
        ENNReal.ofReal (C * R ^ (-(7 / 3 : ℝ))) :=
  planeStar_plane

/-- Velocity slices of `W_*` are measurable. -/
theorem jetEst_Wstar_slice_measurable (t : ℝ) (x : Vel) : Measurable (fun u => Wstar t x u) := by
  have hH : Measurable (fun u => H t x u) :=
    (H_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
  have hP : Continuous Pstar := by
    unfold Pstar
    exact (show Continuous bracket by unfold bracket; fun_prop).rpow_const fun u =>
      Or.inl (bracket_pos u).ne'
  exact hH.add hP.measurable

/-- The part of `W_*` above a bracket threshold. -/
def jetEstFastStar (t : ℝ) (x : Vel) (r : ℝ) (u : Vel) : ℝ≥0∞ :=
  {u : Vel | r ≤ bracket u}.indicator (fun u => ENNReal.ofReal (Wstar t x u)) u

/-- Summing the plane estimate for `W_*` over dyadic shells above `max 1 r`. -/
theorem jetEst_plane_fast_star : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (x p : Vel) (r : ℝ),
    0 < r → ∀ L : Submodule ℝ Vel, Module.finrank ℝ L = 2 →
      ∫⁻ y : L, jetEstFastStar t x r (p + y) ≤ ENNReal.ofReal (C * r ^ (-(7 / 3 : ℝ))) := by
  intro S hS
  obtain ⟨C, hC, hplane⟩ := jetEst_plane_star S hS
  have ha : (0 : ℝ) < 7 / 3 := by norm_num
  have hq : 0 < 1 - (2 : ℝ) ^ (-(7 / 3 : ℝ)) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨C / (1 - (2 : ℝ) ^ (-(7 / 3 : ℝ))), div_pos hC hq, ?_⟩
  intro t ht x p r hr L hL
  set R₀ := max 1 r with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀1
  have hpt (u : Vel) : jetEstFastStar t x r u ≤
      ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (Wstar t x u)) u := by
    unfold jetEstFastStar
    by_cases hu : r ≤ bracket u
    · have hb1 : 1 ≤ bracket u := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      have hx : 1 ≤ bracket u / R₀ := by
        rw [one_le_div hR₀pos]; exact max_le hb1 hu
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
      have hmem : u ∈ shell ((2 : ℝ) ^ n * R₀) := by
        constructor
        · rwa [le_div_iff₀ hR₀pos] at hn1
        · rw [div_lt_iff₀ hR₀pos, pow_succ] at hn2
          linarith
      rw [indicator_of_mem (show u ∈ {u : Vel | r ≤ bracket u} from hu)]
      refine le_trans (le_of_eq ?_) (le_tsum _ n)
      rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem (show u ∉ {u : Vel | r ≤ bracket u} from hu)]
      exact bot_le
  have hmeas (n : ℕ) : AEMeasurable (fun y : L =>
      (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (Wstar t x u)) (p + y)) :=
    (((ENNReal.measurable_ofReal.comp (jetEst_Wstar_slice_measurable t x)).indicator
      (shell_measurable _)).comp (measurable_const.add measurable_subtype_coe)).aemeasurable
  have hsum := dyadic_tail ha hR₀pos
  have hterm (n : ℕ) : 0 ≤ C * ((2 : ℝ) ^ n * R₀) ^ (-(7 / 3 : ℝ)) := by positivity
  calc ∫⁻ y : L, jetEstFastStar t x r (p + y)
      ≤ ∫⁻ y : L, ∑' n : ℕ,
          (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (Wstar t x u)) (p + y) :=
        lintegral_mono fun y => hpt _
    _ = ∑' n : ℕ, ∫⁻ y : L,
          (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (Wstar t x u)) (p + y) :=
        lintegral_tsum hmeas
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ n * R₀) ^ (-(7 / 3 : ℝ))) :=
        CompleteLattice.summable.tsum_le_tsum (fun n => hplane t ht x p _
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR₀1) L hL) CompleteLattice.summable
    _ = ENNReal.ofReal (C * (R₀ ^ (-(7 / 3 : ℝ)) / (1 - (2 : ℝ) ^ (-(7 / 3 : ℝ))))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hterm ((hsum.mul_left C).summable),
          (hsum.mul_left C).tsum_eq]
    _ ≤ ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(7 / 3 : ℝ))) * r ^ (-(7 / 3 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : R₀ ^ (-(7 / 3 : ℝ)) ≤ r ^ (-(7 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (by norm_num)
        rw [show C / (1 - (2 : ℝ) ^ (-(7 / 3 : ℝ))) * r ^ (-(7 / 3 : ℝ)) =
          C * (r ^ (-(7 / 3 : ℝ)) / (1 - (2 : ℝ) ^ (-(7 / 3 : ℝ)))) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hq.le) hC.le

/-- The product of the weights with the faster (second) velocity weighted by `W_*`. -/
def jetEstMixPair (t : ℝ) (x : Vel) (a b : Vel) : ℝ≥0∞ :=
  if bracket a ≤ bracket b then ENNReal.ofReal (W t x a) * ENNReal.ofReal (Wstar t x b) else 0

/-- The mixed weight product `jetEstMixPair` composed with measurable maps is measurable. -/
theorem jetEst_mixPair_measurable_comp {α : Type*} [MeasurableSpace α] (t : ℝ) (x : Vel)
    {f g : α → Vel} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => jetEstMixPair t x (f p) (g p)) := by
  have hW := W_slice_measurable t x
  have hWs := jetEst_Wstar_slice_measurable t x
  have hb : Continuous bracket := by unfold bracket; fun_prop
  unfold jetEstMixPair
  refine Measurable.ite (measurableSet_le (hb.measurable.comp hf)
    (hb.measurable.comp hg)) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (hW.comp hf)).mul
    (ENNReal.measurable_ofReal.comp (hWs.comp hg))

private theorem jetEst_arith {V : ℝ} (hV : 0 < V) :
    (V / Real.sqrt 2) ^ (-(7 / 3 : ℝ)) / V ^ 2 =
      Real.sqrt 2 ^ (7 / 3 : ℝ) * V ^ (-(13 / 3 : ℝ)) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [show -(13 / 3 : ℝ) = -(7 / 3) - 2 by ring, Real.rpow_sub hV, Real.rpow_two,
    Real.div_rpow hV.le hs.le, Real.rpow_neg hs.le, Real.rpow_neg hV.le]
  have h1 : 0 < Real.sqrt 2 ^ (7 / 3 : ℝ) := by positivity
  have h2 : 0 < V ^ (7 / 3 : ℝ) := by positivity
  field_simp

private theorem jetEst_div_le {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)) X

/-- The mixed gain estimate: `∫ W(slower) W_*(faster) dσ dw ≲_S P_*(v)` on `[0,S]`. -/
theorem jetEst_mixed_gain : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ x v : Vel,
    ∫⁻ p, jetEstMixPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
      ENNReal.ofReal (C * Pstar v) := by
  intro S hS
  obtain ⟨C1, hC1, hfast⟩ := jetEst_plane_fast_star S hS
  obtain ⟨C2, hC2, hpot⟩ := potential_estimate
  set KS := (1 - S) ^ (-(1 / 3 : ℝ))
  have hKS : 0 ≤ KS := by positivity
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨C1 * Real.sqrt 2 ^ (7 / 3 : ℝ) / Real.pi * C2 * KS + 1, by positivity, ?_⟩
  intro t ht x v
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have ht1 : t ≠ 1 := by linarith [ht.2]
  have hKt : K t ≤ KS := by
    unfold K
    have h1 : 1 - S ≤ |1 - t| := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  have hK := K_nonneg t
  set V := bracket v with hVdef
  have hV : 0 < V := by rw [hVdef]; unfold bracket; positivity
  set c := C1 * (V / Real.sqrt 2) ^ (-(7 / 3 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hinner (z : Vel) (hz : z ≠ 0) :
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, jetEstMixPair t x (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal c := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (W t x (v + z)) *
            ENNReal.ofReal (1 / ‖z‖) * jetEstFastStar t x (V / Real.sqrt 2) (v + y) := by
          refine lintegral_mono fun y => ?_
          have hy : ⟪z, (y : Vel)⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
          have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          refine (jetEst_div_le hz0 hsq).trans ?_
          unfold jetEstMixPair
          by_cases hle : bracket (v + z) ≤ bracket (v + (y : Vel))
          · rw [ite_eq_left hle]
            have hf : V / Real.sqrt 2 ≤ bracket (v + (y : Vel)) := bracket_fast v z y hy hle
            unfold jetEstFastStar
            rw [indicator_of_mem
              (show v + (y : Vel) ∈ {u : Vel | V / Real.sqrt 2 ≤ bracket u} from hf)]
            rw [mul_right_comm]
          · rw [ite_eq_right hle, zero_mul]
            exact bot_le
      _ = ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) *
            ∫⁻ y : (Submodule.span ℝ {z})ᗮ, jetEstFastStar t x (V / Real.sqrt 2) (v + y) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right (hfast t ht x v _ (div_pos hV hs2) _
            (Submodule.finrank_orthogonal_span_singleton hz)) _
  have houter (z : Vel) :
      ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        (∫⁻ y : (Submodule.span ℝ {z})ᗮ, jetEstMixPair t x (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) := by
    by_cases hz : z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hW := (W_pos t x (v + z)).le
    refine (mul_le_mul_right (hinner z hz) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hm : Measurable (Function.uncurry (jetEstMixPair t x)) :=
    jetEst_mixPair_measurable_comp t x measurable_fst measurable_snd
  calc _ = ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, jetEstMixPair t x (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := carleman v hm
    _ ≤ ∫⁻ z, ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) :=
        lintegral_mono houter
    _ = ENNReal.ofReal (c / Real.pi) * ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * K t / V ^ 2) :=
        mul_le_mul_right (hpot t ht2 ht1 x v) _
    _ = ENNReal.ofReal (C1 * Real.sqrt 2 ^ (7 / 3 : ℝ) / Real.pi * C2 * K t * Pstar v) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h := jetEst_arith hV
        have h' : V ^ (-(13 / 3 : ℝ)) =
            (V / Real.sqrt 2) ^ (-(7 / 3 : ℝ)) / V ^ 2 / Real.sqrt 2 ^ (7 / 3 : ℝ) := by
          rw [h]; field_simp
        unfold Pstar
        rw [← hVdef, h', hc]
        field_simp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hP := (Pstar_pos v).le
        have : C1 * Real.sqrt 2 ^ (7 / 3 : ℝ) / Real.pi * C2 * K t ≤
            C1 * Real.sqrt 2 ^ (7 / 3 : ℝ) / Real.pi * C2 * KS + 1 := by
          have := mul_le_mul_of_nonneg_left hKt
            (by positivity : (0 : ℝ) ≤ C1 * Real.sqrt 2 ^ (7 / 3 : ℝ) / Real.pi * C2)
          linarith
        exact mul_le_mul_of_nonneg_right this hP

private theorem jetEst_abs_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∫⁻ a, ‖h a‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    |∫ a, h a ∂μ| ≤ C := by
  have h' := (eNorm_integral_le_lintegral_eNorm h).trans hb
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC] at h'

/-- The order-zero collision estimate at a point: if at time `s ≤ S` the
slice satisfies `|f| ≤ R W` and `|f| ≤ m W_*`, then `|Q(f,f)| ≤ C_S R m W_*`. -/
private theorem jetEst_collision_pointwise : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ (f : Gas) (R m : ℝ), 0 ≤ R →
    0 ≤ m → ∀ s ∈ Icc (0 : ℝ) S, ∀ x : Vel, (∀ u, |f s x u| ≤ R * W s x u) →
      (∀ u, |f s x u| ≤ m * Wstar s x u) →
        ∀ v, |collisionRhs κ f s x v| ≤ C * R * m * Wstar s x v := by
  intro S hS
  obtain ⟨Cg, hCg, hgain⟩ := jetEst_mixed_gain S hS
  obtain ⟨Cd, hCd, hdens⟩ := density_estimate
  set KS := (1 - S) ^ (-(1 / 3 : ℝ))
  have hKS : 0 ≤ KS := by positivity
  refine ⟨2 * Cg + Cd * KS + 1, by positivity, ?_⟩
  intro f R m hR hm s hs x hfR hfm v
  have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
  have hs1 : s ≠ 1 := by linarith [hs.2]
  have hKs : K s ≤ KS := by
    unfold K
    have h1 : 1 - S ≤ |1 - s| := by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  set g := f s x
  -- the gain
  have hgt : ∀ z : CollisionSpace, gainTerm κ g g v z =
      g (postV v z.1 z.2.val) * g (postW v z.1 z.2.val) := by
    intro z; simp [gainTerm, κ, Kernel.constant]
  set F : Vel → Vel → ℝ≥0∞ := jetEstMixPair s x
  have hpt : ∀ a b : Vel, ENNReal.ofReal (|g a * g b|) ≤
      ENNReal.ofReal (R * m) * (F a b + F b a) := by
    intro a b
    rw [abs_mul]
    by_cases hab : bracket a ≤ bracket b
    · have h1 : |g a| * |g b| ≤ (R * m) * (W s x a * Wstar s x b) := by
        have := mul_le_mul (hfR a) (hfm b) (abs_nonneg _) (by have := (W_pos s x a).le; positivity)
        linarith
      calc ENNReal.ofReal (|g a| * |g b|) ≤ ENNReal.ofReal ((R * m) * (W s x a * Wstar s x b)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (R * m) * F a b := by
            simp only [F, jetEstMixPair, ite_eq_left hab]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (W_pos s x a).le]
        _ ≤ _ := mul_le_mul_right le_self_add _
    · have hba : bracket b ≤ bracket a := (not_le.mp hab).le
      have h1 : |g a| * |g b| ≤ (R * m) * (W s x b * Wstar s x a) := by
        have := mul_le_mul (hfm a) (hfR b) (abs_nonneg _) (by have := (Wstar_pos s x a).le; positivity)
        linarith
      calc ENNReal.ofReal (|g a| * |g b|) ≤ ENNReal.ofReal ((R * m) * (W s x b * Wstar s x a)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (R * m) * F b a := by
            simp only [F, jetEstMixPair, ite_eq_left hba]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (W_pos s x b).le]
        _ ≤ _ := mul_le_mul_right le_add_self _
  have hV : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW' : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  have hmF : Measurable (fun p : CollisionSpace =>
      F (postV v p.1 p.2.val) (postW v p.1 p.2.val)) :=
    jetEst_mixPair_measurable_comp s x hV hW'
  have hgain_le : |gain κ f f s x v| ≤ 2 * R * m * (Cg * Pstar v) := by
    refine jetEst_abs_integral_le (by have := (Pstar_pos v).le; positivity) ?_
    calc ∫⁻ z, ‖gainTerm κ g g v z‖ₑ ∂collisionMeasure
        ≤ ∫⁻ z, ENNReal.ofReal (R * m) * (F (postV v z.1 z.2.val) (postW v z.1 z.2.val) +
            F (postW v z.1 z.2.val) (postV v z.1 z.2.val)) ∂collisionMeasure := by
          refine lintegral_mono fun z => ?_
          rw [Real.eNorm_eq_ofReal_abs, hgt]
          exact hpt _ _
      _ = ENNReal.ofReal (R * m) * (2 * ∫⁻ z, F (postV v z.1 z.2.val) (postW v z.1 z.2.val)
            ∂collisionMeasure) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmF,
            ← lintegral_collision_swap v F, two_mul]
      _ ≤ ENNReal.ofReal (R * m) * (2 * ENNReal.ofReal (Cg * Pstar v)) :=
          mul_le_mul_right (mul_le_mul_right (hgain s hs x v) _) _
      _ = ENNReal.ofReal (2 * R * m * (Cg * Pstar v)) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- the loss
  have hloss_le : |loss κ f s x v| ≤ R * (Cd * KS) := by
    have he : loss κ f s x v = ∫ w, g w := by simp [loss, g, κ, Kernel.constant]
    rw [he]
    refine jetEst_abs_integral_le (by positivity) ?_
    calc ∫⁻ w, ‖g w‖ₑ ≤ ∫⁻ w, ENNReal.ofReal R * ENNReal.ofReal (W s x w) := by
          refine lintegral_mono fun w => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hR]
          exact ENNReal.ofReal_le_ofReal (hfR w)
      _ = ENNReal.ofReal R * ∫⁻ w, ENNReal.ofReal (W s x w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal (Cd * K s) := mul_le_mul_right (hdens s hs2 hs1 x) _
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal (Cd * KS) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKs hCd.le)) _
      _ = _ := (ENNReal.ofReal_mul hR).symm
  have hPW : Pstar v ≤ Wstar s x v := le_add_of_nonneg_left (H_pos s x v).le
  have hWs := (Wstar_pos s x v).le
  have hP := (Pstar_pos v).le
  unfold collisionRhs
  calc |gain κ f f s x v - f s x v * loss κ f s x v|
      ≤ |gain κ f f s x v| + |f s x v| * |loss κ f s x v| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ 2 * R * m * (Cg * Pstar v) + (m * Wstar s x v) * (R * (Cd * KS)) :=
        add_le_add hgain_le (mul_le_mul (hfm v) hloss_le (abs_nonneg _) (by positivity))
    _ ≤ 2 * R * m * (Cg * Wstar s x v) + (m * Wstar s x v) * (R * (Cd * KS)) := by
        gcongr
    _ ≤ (2 * Cg + Cd * KS + 1) * R * m * Wstar s x v := by
        have : 0 ≤ R * m * Wstar s x v := by positivity
        nlinarith

/-- The order-zero weighted size is the pointwise ratio to `W_*`. -/
theorem jetEst_volterra_term_zero (h : Gas) (t : ℝ) (w : Vel × Vel) :
    volterraTerm 0 h t w = |h t (w.1 - τ t • w.2) w.2| / Wstar t (w.1 - τ t • w.2) w.2 := by
  unfold volterraTerm
  congr 1
  have e : (iteratedFDeriv ℝ 0 (movingFrame h t) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹) = iteratedFDeriv ℝ 0 (movingFrame h t) w := by
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    exact Subsingleton.elim _ _
  rw [e, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  rfl

/-- The order-zero collision estimate in the per-order norm (§3.1, first paragraph). -/
theorem jetEst_collision_zero : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Gas,
    SBall W R f → ∀ s ∈ Icc 0 S,
      volterraNorm 0 (collisionGas f) s ≤ ENNReal.ofReal (C * R) * volterraNorm 0 f s := by
  intro S hS
  obtain ⟨C, hC, hpt⟩ := jetEst_collision_pointwise S hS
  refine ⟨C, hC.le, fun R hR f hf s hs => ?_⟩
  have hgen : ∀ m : ℝ, 0 ≤ m → (∀ x u, |f s x u| ≤ m * Wstar s x u) →
      volterraNorm 0 (collisionGas f) s ≤ ENNReal.ofReal (C * R * m) := by
    intro m hm hfm
    refine volterra_norm_le fun j hj _ w => ?_
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [jetEst_volterra_term_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (Wstar_pos _ _ _)]
    exact hpt f R m hR hm s hs _ (fun u => hf.2 s _ u) (hfm _) _
  by_cases hN : volterraNorm 0 f s = ⊤
  · rcases hR.eq_or_lt with hR0 | hRpos
    · subst hR0
      refine (hgen 0 le_rfl fun x u => ?_).trans (by simp)
      have := hf.2 s x u
      simp only [zero_mul] at this ⊢
      exact this
    · rw [hN, ENNReal.mul_top (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact le_top
  · have hm := ENNReal.toReal_nonneg (a := volterraNorm 0 f s)
    refine (hgen _ hm fun x u => ?_).trans (le_of_eq ?_)
    · have h1 := volterra_term_le_norm (j := 0) (k := 0) le_rfl (by norm_num) f s (x + τ s • u, u)
      rw [jetEst_volterra_term_zero] at h1
      simp only [add_sub_cancel_right] at h1
      have h2 := (ENNReal.ofReal_le_iff_le_toReal hN).mp h1
      rwa [div_le_iff₀ (Wstar_pos _ _ _)] at h2
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN]

end BoltzmannBlowup.Torus
