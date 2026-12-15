module

public import BoltzmannBlowup.Torus.Construction.Counting
public import BoltzmannBlowup.Torus.Construction.Carleman
public import BoltzmannBlowup.Torus.Construction.Scalar
public import BoltzmannBlowup.Torus.Construction.Lattice
public import BoltzmannBlowup.Collision.GainSymmetry

/-!
# The gain of the weight

The gain estimate `eq:gain` (2.6) of §2.3. For identical inputs restrict to
the faster second outgoing velocity and double, using the antipodal symmetry
of the angular measure. In Carleman's representation `eq:carl` (2.5) the
faster velocity `v + y` lies on the plane `z^⊥` and has bracket at least
`V/√2` by energy conservation. Summing the plane estimate `eq:plane` (2.4)
over dyadic shells and applying the potential estimate gives
`Q⁺(W,W) ≲ K² P`.

Main declaration `gain_estimate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The gain of two non-negative functions of the outgoing velocities is
unchanged when the outgoing velocities are exchanged. -/
theorem lintegral_collision_swap (v : Vel) (F : Vel → Vel → ℝ≥0∞) :
    (∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫⁻ p, F (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  rw [← hp.lintegral_comp_emb (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)]
  refine lintegral_congr fun p => ?_
  simp only [Prod.map, id, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]

/-- Energy on Carleman's planes: if `y ⟂ z` then `⟨v+z⟩² + ⟨v+y⟩² ≥ ⟨v⟩²`. -/
theorem bracket_carleman (v z y : Vel) (h : ⟪z, y⟫ = 0) :
    bracket v ^ 2 ≤ bracket (v + z) ^ 2 + bracket (v + y) ^ 2 := by
  have hb (u : Vel) : bracket u ^ 2 = 1 + ‖u‖ ^ 2 := by
    unfold bracket
    rw [Real.sq_sqrt (by positivity)]
  rw [hb, hb, hb]
  have e1 : ‖v + z‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, z⟫ + ‖z‖ ^ 2 := norm_add_sq_real v z
  have e2 : ‖v + y‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, y⟫ + ‖y‖ ^ 2 := norm_add_sq_real v y
  have e3 : ‖v + z + y‖ ^ 2 = ‖v + z‖ ^ 2 + 2 * ⟪v + z, y⟫ + ‖y‖ ^ 2 := norm_add_sq_real _ y
  have e4 : ⟪v + z, y⟫ = ⟪v, y⟫ + ⟪z, y⟫ := inner_add_left v z y
  nlinarith [sq_nonneg ‖v + z + y‖]

/-- The faster of two Carleman velocities has bracket at least `V/√2`. -/
theorem bracket_fast (v z y : Vel) (h : ⟪z, y⟫ = 0) (hle : bracket (v + z) ≤ bracket (v + y)) :
    bracket v / Real.sqrt 2 ≤ bracket (v + y) := by
  have h1 := bracket_carleman v z y h
  have hz : 0 ≤ bracket (v + z) := by unfold bracket; positivity
  have hy : 0 ≤ bracket (v + y) := by unfold bracket; positivity
  have hv : 0 ≤ bracket v := by unfold bracket; positivity
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [div_le_iff₀ hs]
  have h2 : (bracket v) ^ 2 ≤ (bracket (v + y) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  exact (pow_le_pow_iff_left₀ hv (mul_nonneg hy hs.le) two_ne_zero).mp h2

/-- Velocity slices of the weight are measurable. -/
theorem W_slice_measurable (t : ℝ) (x : Vel) : Measurable (fun u => W t x u) :=
  (W_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable

/-- The restriction of the product of the weights to a faster second velocity. -/
def fastPair (t : ℝ) (x : Vel) (a b : Vel) : ℝ≥0∞ :=
  if bracket a ≤ bracket b then ENNReal.ofReal (W t x a) * ENNReal.ofReal (W t x b) else 0

/-- Measurability of `fastPair` along measurable maps. -/
private theorem fastPair_measurable_comp {α : Type*} [MeasurableSpace α] (t : ℝ) (x : Vel)
    {f g : α → Vel} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => fastPair t x (f p) (g p)) := by
  have hW := W_slice_measurable t x
  have hb : Continuous bracket := by unfold bracket; fun_prop
  unfold fastPair
  refine Measurable.ite (measurableSet_le (hb.measurable.comp hf)
    (hb.measurable.comp hg)) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (hW.comp hf)).mul
    (ENNReal.measurable_ofReal.comp (hW.comp hg))

/-- `fastPair` is jointly measurable. -/
theorem fastPair_measurable (t : ℝ) (x : Vel) :
    Measurable (Function.uncurry (fastPair t x)) :=
  fastPair_measurable_comp t x measurable_fst measurable_snd

/-- One of the two orders of the outgoing velocities is the faster. -/
private theorem fastPair_le (t : ℝ) (x a b : Vel) :
    ENNReal.ofReal (W t x a) * ENNReal.ofReal (W t x b) ≤ fastPair t x a b + fastPair t x b a := by
  unfold fastPair
  by_cases h : bracket a ≤ bracket b
  · rw [ite_eq_left h]
    exact le_self_add
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h).le, zero_add, mul_comm]

/-- Restrict to the faster second outgoing velocity and double. -/
theorem gain_le_two_fast (t : ℝ) (x v : Vel) :
    (∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
      ∂collisionMeasure) ≤
      2 * ∫⁻ p, fastPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure := by
  have hV : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW' : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  have hm : Measurable (fun p : CollisionSpace =>
      fastPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val)) :=
    fastPair_measurable_comp t x hV hW'
  calc _ ≤ ∫⁻ p, fastPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val) +
          fastPair t x (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure := by
        refine lintegral_mono fun p => ?_
        rw [ENNReal.ofReal_mul (W_pos _ _ _).le]
        exact fastPair_le t x _ _
    _ = 2 * ∫⁻ p, fastPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure := by
        have hs := lintegral_collision_swap v (fun a b => fastPair t x b a)
        rw [lintegral_add_left hm, ← hs, two_mul]

/-- The part of the weight above a bracket threshold. -/
def fastPart (t : ℝ) (x : Vel) (r : ℝ) (u : Vel) : ℝ≥0∞ :=
  {u : Vel | r ≤ bracket u}.indicator (fun u => ENNReal.ofReal (W t x u)) u

/-- Summing `eq:plane` (2.4) over dyadic shells above `max 1 r`. -/
theorem plane_fast : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x p : Vel) (r : ℝ), 0 < r →
    ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, fastPart t x r (p + y) ≤ ENNReal.ofReal (C * K t * r ^ (-(1 + δ))) := by
  obtain ⟨C, hC, hplane⟩ := plane_estimate
  have ha : 0 < 1 + δ := by unfold δ; norm_num
  have hq : 0 < 1 - (2 : ℝ) ^ (-(1 + δ)) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨C / (1 - (2 : ℝ) ^ (-(1 + δ))), div_pos hC hq, ?_⟩
  intro t ht ht1 x p r hr S hS
  set R₀ := max 1 r with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀1
  have hK := K_nonneg t
  have hpt (u : Vel) : fastPart t x r u ≤
      ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) u := by
    unfold fastPart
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
  have hmeas (n : ℕ) : AEMeasurable (fun y : S =>
      (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y)) := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    have hs : MeasurableSet (shell ((2 : ℝ) ^ n * R₀)) :=
      (measurableSet_le measurable_const hb.measurable).inter
        (measurableSet_lt hb.measurable measurable_const)
    exact (((ENNReal.measurable_ofReal.comp (W_slice_measurable t x)).indicator hs).comp
      (measurable_const.add measurable_subtype_coe)).aemeasurable
  have hsum := dyadic_tail ha hR₀pos
  have hterm (n : ℕ) : 0 ≤ C * K t * ((2 : ℝ) ^ n * R₀) ^ (-(1 + δ)) := by positivity
  calc ∫⁻ y : S, fastPart t x r (p + y)
      ≤ ∫⁻ y : S, ∑' n : ℕ,
          (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) :=
        lintegral_mono fun y => hpt _
    _ = ∑' n : ℕ, ∫⁻ y : S,
          (shell ((2 : ℝ) ^ n * R₀)).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) :=
        lintegral_tsum hmeas
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * K t * ((2 : ℝ) ^ n * R₀) ^ (-(1 + δ))) :=
        CompleteLattice.summable.tsum_le_tsum (fun n => hplane t ht ht1 x p _
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR₀1) S hS) CompleteLattice.summable
    _ = ENNReal.ofReal (C * K t * (R₀ ^ (-(1 + δ)) / (1 - (2 : ℝ) ^ (-(1 + δ))))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hterm ((hsum.mul_left (C * K t)).summable),
          (hsum.mul_left (C * K t)).tsum_eq]
    _ ≤ ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(1 + δ))) * K t * r ^ (-(1 + δ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : R₀ ^ (-(1 + δ)) ≤ r ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (by linarith)
        rw [show C / (1 - (2 : ℝ) ^ (-(1 + δ))) * K t * r ^ (-(1 + δ)) =
          C * K t * (r ^ (-(1 + δ)) / (1 - (2 : ℝ) ^ (-(1 + δ)))) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hq.le) (by positivity)

private theorem gain_arith {V : ℝ} (hV : 0 < V) :
    (V / Real.sqrt 2) ^ (-(1 + δ)) / V ^ 2 = Real.sqrt 2 ^ (1 + δ) * V ^ (-(3 + δ)) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [show -(3 + δ) = -(1 + δ) - 2 by ring, Real.rpow_sub hV, Real.rpow_two,
    Real.div_rpow hV.le hs.le, Real.rpow_neg hs.le]
  have h1 : 0 < Real.sqrt 2 ^ (1 + δ) := by positivity
  field_simp

private theorem div_sqrt_le {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)) X

/-- `eq:gain` (2.6): the gain of the weight is bounded by `K² P`. -/
theorem gain_estimate : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v : Vel,
    ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (C * K t ^ 2 * P v) := by
  obtain ⟨C1, hC1, hfast⟩ := plane_fast
  obtain ⟨C2, hC2, hpot⟩ := potential_estimate
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨2 * (C1 * Real.sqrt 2 ^ (1 + δ) / Real.pi * C2), by positivity, ?_⟩
  intro t ht ht1 x v
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  set V := bracket v with hVdef
  have hV : 0 < V := by rw [hVdef]; unfold bracket; positivity
  have hK := K_nonneg t
  set c := C1 * K t * (V / Real.sqrt 2) ^ (-(1 + δ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hinner (z : Vel) (hz : z ≠ 0) :
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPair t x (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal c := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (W t x (v + z)) *
            ENNReal.ofReal (1 / ‖z‖) * fastPart t x (V / Real.sqrt 2) (v + y) := by
          refine lintegral_mono fun y => ?_
          have hy : ⟪z, (y : Vel)⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
          have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          refine (div_sqrt_le hz0 hsq).trans ?_
          unfold fastPair
          by_cases hle : bracket (v + z) ≤ bracket (v + (y : Vel))
          · rw [ite_eq_left hle]
            have hf : V / Real.sqrt 2 ≤ bracket (v + (y : Vel)) := bracket_fast v z y hy hle
            unfold fastPart
            rw [indicator_of_mem (show v + (y : Vel) ∈ {u : Vel | V / Real.sqrt 2 ≤ bracket u} from hf)]
            rw [mul_right_comm]
          · rw [ite_eq_right hle, zero_mul]
            exact bot_le
      _ = ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) *
            ∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPart t x (V / Real.sqrt 2) (v + y) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right (hfast t ht ht1 x v _ (div_pos hV hs2) _
            (Submodule.finrank_orthogonal_span_singleton hz)) _
  have houter (z : Vel) :
      ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        (∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPair t x (v + z) (v + y) /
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
  calc _ ≤ 2 * ∫⁻ p, fastPair t x (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure :=
        gain_le_two_fast t x v
    _ = 2 * ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPair t x (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := by
        rw [carleman v (fastPair_measurable t x)]
    _ ≤ 2 * ∫⁻ z, ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) :=
        mul_le_mul_right (lintegral_mono houter) 2
    _ = 2 * (ENNReal.ofReal (c / Real.pi) * ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * K t / V ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right (hpot t ht ht1 x v) _) 2
    _ = ENNReal.ofReal (2 * (C1 * Real.sqrt 2 ^ (1 + δ) / Real.pi * C2) * K t ^ 2 * P v) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have h := gain_arith hV
        have h1 : 0 < Real.sqrt 2 ^ (1 + δ) := by positivity
        have h' : V ^ (-(3 + δ)) = (V / Real.sqrt 2) ^ (-(1 + δ)) / V ^ 2 / Real.sqrt 2 ^ (1 + δ) := by
          rw [h]; field_simp
        unfold P
        rw [← hVdef, h', hc]
        field_simp

end BoltzmannBlowup.Torus
