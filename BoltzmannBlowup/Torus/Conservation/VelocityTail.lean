module

public import BoltzmannBlowup.Torus.Construction.Slab

/-!
# Uniform velocity tails of the weight

The tail bounds at the end of §2.3 (`sec:core`). Away from `t = 1` the
velocity tails of the density of `W` and of the gain of `W` are small
uniformly in position and velocity. The density tail follows from the plane
estimate `eq:plane` (2.4) in orthogonal coordinates `w = s e + p`, using that
the bracket of `w` dominates `|s|`. The gain tail repeats the proof of
`eq:gain` (2.6) with the threshold `V/√2` replaced by the truncation level.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- Orthogonal coordinates `x = t e + p` along the unit axis `e = y/|y|`. -/
private theorem frame_lintegral {y : Vel} (hy : y ≠ 0) {f : Vel → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Vel, f x) =
      ∫⁻ t : ℝ, ∫⁻ p : (Submodule.span ℝ {y})ᗮ, f (t • (‖y‖⁻¹ • y) + (p : Vel)) := by
  let K := Submodule.span ℝ {y}
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  have hK : (ℝ ∙ (‖y‖⁻¹ • y)) = K :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero ha.ne')) y
  let l : ℝ ≃ₗᵢ[ℝ] K :=
    (LinearIsometryEquiv.toSpanUnitSingleton _ he).trans (LinearIsometryEquiv.ofEq _ _ hK)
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

/-- The one-dimensional profile `max(1,|u|)^{-(1+δ)}`. -/
private def lineProfile (u : ℝ) : ℝ := max 1 |u| ^ (-(1 + δ))

private theorem lineProfile_integrable : Integrable lineProfile := by
  have hi : Integrable (fun u : ℝ => (1 + ‖u‖ ^ 2) ^ (-(1 + δ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [δ])
  refine (hi.const_mul (2 ^ ((1 + δ) / 2))).mono' ?_ (Eventually.of_forall fun u => ?_)
  · unfold lineProfile
    exact (by fun_prop : Continuous fun u : ℝ => max 1 |u|).measurable.pow_const _
      |>.aestronglyMeasurable
  · have hm : 0 < max 1 |u| := lt_of_lt_of_le one_pos (le_max_left _ _)
    unfold lineProfile
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + ‖u‖ ^ 2) / 2 ≤ max 1 |u| ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      have := le_max_left 1 |u|
      have := le_max_right 1 |u|
      nlinarith [sq_abs u, abs_nonneg u]
    have h2 : max 1 |u| ^ (-(1 + δ)) = (max 1 |u| ^ 2) ^ (-(1 + δ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; ring_nf
    rw [h2]
    calc (max 1 |u| ^ 2) ^ (-(1 + δ) / 2) ≤ ((1 + ‖u‖ ^ 2) / 2) ^ (-(1 + δ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num [δ])
      _ = 2 ^ ((1 + δ) / 2) * (1 + ‖u‖ ^ 2) ^ (-(1 + δ) / 2) := by
          rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, mul_comm,
            ← Real.rpow_neg (by norm_num)]
          ring_nf

/-- The integral of the one-dimensional profile. -/
private def lineMass : ℝ := ∫ u, lineProfile u

private theorem lintegral_lineProfile_scaled {r : ℝ} (hr : 0 < r) :
    ∫⁻ s : ℝ, ENNReal.ofReal (max r |s| ^ (-(1 + δ))) = ENNReal.ofReal (lineMass * r ^ (-δ)) := by
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (lineProfile u) := by
    unfold lineProfile
    exact ENNReal.measurable_ofReal.comp
      ((by fun_prop : Continuous fun u : ℝ => max 1 |u|).measurable.pow_const _)
  have hpt (s : ℝ) : ENNReal.ofReal (max r |s| ^ (-(1 + δ))) =
      ENNReal.ofReal (r ^ (-(1 + δ))) * ENNReal.ofReal (lineProfile (r⁻¹ * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold lineProfile
    have : max r |s| = r * max 1 |r⁻¹ * s| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr), mul_max_of_nonneg _ _ hr.le, mul_one,
        ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [this, Real.mul_rpow hr.le (by positivity)]
  have hmap := lintegral_map hm (measurable_const_mul r⁻¹) (μ := volume)
  rw [Real.map_volume_mul_left (inv_ne_zero hr.ne'), lintegral_smul_measure, inv_inv,
    abs_of_pos hr] at hmap
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hmap,
    ← ofReal_integral_eq_lintegral_ofReal lineProfile_integrable
      (Eventually.of_forall fun u => by unfold lineProfile; positivity),
    smul_eq_mul, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold lineMass
  rw [show -δ = 1 + -(1 + δ) by ring, Real.rpow_add hr, Real.rpow_one]
  ring

/-- Uniform density tail: the mass of `W` above the bracket level `r` is `O(K r^{-δ})`. -/
theorem density_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x : Vel) (r : ℝ),
    0 < r → ∫⁻ w, fastPart t x r w ≤ ENNReal.ofReal (C * K t * r ^ (-δ)) := by
  obtain ⟨C, hC, hfast⟩ := plane_fast
  have hM : 0 ≤ lineMass := integral_nonneg fun u => by unfold lineProfile; positivity
  refine ⟨C * lineMass, by positivity, ?_⟩
  intro t ht h1 x r hr
  have _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  set e : Vel := EuclideanSpace.single 0 1 with he
  have hne : ‖e‖ = 1 := by simp [he]
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at hne; exact zero_ne_one hne
  have hee : ‖e‖⁻¹ • e = e := by rw [hne, inv_one, one_smul]
  have hS : Module.finrank ℝ (Submodule.span ℝ {e})ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton he0
  have hmeas : Measurable (fastPart t x r) := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    exact (ENNReal.measurable_ofReal.comp (W_slice_measurable t x)).indicator
      (measurableSet_le measurable_const hb.measurable)
  rw [frame_lintegral he0 hmeas]
  simp_rw [hee]
  have hK := K_nonneg t
  calc ∫⁻ s : ℝ, ∫⁻ p : (Submodule.span ℝ {e})ᗮ, fastPart t x r (s • e + (p : Vel))
      ≤ ∫⁻ s : ℝ, ENNReal.ofReal (C * K t) * ENNReal.ofReal (max r |s| ^ (-(1 + δ))) := by
        refine lintegral_mono fun s => ?_
        have hpos : 0 < max r |s| := lt_of_lt_of_le hr (le_max_left _ _)
        calc ∫⁻ p : (Submodule.span ℝ {e})ᗮ, fastPart t x r (s • e + (p : Vel))
            ≤ ∫⁻ p : (Submodule.span ℝ {e})ᗮ, fastPart t x (max r |s|) (s • e + (p : Vel)) := by
              refine lintegral_mono fun p => ?_
              have h12 : |s| ≤ bracket (s • e + (p : Vel)) := by
                have hin : ⟪s • e + (p : Vel), e⟫ = s := by
                  have hp : ⟪(p : Vel), e⟫ = 0 :=
                    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2
                  rw [inner_add_left, hp, inner_smul_left, real_inner_self_eq_norm_sq, hne]
                  simp
                have h1 : |s| ≤ ‖s • e + (p : Vel)‖ := by
                  have := abs_real_inner_le_norm (s • e + (p : Vel)) e
                  rwa [hin, hne, mul_one] at this
                exact h1.trans (Real.le_sqrt_of_sq_le (by linarith))
              unfold fastPart
              by_cases hw : max r |s| ≤ bracket (s • e + (p : Vel))
              · rw [indicator_of_mem (show s • e + (p : Vel) ∈ {u : Vel | max r |s| ≤ bracket u}
                  from hw), indicator_of_mem (show s • e + (p : Vel) ∈ {u : Vel | r ≤ bracket u}
                  from (le_max_left _ _).trans hw)]
              · have hr' : s • e + (p : Vel) ∉ {u : Vel | r ≤ bracket u} := fun h =>
                  hw (max_le h h12)
                rw [indicator_of_notMem hr']
                exact bot_le
          _ ≤ ENNReal.ofReal (C * K t * max r |s| ^ (-(1 + δ))) :=
              hfast t ht h1 x (s • e) _ hpos _ hS
          _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (C * K t) * ENNReal.ofReal (lineMass * r ^ (-δ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lineProfile_scaled hr]
    _ = ENNReal.ofReal (C * lineMass * K t * r ^ (-δ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Pairs of outgoing velocities whose second velocity is the faster and above `r`. -/
def tailPair (t : ℝ) (x : Vel) (r : ℝ) (a b : Vel) : ℝ≥0∞ :=
  if bracket a ≤ bracket b ∧ r ≤ bracket b then
    ENNReal.ofReal (W t x a) * ENNReal.ofReal (W t x b) else 0

/-- The product of the weights where the faster velocity is above `r`. -/
def tailProd (t : ℝ) (x : Vel) (r : ℝ) (a b : Vel) : ℝ≥0∞ :=
  if r ≤ max (bracket a) (bracket b) then
    ENNReal.ofReal (W t x a) * ENNReal.ofReal (W t x b) else 0

private theorem tailPair_measurable_comp {α : Type*} [MeasurableSpace α] (t : ℝ) (x : Vel)
    (r : ℝ) {f g : α → Vel} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => tailPair t x r (f p) (g p)) := by
  have hW := W_slice_measurable t x
  have hb : Continuous bracket := by unfold bracket; fun_prop
  unfold tailPair
  refine Measurable.ite ((measurableSet_le (hb.measurable.comp hf)
    (hb.measurable.comp hg)).inter (measurableSet_le measurable_const
      (hb.measurable.comp hg))) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (hW.comp hf)).mul
    (ENNReal.measurable_ofReal.comp (hW.comp hg))

private theorem tailProd_le (t : ℝ) (x : Vel) (r : ℝ) (a b : Vel) :
    tailProd t x r a b ≤ tailPair t x r a b + tailPair t x r b a := by
  unfold tailProd tailPair
  by_cases h : r ≤ max (bracket a) (bracket b)
  · rw [ite_eq_left h]
    rcases le_total (bracket a) (bracket b) with hab | hab
    · rw [ite_eq_left (show bracket a ≤ bracket b ∧ r ≤ bracket b from
        ⟨hab, by rwa [max_eq_right hab] at h⟩)]
      exact le_self_add
    · rw [ite_eq_left (show bracket b ≤ bracket a ∧ r ≤ bracket a from
        ⟨hab, by rwa [max_eq_left hab] at h⟩)]
      exact (le_of_eq (mul_comm _ _)).trans le_add_self
  · rw [ite_eq_right h]
    exact bot_le

private theorem div_sqrt_le' {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)) X

/-- Uniform gain tail: the gain of `W` restricted to collisions whose faster outgoing
velocity has bracket at least `r` is `O(K² r^{-1-δ})`. -/
theorem gain_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x v : Vel) (r : ℝ),
    0 < r → ∫⁻ p, tailProd t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
      ENNReal.ofReal (C * K t ^ 2 * r ^ (-(1 + δ))) := by
  obtain ⟨C1, hC1, hfast⟩ := plane_fast
  obtain ⟨C2, hC2, hpot⟩ := potential_estimate
  refine ⟨2 * (C1 / Real.pi * C2), by positivity, ?_⟩
  intro t ht ht1 x v r hr
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  have hV1 : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hK := K_nonneg t
  set c := C1 * K t * r ^ (-(1 + δ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hm : Measurable (Function.uncurry (tailPair t x r)) :=
    tailPair_measurable_comp t x r measurable_fst measurable_snd
  have hinner (z : Vel) (hz : z ≠ 0) :
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, tailPair t x r (v + z) (v + y) /
          ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
        ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal c := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc _ ≤ ∫⁻ y : (Submodule.span ℝ {z})ᗮ, ENNReal.ofReal (W t x (v + z)) *
            ENNReal.ofReal (1 / ‖z‖) * fastPart t x r (v + y) := by
          refine lintegral_mono fun y => ?_
          have hsq : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          refine (div_sqrt_le' hz0 hsq).trans ?_
          unfold tailPair
          by_cases hle : bracket (v + z) ≤ bracket (v + (y : Vel)) ∧ r ≤ bracket (v + (y : Vel))
          · rw [ite_eq_left hle]
            unfold fastPart
            rw [indicator_of_mem (show v + (y : Vel) ∈ {u : Vel | r ≤ bracket u} from hle.2)]
            rw [mul_right_comm]
          · rw [ite_eq_right hle, zero_mul]
            exact bot_le
      _ = ENNReal.ofReal (W t x (v + z)) * ENNReal.ofReal (1 / ‖z‖) *
            ∫⁻ y : (Submodule.span ℝ {z})ᗮ, fastPart t x r (v + y) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right (hfast t ht ht1 x v _ hr _
            (Submodule.finrank_orthogonal_span_singleton hz)) _
  have houter (z : Vel) :
      ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
        (∫⁻ y : (Submodule.span ℝ {z})ᗮ, tailPair t x r (v + z) (v + y) /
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
  have hV : Measurable (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW' : Measurable (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  have hm2 : Measurable (fun p : CollisionSpace =>
      tailPair t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val)) :=
    tailPair_measurable_comp t x r hV hW'
  calc _ ≤ ∫⁻ p, tailPair t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val) +
          tailPair t x r (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure :=
        lintegral_mono fun p => tailProd_le t x r _ _
    _ = 2 * ∫⁻ p, tailPair t x r (postV v p.1 p.2.val) (postW v p.1 p.2.val)
          ∂collisionMeasure := by
        have hs := lintegral_collision_swap v (fun a b => tailPair t x r b a)
        rw [lintegral_add_left hm2, ← hs, two_mul]
    _ = 2 * ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, tailPair t x r (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := by
        rw [carleman v hm]
    _ ≤ 2 * ∫⁻ z, ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) :=
        mul_le_mul_right (lintegral_mono houter) 2
    _ = 2 * (ENNReal.ofReal (c / Real.pi) * ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * K t / bracket v ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right (hpot t ht ht1 x v) _) 2
    _ ≤ 2 * (ENNReal.ofReal (c / Real.pi) * ENNReal.ofReal (C2 * K t)) := by
        gcongr
        exact div_le_self (by positivity) (one_le_pow₀ hV1)
    _ = ENNReal.ofReal (2 * (C1 / Real.pi * C2) * K t ^ 2 * r ^ (-(1 + δ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [hc]
        ring

end BoltzmannBlowup.Torus
