module

public import BoltzmannBlowup.Torus.Global.LocalCore
public import BoltzmannBlowup.Torus.Regularity.Signed
public import BoltzmannBlowup.Torus.Global.LocalBobylev

/-!
# The signed iteration of the local problem

The signed map `eq:signed` (2.9) of the rescaled local problem of
`Global.LocalCore` (datum `localSolDatum l f₀`, weight `localSolWeight t₀ l`)
preserves the signed ball of radius `2 l A ε` and halves weighted distances,
by the line estimates of the rescaled weight (§5.1, `sec:global`). The
rescaled solution `localSolScaled l f₀` is a fixed point, so the signed
iterates `localFourierIter l f₀ n` converge to it pointwise. Unscaled, the
iterates `localFourierUnscale t₀ l (localFourierIter l f₀ n)` are periodic,
bounded by `2 A ε W` and satisfy the unscaled signed equation
`F_{n+1}(t) = f₀(x - (t-t₀)v, v) + ∫_{t₀}^t Q(F_n,F_n)(s, x-(t-s)v, v) ds`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The rescaled signed map (2.9) with datum `localSolDatum l f₀` on the slab `[0,2]`. -/
def localFourierMap (l : ℝ) (f₀ : Vel → Vel → ℝ) (g : Gas) : Gas := fun σ y v =>
  if σ ∈ Icc (0 : ℝ) 2 then
    localSolDatum l f₀ (y - σ • v) v + ∫ s in Icc 0 σ, collisionRhs κ g s (flight σ s y v) v
  else 0

/-- The rescaled signed iterates from zero. -/
def localFourierIter (l : ℝ) (f₀ : Vel → Vel → ℝ) (n : ℕ) : Gas := picard (localFourierMap l f₀) n

/-- Unscaling `f(t,x,v) = l⁻¹ g((t-t₀)/l, x/l, v)`. -/
def localFourierUnscale (t₀ l : ℝ) (g : Gas) : Gas := fun t x v =>
  l⁻¹ * g ((t - t₀) / l) (l⁻¹ • x) v

/-- The local solution is the unscaled rescaled solution. -/
private theorem localFourier_localSolSol_eq (t₀ l : ℝ) (f₀ : Vel → Vel → ℝ) :
    localSolution t₀ l f₀ = localFourierUnscale t₀ l (localSolScaled l f₀) := rfl

/-- The collision operator of an unscaled gas. -/
private theorem localFourier_unscale_rhs (t₀ l : ℝ) (G : Gas) (t : ℝ) (x v : Vel) :
    collisionRhs κ (localFourierUnscale t₀ l G) t x v =
      l⁻¹ * l⁻¹ * collisionRhs κ G ((t - t₀) / l) (l⁻¹ • x) v := by
  have hg : gain κ (localFourierUnscale t₀ l G) (localFourierUnscale t₀ l G) t x v =
      l⁻¹ * l⁻¹ * gain κ G G ((t - t₀) / l) (l⁻¹ • x) v :=
    localSol_gain_smul _ _ _
  have hl : loss κ (localFourierUnscale t₀ l G) t x v =
      l⁻¹ * loss κ G ((t - t₀) / l) (l⁻¹ • x) v := by
    simp only [loss_kappa]
    exact integral_const_mul _ _
  unfold collisionRhs
  rw [hg, hl]
  simp only [localFourierUnscale]
  ring

/-- The time change in the integrated equation. -/
private theorem localFourier_integral_rescale {Φ : ℝ → ℝ} {t₀ l t : ℝ} (hl : 0 < l) (ht : t₀ ≤ t) :
    ∫ s in Icc t₀ t, Φ ((s - t₀) / l) = l * ∫ σ in Icc 0 ((t - t₀) / l), Φ σ := by
  have hσ : 0 ≤ (t - t₀) / l := div_nonneg (by linarith) hl.le
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le hσ]
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub Φ hl.ne', sub_self, smul_eq_mul]

private theorem localFourier_flight_add (t s : ℝ) (x v e : Vel) :
    flight t s (x + e) v = flight t s x v + e := by
  unfold flight; abel

/-- The signed map commutes with a translation in position which leaves the datum invariant. -/
private theorem localFourier_map_translate {l : ℝ} {f₀ : Vel → Vel → ℝ} {e : Vel}
    (ha : ∀ x v, localSolDatum l f₀ (x + e) v = localSolDatum l f₀ x v)
    {f : Gas} (hf : ∀ t x v, f t (x + e) v = f t x v) (t : ℝ) (x v : Vel) :
    localFourierMap l f₀ f t (x + e) v = localFourierMap l f₀ f t x v := by
  have hloss : ∀ s y w, loss κ f s (y + e) w = loss κ f s y w := fun s y w => by
    simp only [loss, hf]
  have hgain : ∀ s y w, gain κ f f s (y + e) w = gain κ f f s y w := fun s y w => by
    simp only [gain, gainTerm, hf]
  have hrhs : ∀ s y w, collisionRhs κ f s (y + e) w = collisionRhs κ f s y w := fun s y w => by
    simp only [collisionRhs, hgain, hloss, hf]
  have hx : x + e - t • v = (x - t • v) + e := by abel
  simp only [localFourierMap, localFourier_flight_add, hrhs, hx, ha]

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- The signed map preserves joint Borel measurability. -/
private theorem localFourier_map_measurable (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {f : Gas} (hf : BorelGas f) :
    BorelGas (localFourierMap l f₀ f) := by
  have hm := (collisionRhs_measurable hf).comp
    (show Measurable (fun z : (ℝ × Vel × Vel) × ℝ =>
      (z.2, flight z.1.1 z.2 z.1.2.1 z.1.2.2, z.1.2.2)) by unfold flight; fun_prop)
  have hj := measurable_interval_integral hm
    (show Measurable (fun _ : ℝ × Vel × Vel => (0 : ℝ)) from measurable_const) measurable_fst
  have hd : Measurable (fun z : ℝ × Vel × Vel => localSolDatum l f₀ (z.2.1 - z.1 • z.2.2) z.2.2) :=
    (hs.localSolDatum_continuous.comp (show Continuous (fun z : ℝ × Vel × Vel =>
      (z.2.1 - z.1 • z.2.2, z.2.2)) by fun_prop)).measurable
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) (hd.add hj) measurable_const

/-- The transported rescaled datum is bounded by the rescaled weight. -/
private theorem localFourier_datum_le (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (σ : ℝ) (y v : Vel) :
    |localSolDatum l f₀ (y - σ • v) v| ≤ (l * A * d) * localSolWeight t₀ l σ y v := by
  obtain ⟨h0, h1⟩ := hs.localSolDatum_bound (y - σ • v) v
  rw [abs_of_nonneg h0]
  have ht := hs.lineWeight.transported σ 0 y v
  simp only [flight, sub_zero] at ht
  rwa [ht] at h1

private theorem localFourier_small (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    16 * (l * A * d) * (Cd + Cg) ≤ 1 / 2 := by
  have h := hs.small
  have := hs.amp_pos
  have := hs.hCd
  have := hs.hCg
  nlinarith

/-- The signed map preserves the signed ball of radius `2 l A ε`. -/
private theorem localFourier_map_ball (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (f : Gas)
    (hf : SBall (localSolWeight t₀ l) (2 * (l * A * d)) f) :
    SBall (localSolWeight t₀ l) (2 * (l * A * d)) (localFourierMap l f₀ f) := by
  refine ⟨hs.localFourier_map_measurable hf.1, fun t x v => ?_⟩
  have hω := hs.lineWeight
  have hw := (hω.pos t x v).le
  have ha := hs.amp_pos
  have hR : 0 ≤ 2 * (l * A * d) := by positivity
  have hCd := hs.hCd
  have hCg := hs.hCg
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp only [localFourierMap, ht, ↓reduceIte]
    have h1 := hs.localFourier_datum_le t x v
    have h2 := hf.integral_le hω (by positivity) (by positivity) hR ht x v
    have hP := (hω.majorant t x v)
    have hsm := hs.localFourier_small
    have h3 : 2 * (2 * (l * A * d)) * (2 * (l * A * d)) * (2 * Cg * P v + 2 * Cd * localSolWeight t₀ l t x v)
        ≤ (l * A * d) * localSolWeight t₀ l t x v := by
      calc 2 * (2 * (l * A * d)) * (2 * (l * A * d)) *
            (2 * Cg * P v + 2 * Cd * localSolWeight t₀ l t x v)
          ≤ 2 * (2 * (l * A * d)) * (2 * (l * A * d)) *
            (2 * Cg * localSolWeight t₀ l t x v + 2 * Cd * localSolWeight t₀ l t x v) := by
            gcongr; exact hP.2
        _ = (l * A * d) * (16 * (l * A * d) * (Cd + Cg)) * localSolWeight t₀ l t x v := by ring
        _ ≤ (l * A * d) * (1 / 2) * localSolWeight t₀ l t x v := by gcongr
        _ ≤ (l * A * d) * localSolWeight t₀ l t x v := by nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  · simp only [localFourierMap, ht, ↓reduceIte, abs_zero]
    positivity

/-- The signed map halves weighted gaps in the ball of radius `2 l A ε`. -/
private theorem localFourier_map_contract (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (f g : Gas)
    (hf : SBall (localSolWeight t₀ l) (2 * (l * A * d)) f)
    (hg : SBall (localSolWeight t₀ l) (2 * (l * A * d)) g) (D : ℝ) (hD : 0 ≤ D)
    (hgap : WGap (localSolWeight t₀ l) D f g) :
    WGap (localSolWeight t₀ l) (D / 2) (localFourierMap l f₀ f) (localFourierMap l f₀ g) := by
  intro t x v
  have hω := hs.lineWeight
  have hw := (hω.pos t x v).le
  have ha := hs.amp_pos
  have hR : 0 ≤ 2 * (l * A * d) := by positivity
  have hCd := hs.hCd
  have hCg := hs.hCg
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp only [localFourierMap, ht, ↓reduceIte, add_sub_add_left_eq_sub]
    have h2 := hf.integral_diff hω (by positivity) (by positivity) hg hR hgap hD ht x v
    have hP := hω.majorant t x v
    have hsm := hs.localFourier_small
    refine h2.trans ?_
    calc 2 * (2 * (l * A * d)) * D * (2 * Cg * P v + 2 * Cd * localSolWeight t₀ l t x v)
        ≤ 2 * (2 * (l * A * d)) * D *
          (2 * Cg * localSolWeight t₀ l t x v + 2 * Cd * localSolWeight t₀ l t x v) := by
          gcongr; exact hP.2
      _ = D * (16 * (l * A * d) * (Cd + Cg)) / 2 * localSolWeight t₀ l t x v := by ring
      _ ≤ D * (1 / 2) / 2 * localSolWeight t₀ l t x v := by gcongr
      _ ≤ D / 2 * localSolWeight t₀ l t x v := by nlinarith
  · simp only [localFourierMap, ht, ↓reduceIte, sub_zero, abs_zero]
    positivity

/-- Every signed iterate lies in the signed ball of radius `2 l A ε`. -/
theorem localFourier_iter_ball (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    SBall (localSolWeight t₀ l) (2 * (l * A * d)) (localFourierIter l f₀ n) := by
  induction n with
  | zero => exact SBall.zero hs.lineWeight.pos (by have := hs.amp_pos; positivity)
  | succ n ih => exact hs.localFourier_map_ball _ ih

/-- The rescaled solution is a fixed point of the signed map. -/
private theorem localFourier_scaled_fixed (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    localFourierMap l f₀ (localSolScaled l f₀) = localSolScaled l f₀ := by
  obtain ⟨-, hfix, -, -⟩ := hs.scaled_spec
  funext t x v
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · simp only [localFourierMap, ht, ↓reduceIte]
    have h := hs.scaled_line (x - t • v) v t ht
    have hx : x - t • v + t • v = x := sub_add_cancel x (t • v)
    simp only [hx] at h
    rw [h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [flight]
    congr 2
    rw [sub_smul]; abel
  · simp only [localFourierMap, ht, ↓reduceIte]
    rw [← hfix, slabMap_out _ _ ht]

/-- The rescaled solution lies in the signed ball of radius `2 l A ε`. -/
theorem localFourier_scaled_sball (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    SBall (localSolWeight t₀ l) (2 * (l * A * d)) (localSolScaled l f₀) := by
  obtain ⟨hb, hfix, -, hbd⟩ := hs.scaled_spec
  refine ⟨hb, fun t x v => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · rw [abs_of_nonneg (hbd t ht x v).1]; exact (hbd t ht x v).2.1
  · rw [← hfix, slabMap_out _ _ ht, abs_zero]
    exact mul_nonneg (by have := hs.amp_pos; positivity) (hs.lineWeight.pos t x v).le

/-- The signed iterates approach the rescaled solution geometrically. -/
private theorem localFourier_iter_gap (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    WGap (localSolWeight t₀ l) (2 * (l * A * d) * (1 / 2) ^ n) (localFourierIter l f₀ n) (localSolScaled l f₀) := by
  have ha := hs.amp_pos
  induction n with
  | zero =>
    intro t x v
    simp only [localFourierIter, picard, zero_sub, abs_neg, pow_zero, mul_one]
    exact (hs.localFourier_scaled_sball).2 t x v
  | succ n ih =>
    have h := hs.localFourier_map_contract _ _ (hs.localFourier_iter_ball n) hs.localFourier_scaled_sball _
      (by positivity) ih
    rw [hs.localFourier_scaled_fixed] at h
    rw [show 2 * (l * A * d) * (1 / 2 : ℝ) ^ (n + 1) = 2 * (l * A * d) * (1 / 2) ^ n / 2 by ring]
    exact h

/-- The signed iterates converge pointwise to the rescaled solution. -/
private theorem localFourier_iter_tendsto (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (t : ℝ) (x v : Vel) :
    Tendsto (fun n => localFourierIter l f₀ n t x v) atTop (𝓝 (localSolScaled l f₀ t x v)) := by
  have hz : Tendsto (fun n : ℕ => 2 * (l * A * d) * (1 / 2 : ℝ) ^ n * localSolWeight t₀ l t x v)
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * (l * A * d))).mul_const (localSolWeight t₀ l t x v)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) hz)
  rw [Real.norm_eq_abs]
  exact hs.localFourier_iter_gap n t x v

/-- The signed iterates are periodic under the rescaled lattice. -/
private theorem localFourier_iter_periodic (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (k : Lattice) (n : ℕ) :
    ∀ t x v, localFourierIter l f₀ n t (x + l⁻¹ • lat k) v = localFourierIter l f₀ n t x v := by
  have hae : ∀ x v, localSolDatum l f₀ (x + l⁻¹ • lat k) v = localSolDatum l f₀ x v := fun x v => by
    simp only [localSolDatum, smul_add, smul_inv_smul₀ hs.hl.ne', hs.data.periodic]
  induction n with
  | zero => intro t x v; rfl
  | succ n ih => exact localFourier_map_translate hae ih

/-! ### The unscaled iterates -/

/-- The unscaled signed iterates are jointly measurable. -/
theorem localFourier_unscale_borel (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    BorelGas (localFourierUnscale t₀ l (localFourierIter l f₀ n)) := by
  have hb := (hs.localFourier_iter_ball n).1
  unfold BorelGas localFourierUnscale
  exact measurable_const.mul (hb.comp (f := fun z : ℝ × Vel × Vel =>
    ((z.1 - t₀) / l, l⁻¹ • z.2.1, z.2.2)) (by fun_prop))

/-- The unscaled signed iterates are periodic. -/
theorem localFourier_unscale_periodic (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    Periodic (localFourierUnscale t₀ l (localFourierIter l f₀ n)) := by
  intro t x v k
  simp only [localFourierUnscale, smul_add]
  rw [hs.localFourier_iter_periodic k n]

/-- An unscaled gas bounded in the rescaled weight is bounded by `W`. -/
theorem localFourier_unscale_bound (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {G : Gas}
    (hG : SBall (localSolWeight t₀ l) (2 * (l * A * d)) G) (t : ℝ) (x v : Vel) :
    |localFourierUnscale t₀ l G t x v| ≤ 2 * A * d * W t x v := by
  have hl := hs.hl
  have hli : 0 < l⁻¹ := inv_pos.mpr hl
  have h := hG.2 ((t - t₀) / l) (l⁻¹ • x) v
  simp only [localFourierUnscale, abs_mul, abs_of_pos hli]
  have h' := mul_le_mul_of_nonneg_left h hli.le
  refine h'.trans_eq ?_
  have ht : t₀ + l * ((t - t₀) / l) = t := by field_simp; ring
  simp only [localSolWeight, ht, smul_inv_smul₀ hl.ne']
  field_simp

/-- The unscaled iterates converge pointwise to the local solution. -/
theorem localFourier_unscale_tendsto (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (t : ℝ) (x v : Vel) :
    Tendsto (fun n => localFourierUnscale t₀ l (localFourierIter l f₀ n) t x v) atTop
      (𝓝 (localSolution t₀ l f₀ t x v)) :=
  (hs.localFourier_iter_tendsto _ _ _).const_mul _

/-- The unscaled signed equation for the iterates. -/
theorem localFourier_unscale_succ (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + 2 * l)) (x v : Vel) :
    localFourierUnscale t₀ l (localFourierIter l f₀ (n + 1)) t x v =
      f₀ (x - (t - t₀) • v) v + localFourierSource t₀ (localFourierUnscale t₀ l (localFourierIter l f₀ n)) t x v := by
  have hl := hs.hl
  set σ := (t - t₀) / l with hσ
  have hmem : σ ∈ Icc (0 : ℝ) 2 :=
    ⟨div_nonneg (by linarith [ht.1]) hl.le, (div_le_iff₀ hl).mpr (by linarith [ht.2])⟩
  have hpos (s : ℝ) : l⁻¹ • flight t s x v = flight σ ((s - t₀) / l) (l⁻¹ • x) v := by
    simp only [flight, smul_sub, smul_smul, hσ]
    congr 2
    field_simp
    ring
  have hI : localFourierSource t₀ (localFourierUnscale t₀ l (localFourierIter l f₀ n)) t x v =
      l⁻¹ * l⁻¹ * (l * ∫ s in Icc 0 σ,
        collisionRhs κ (localFourierIter l f₀ n) s (flight σ s (l⁻¹ • x) v) v) := by
    unfold localFourierSource
    simp_rw [localFourier_unscale_rhs, hpos]
    rw [integral_const_mul, localFourier_integral_rescale (Φ := fun s =>
      collisionRhs κ (localFourierIter l f₀ n) s (flight σ s (l⁻¹ • x) v) v) hl ht.1]
  rw [hI]
  have hx : l • (l⁻¹ • x - σ • v) = x - (t - t₀) • v := by
    rw [smul_sub, smul_inv_smul₀ hl.ne', smul_smul, hσ, mul_div_cancel₀ _ hl.ne']
  simp only [localFourierUnscale, localFourierIter, picard]
  rw [← hσ]
  simp only [localFourierMap, hmem, ↓reduceIte, localSolDatum, hx]
  field_simp

end LocalSolSetup

end BoltzmannBlowup.Torus
