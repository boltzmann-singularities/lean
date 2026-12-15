module

public import BoltzmannBlowup.Torus.Regularity.JetNorm
public import BoltzmannBlowup.Torus.Construction.GainBound
public import BoltzmannBlowup.Torus.Regularity.GainDerivative

/-!
# The gain in the bilinear estimate (§3.2)

* `bilinEst_gain_sub`: for the constant kernel the gain is symmetric under the
  exchange of the outgoing velocities, so `Q⁺(f,f) - Q⁺(g,g) = Q⁺(f-g, f+g)`
  for slices bounded by multiples of `W`;
* `bilinEst_gain_bound`: the estimate `eq:dergain` (3.2) for `Q⁺(h,l)` in the
  per-order norms, from the uniform estimate for the truncations
  (`Torus/Regularity/GainDerivative.lean`) and the convergence of their derivatives
  (`Torus/Regularity/GainTruncated.lean`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The collision integral of a function of the outgoing velocities is
unchanged when the outgoing velocities are exchanged. -/
private theorem bilinEst_integral_collision_swap (v : Vel) (F : Vel → Vel → ℝ) :
    (∫ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫ p, F (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  rw [← hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.map, id, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]

/-- The gain integrand of two continuous slices bounded by `M W` is integrable
(`gain_estimate`). -/
private theorem bilinEst_gain_integrable {a b : Vel → ℝ} {M s : ℝ} {x : Vel} (hM : 0 ≤ M)
    (hs : s ∈ Icc (0 : ℝ) 2) (hs1 : s ≠ 1) (ha : Continuous a) (hb : Continuous b)
    (haW : ∀ u, |a u| ≤ M * W s x u) (hbW : ∀ u, |b u| ≤ M * W s x u) (v : Vel) :
    Integrable (fun p : CollisionSpace => a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val))
      collisionMeasure := by
  obtain ⟨C, hC, hg⟩ := gain_estimate
  have hV : Continuous (fun p : CollisionSpace => postV v p.1 p.2.val) := by
    unfold postV; fun_prop
  have hW : Continuous (fun p : CollisionSpace => postW v p.1 p.2.val) := by
    unfold postW; fun_prop
  refine ⟨((ha.comp hV).mul (hb.comp hW)).aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ p, ‖a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val)‖ₑ ∂collisionMeasure ≤
      ENNReal.ofReal (M * M) * ENNReal.ofReal (C * K s ^ 2 * P v) := by
    calc ∫⁻ p, ‖a (postV v p.1 p.2.val) * b (postW v p.1 p.2.val)‖ₑ ∂collisionMeasure
        ≤ ∫⁻ p, ENNReal.ofReal (M * M) * ENNReal.ofReal
            (W s x (postV v p.1 p.2.val) * W s x (postW v p.1 p.2.val)) ∂collisionMeasure := by
          refine lintegral_mono fun p => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), abs_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := W_pos s x (postV v p.1 p.2.val)
          calc |a (postV v p.1 p.2.val)| * |b (postW v p.1 p.2.val)|
              ≤ (M * W s x (postV v p.1 p.2.val)) * (M * W s x (postW v p.1 p.2.val)) :=
                mul_le_mul (haW _) (hbW _) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (M * M) * ∫⁻ p, ENNReal.ofReal
            (W s x (postV v p.1 p.2.val) * W s x (postW v p.1 p.2.val)) ∂collisionMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (hg s hs hs1 x v)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Bilinearity and symmetry of the constant-kernel gain:
`Q⁺(f,f) - Q⁺(g,g) = Q⁺(f - g, f + g)` for continuous slices bounded by `M W`. -/
theorem bilinEst_gain_sub {f g : Gas} {M s : ℝ} {x : Vel} (hM : 0 ≤ M) (hs : s ∈ Icc (0 : ℝ) 2)
    (hs1 : s ≠ 1) (hfc : Continuous (f s x)) (hgc : Continuous (g s x))
    (hfW : ∀ u, |f s x u| ≤ M * W s x u) (hgW : ∀ u, |g s x u| ≤ M * W s x u) (v : Vel) :
    gain κ f f s x v - gain κ g g s x v = gain κ (f - g) (f + g) s x v := by
  simp only [gain, gainTerm_kappa, Pi.sub_apply, Pi.add_apply]
  have Iaa := bilinEst_gain_integrable (v := v) hM hs hs1 hfc hfc hfW hfW
  have Ibb := bilinEst_gain_integrable (v := v) hM hs hs1 hgc hgc hgW hgW
  have Iab := bilinEst_gain_integrable (v := v) hM hs hs1 hfc hgc hfW hgW
  have Iba := bilinEst_gain_integrable (v := v) hM hs hs1 hgc hfc hgW hfW
  have e : ∀ p : CollisionSpace,
      (f s x (postV v p.1 p.2.val) - g s x (postV v p.1 p.2.val)) *
          (f s x (postW v p.1 p.2.val) + g s x (postW v p.1 p.2.val)) =
        (f s x (postV v p.1 p.2.val) * f s x (postW v p.1 p.2.val) -
            g s x (postV v p.1 p.2.val) * g s x (postW v p.1 p.2.val)) +
          (f s x (postV v p.1 p.2.val) * g s x (postW v p.1 p.2.val) -
            g s x (postV v p.1 p.2.val) * f s x (postW v p.1 p.2.val)) := fun p => by ring
  have hadd := integral_add (Iaa.sub Ibb) (Iab.sub Iba)
  simp only [Pi.sub_apply] at hadd
  rw [integral_congr_ae (Eventually.of_forall e), hadd, integral_sub Iaa Ibb, integral_sub Iab Iba]
  have hswap : (∫ p, g s x (postV v p.1 p.2.val) * f s x (postW v p.1 p.2.val)
      ∂collisionMeasure) =
      ∫ p, f s x (postV v p.1 p.2.val) * g s x (postW v p.1 p.2.val) ∂collisionMeasure := by
    rw [bilinEst_integral_collision_swap v (fun c d => g s x c * f s x d)]
    simp only [mul_comm]
  rw [hswap, sub_self, add_zero]

/-- The gain part of the bilinear estimate (3.2) (`eq:dergain`) in the
per-order norms: for phase-regular `h, l` with locally bounded jets, on
`[0,S]`, `N_k(Q⁺(h,l)) ≤ C_S ∑_{i+j≤k} N_i(h) N_j(l)` (with `P_* ≤ W_*`).
The gain is truncated smoothly in the relative velocity (`gainDerivTrunc`); the
truncations satisfy (3.2) uniformly (`gainDeriv_trunc_bound`: the near part
`|q| ≤ 16V` is `gainDeriv_near_bound`, the far part is Carleman's argument
`gainDeriv_distant_bound`), and their moving-frame derivatives converge to those of
the gain (`gainDeriv_deriv_tendsto`, by polarisation and `gainReg_core_cauchy`). -/
theorem bilinEst_gain_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ h l : Gas, PhaseRegular h →
    PhaseRegular l →
    (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm h t ≤ ENNReal.ofReal M) →
    (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm l t ≤ ENNReal.ofReal M) →
    ∀ s ∈ Icc 0 S, ∀ k ≤ 8,
      volterraNorm k (gain κ h l) s ≤
        ENNReal.ofReal C * volterraBil k (fun i => volterraNorm i h s) (fun j => volterraNorm j l s) := by
  intro S hS
  obtain ⟨C, hC, hb⟩ := gainDeriv_trunc_bound S hS
  refine ⟨C, hC, fun h l hh hl jh jl s hs k hk => ?_⟩
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_lt hs.2 hS⟩
  have hfin : ∀ g : Gas, (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) →
      jetNorm g s ≠ ⊤ := fun g jg => by
    obtain ⟨M, hM⟩ := jg S hS
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM s hs)
  have hfh := hfin h jh
  have hfl := hfin l jl
  set X : ℕ → ℝ≥0∞ := fun i => volterraNorm i h s with hX
  set Y : ℕ → ℝ≥0∞ := fun j => volterraNorm j l s with hY
  have hXf : ∀ i, X i ≠ ⊤ := fun i => ne_top_of_le_ne_top hfh (volterra_norm_le_jetNorm i h s)
  have hYf : ∀ i, Y i ≠ ⊤ := fun i => ne_top_of_le_ne_top hfl (volterra_norm_le_jetNorm i l s)
  have hbil : volterraBil k X Y ≠ ⊤ := by
    unfold volterraBil
    refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun i' _ => ?_
    split_ifs
    · exact ENNReal.mul_ne_top (hXf i) (hYf i')
    · exact ENNReal.zero_ne_top
  refine volterra_norm_le fun j hjk hj8 w => ?_
  set L := frameScale (D w.2)⁻¹
  -- the derivatives of the gain are the limits of the truncated ones
  have hT := gainDeriv_deriv_tendsto hh hl jh jl hsI hj8 w
  have hN : Tendsto (fun n => ‖(iteratedFDeriv ℝ j (movingFrame (gainDerivTrunc h l n) s) w).compContinuousLinearMap
      (fun _ => L)‖) atTop
      (𝓝 ‖(iteratedFDeriv ℝ j (movingFrame (gain κ h l) s) w).compContinuousLinearMap
        (fun _ => L)‖) := by
    have hc := ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
      (fun _ : Fin j => L)).continuous.tendsto _).comp hT
    simpa [Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMapL_apply] using hc.norm
  set Sd := ∑ i ∈ Finset.range (j + 1), (X i).toReal * (Y (j - i)).toReal
  have hle : ‖(iteratedFDeriv ℝ j (movingFrame (gain κ h l) s) w).compContinuousLinearMap
      (fun _ => L)‖ ≤ C * Pstar w.2 * Sd :=
    le_of_tendsto' hN fun n => hb h l hh hl s hs hfh hfl n j hj8 w
  -- the anti-diagonal is part of the bilinear sum
  have hSd : Sd ≤ (volterraBil k X Y).toReal := by
    have e : Sd = (∑ i ∈ Finset.range (j + 1), X i * Y (j - i)).toReal := by
      rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (hXf i) (hYf _)]
      simp only [ENNReal.toReal_mul, Sd]
    rw [e]
    exact ENNReal.toReal_mono hbil (bilinEst_diag_le_bil hjk X Y)
  have hS0 : 0 ≤ Sd := Finset.sum_nonneg fun i _ => by positivity
  have hPW : Pstar w.2 ≤ Wstar s (w.1 - τ s • w.2) w.2 :=
    le_add_of_nonneg_left (H_pos _ _ _).le
  have hWpos := Wstar_pos s (w.1 - τ s • w.2) w.2
  have hterm : volterraTerm j (gain κ h l) s w ≤ C * (volterraBil k X Y).toReal := by
    unfold volterraTerm
    rw [div_le_iff₀ hWpos]
    refine hle.trans ?_
    calc C * Pstar w.2 * Sd ≤ C * Wstar s (w.1 - τ s • w.2) w.2 * (volterraBil k X Y).toReal :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPW hC) hSd hS0 (by positivity)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hterm).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hbil]

end BoltzmannBlowup.Torus
