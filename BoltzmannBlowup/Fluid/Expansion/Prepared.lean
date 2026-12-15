module

public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# Smooth positive preparation in phase space

We check the uniform bounds on all derivatives at time zero in §2
(`sec:regular`, `eq:background`). The quadratic preparation is a continuous
Schwartz-valued polynomial of degree two in the thermal amplitude. This
gives all the required bounds simultaneously. The main declarations are
`datum_schwartz` and `datum_prepared`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

private theorem pullback_decay (F : SchwartzMap Vel ℝ) (L : Phase →L[ℝ] Vel)
    (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      (1 + ‖L z‖) ^ m * ‖iteratedFDeriv ℝ n (F ∘ L) z‖ ≤ C := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, n))
    (k := m) (n := n) le_rfl le_rfl F
  let A := 2 ^ m * ((Finset.Iic (m,n)).sup (schwartzSeminormFamily ℝ Vel ℝ)) F
  refine ⟨max 0 (A * ∏ _ : Fin n, ‖L‖), le_max_left 0 _, fun z =>
    le_trans ?_ (le_max_right _ _)⟩
  rw [L.iteratedFDeriv_comp_right F.hasTemperateGrowth.1 z (by simp)]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h (L z)) (by positivity)

private theorem tensor_decay (F G : SchwartzMap Vel ℝ) (m n : ℕ) :
    ∃ C : ℝ, ∀ z : Phase, ‖z‖ ^ m *
      ‖iteratedFDeriv ℝ n (fun z : Phase => F z.1 * G z.2) z‖ ≤ C := by
  let L := ContinuousLinearMap.fst ℝ Vel Vel
  let R := ContinuousLinearMap.snd ℝ Vel Vel
  choose A hA ha using fun i => pullback_decay F L m i
  choose B hB hb using fun i => pullback_decay G R m (n - i)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A i * B i), fun z => ?_⟩
  have hf := F.hasTemperateGrowth.1.comp L.contDiff
  have hg := G.hasTemperateGrowth.1.comp R.contDiff
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hf hg z (by simp : (n : ℕ∞ω) ≤ ∞)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hz : ‖z‖ ≤ (1 + ‖L z‖) * (1 + ‖R z‖) := by
    change ‖z‖ ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖)
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have hp := pow_le_pow_left₀ (norm_nonneg z) hz m
  rw [mul_pow] at hp
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (ha i z) (hb i z) (by positivity) (hA i)) (by positivity))
  ring

/-- Tensor product of Schwartz functions in position and velocity. -/
private def tensor (F G : SchwartzMap Vel ℝ) : SchwartzMap Phase ℝ :=
  ⟨fun z => F z.1 * G z.2,
    (F.hasTemperateGrowth.1.comp contDiff_fst).mul
      (G.hasTemperateGrowth.1.comp contDiff_snd),
    tensor_decay F G⟩

private theorem uniform_decay {D : ℝ → SchwartzMap Phase ℝ} (hD : Continuous D)
    (ε : ℝ) (n k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc (-Real.sqrt ε) (Real.sqrt ε),
      ∀ z : Phase, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n (D a) z‖ ≤ B := by
  let P := (Finset.Iic (k,n)).sup (schwartzSeminormFamily ℝ Phase ℝ)
  have hP : Continuous P := Seminorm.continuous_finsetSup
    (fun i _ => (schwartz_withSeminorms ℝ Phase ℝ).continuous_seminorm i)
  have hb : ContinuousOn (fun a => 2 ^ k * P (D a)) (Icc (-Real.sqrt ε) (Real.sqrt ε)) :=
    (continuous_const.mul (hP.comp hD)).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hb
  refine ⟨max B 0, le_max_right _ _, fun a ha z => ?_⟩
  exact (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n)) le_rfl le_rfl
    (D a) z).trans ((hB (mem_image_of_mem _ ha)).trans (le_max_left _ _))

/-- Compact support and smoothness give a polynomial family with values
in the Schwartz space. -/
theorem datum_schwartz (ε : ℝ) {U : Vel → Vel} {ψ : Vel → ℝ}
    (hU : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => U x i)) (hUc : HasCompactSupport U)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ D : ℝ → SchwartzMap Phase ℝ, Continuous D ∧
      ∀ a, (D a : Phase → ℝ) = Function.uncurry (datum ε U ψ a) := by
  obtain ⟨F, hF⟩ := schwartz_sqrtM
  have hc (i : Fin 3) : HasCompactSupport (fun x => U x i) :=
    hUc.comp_left (g := fun v : Vel => v i) (by rfl)
  let f := fun z : Phase => ⟪z.2, U z.1⟫
  let g := fun z : Phase => C z.2 * ψ z.1
  let X := fun i => (hc i).toSchwartzMap (hU i)
  let Y := hψc.toSchwartzMap hψ
  have hf : Function.HasTemperateGrowth f := by
    simp only [f, PiLp.inner_apply, Real.inner_apply]
    refine Function.HasTemperateGrowth.sum ?_
    intro i _
    exact ((temperate_coord i).comp (ContinuousLinearMap.snd ℝ Vel Vel).hasTemperateGrowth).mul
      ((X i).hasTemperateGrowth.comp (ContinuousLinearMap.fst ℝ Vel Vel).hasTemperateGrowth)
  have hg : Function.HasTemperateGrowth g :=
    (temperate_C.comp (ContinuousLinearMap.snd ℝ Vel Vel).hasTemperateGrowth).mul
      (Y.hasTemperateGrowth.comp (ContinuousLinearMap.fst ℝ Vel Vel).hasTemperateGrowth)
  let P := ∑ i : Fin 3, tensor (X i) (SchwartzMap.smulLeftCLM ℝ (fun v : Vel => v i) F)
  let Q := tensor Y (SchwartzMap.smulLeftCLM ℝ C F)
  have hP (z : Phase) : P z = sqrtM z.2 * f z := by
    simp only [P, sum_apply, f, PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change U z.1 i * (SchwartzMap.smulLeftCLM ℝ (fun v : Vel => v i) F) z.2 = _
    simp only [SchwartzMap.smulLeftCLM_apply (temperate_coord i), hF, smul_eq_mul]
    ring
  have hQ (z : Phase) : Q z = sqrtM z.2 * g z := by
    change ψ z.1 * (SchwartzMap.smulLeftCLM ℝ C F) z.2 = _
    simp only [SchwartzMap.smulLeftCLM_apply temperate_C, hF, smul_eq_mul]
    unfold g
    ring
  let L := SchwartzMap.smulLeftCLM ℝ f
  let R := SchwartzMap.smulLeftCLM ℝ g
  let H := fun a : ℝ => P + a • Q
  let D := fun a : ℝ => H a + ε • (L (H a) + a • R (H a))
  refine ⟨D, ?_, fun a => ?_⟩
  · have hh : Continuous H := continuous_const.add (continuous_id.smul continuous_const)
    unfold D
    fun_prop
  · ext z
    simp only [D, L, R, H, add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply hf,
      SchwartzMap.smulLeftCLM_apply hg, smul_eq_mul, hP, hQ,
      Function.uncurry, datum, lead, f, g]
    ring

/-- Pointwise lower bound for the prepared gas. -/
theorem datum_lower (ε : ℝ) (U : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) :
    M v / 2 ≤ M v + ε * sqrtM v * datum ε U ψ a x v := by
  let h := lead (U x) (a * ψ x) v
  have he : M v + ε * sqrtM v * datum ε U ψ a x v =
      M v * (3 / 4 + (1 / 2 + ε * h) ^ 2) := by
    rw [← sqrtM_sq]
    unfold datum h
    ring
  rw [he]
  nlinarith only [M_pos v, mul_nonneg (M_pos v).le (sq_nonneg (1 / 2 + ε * h))]

/-- The quadratic preparation satisfies all hypotheses of the kinetic evolution. -/
theorem datum_prepared (ε : ℝ) {U : Vel → Vel} {ψ : Vel → ℝ}
    (hU : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => U x i)) (hUc : HasCompactSupport U)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Regular.Prepared ε (datum ε U ψ) := by
  obtain ⟨D, hD, hd⟩ := datum_schwartz ε hU hUc hψ hψc
  constructor
  · have h (i : Fin 3) : Continuous (fun z : ℝ × Phase => U z.2.1 i) :=
      (hU i).continuous.comp (continuous_fst.comp continuous_snd)
    have hv : Continuous (fun z : ℝ × Phase => z.2.2) := continuous_snd.comp continuous_snd
    have hp : Continuous (fun z : ℝ × Phase => z.1 * ψ z.2.1) :=
      continuous_fst.mul (hψ.continuous.comp (continuous_fst.comp continuous_snd))
    have hh : Continuous (fun z : ℝ × Phase => ⟪z.2.2, U z.2.1⟫) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((temperate_coord i).1.continuous.comp hv).mul (h i)
    have hL : Continuous (fun z : ℝ × Phase => lead (U z.2.1) (z.1 * ψ z.2.1) z.2.2) :=
      hh.add ((temperate_C.1.continuous.comp hv).mul hp)
    exact ((continuous_sqrtM.comp hv).mul (hL.add
      ((continuous_const (y := ε)).mul (hL.pow 2)))).continuousOn
  · intro a _
    rw [← hd]
    exact (D a).hasTemperateGrowth.1
  · intro n k
    simp_rw [← hd]
    exact uniform_decay hD ε n k
  · exact fun a _ => datum_lower ε U ψ a

end BoltzmannBlowup.Fluid.Expansion
