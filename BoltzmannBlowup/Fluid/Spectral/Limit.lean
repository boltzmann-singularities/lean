module

public import BoltzmannBlowup.Fluid.Spectral.AcousticFibre
public import BoltzmannBlowup.Fluid.Spectral.FluxMeas
public import BoltzmannBlowup.Fluid.Spectral.BoxCost

/-!
# Strong stress closure and bounded acoustic remainders

For the fluid limit of Remark 4 after `sec:conclude`,
`stress_limit` proves local L¹ convergence of the stress error
for the whole given family. The two acoustic errors have uniformly
bounded local L¹ norms by `coord_bound` and `energy_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging LerayEntropy LerayEntropy.Dynamic
open LerayAveraging (slab)
open Energy (collisionVolume)
open LerayEntropy.Leading (Fiber)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C U R : ℝ}

private theorem fibre_box (h : LerayEntropy.Family e F C) (hU : 0 ≤ U) (R : ℝ) (n : ℕ) :
    ∀ᵐ z ∂box U R, Fiber (e n) (F n) z.1 z.2 :=
  ae_mono (show box U R ≤ slab U from Measure.prod_mono le_rfl Measure.restrict_le_self)
    (LerayMicro.fibre_ae h n hU)

private theorem dominated {f g : ST → ℝ} (hm : AEStronglyMeasurable f (box U R))
    (hi : Integrable g (box U R)) (hb : ∀ᵐ z ∂box U R, |f z| ≤ g z) :
    Integrable f (box U R) ∧ (∫ z, |f z| ∂box U R) ≤ ∫ z, g z ∂box U R := by
  have hf : Integrable f (box U R) :=
    hi.mono' hm (by simpa only [Real.norm_eq_abs] using hb)
  exact ⟨hf,integral_mono_ae hf.abs hi hb⟩

/-- Integrability of the traceless advective tensor for each family member. -/
theorem advective_integrable (h : LerayEntropy.Family e F C) (hU : 0 < U) (_hR : 0 < R)
    (n : ℕ) (i j : Fin 3) :
    Integrable (advective (fluct (e n) (F n)) i j) (box U R) := by
  have hb := (budget_box h hU.le R n).1.const_mul
    (2 * profileNorm (Expansion.stress (axis i) (axis j)))
  exact (dominated (advective_ae (h.solution n U hU.le) R i j) hb
    ((fibre_box h hU.le R n).mono fun _ hz => advective_le hz i j)).1

/-- Convergence of the traceless stress remainder in local space-time L¹. -/
theorem stress_limit (h : LerayEntropy.Family e F C) (hU : 0 < U) (hR : 0 < R) (i j : Fin 3) :
    (∀ n, Integrable (stressError (e n) (F n) i j) (box U R)) ∧
    Tendsto (fun n => ∫ z, |stressError (e n) (F n) i j z| ∂box U R) atTop (𝓝 0) := by
  let W := Expansion.stress (axis i) (axis j)
  let K := momentConstant W + 4 * size collisionVolume (jump (stressMode i j))
  have he := (error_box h hU hR (Expansion.temperate_stress (axis i) (axis j))).scale K
  have hb (n : ℕ) := dominated (stress_error_meas (h.solution n U hU.le) R i j)
    (he.int n) ((fibre_box h hU.le R n).mono fun _ hz => stress_error_le hz i j)
  exact ⟨fun n => (hb n).1,squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => (hb n).2) he.zero⟩

private theorem bounded_error (h : LerayEntropy.Family e F C) (hU : 0 < U) (hR : 0 < R)
    {W : Vel → ℝ} (hw : Function.HasTemperateGrowth W) (J : LerayEntropy.Pair → ℝ)
    {g : ℕ → ST → ℝ} (hm : ∀ n, AEStronglyMeasurable (g n) (box U R))
    (hb : ∀ n z, Fiber (e n) (F n) z.1 z.2 → |g n z| ≤
      momentConstant W * localError W (e n) (F n) z +
        acousticConstant W J * localBudget (e n) (F n) z) :
    ∃ B > (0 : ℝ), ∀ n, Integrable (g n) (box U R) ∧ (∫ z, |g n z| ∂box U R) ≤ B := by
  have he := (error_box h hU hR hw).scale (momentConstant W)
  obtain ⟨D,hD⟩ := he.zero.bddAbove_range
  let B := D + acousticConstant W J * ((box U R).real univ + U*C + C)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun n => ?_⟩
  have hi := budget_box h hU.le R n
  have ht := hi.1.const_mul (acousticConstant W J)
  have hg := dominated (hm n) ((he.int n).add ht) ((fibre_box h hU.le R n).mono (hb n))
  refine ⟨hg.1,hg.2.trans (le_trans ?_ (le_max_right 1 B))⟩
  rw [integral_add' (he.int n) ht]
  exact add_le_add (hD ⟨n,rfl⟩) (by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi.2 (acousticConstant_nonneg ..))

/-- Uniform local L¹ control of the momentum flux after subtracting pressure. -/
theorem coord_bound (h : LerayEntropy.Family e F C) (hU : 0 < U) (hR : 0 < R) (i j : Fin 3) :
    ∃ B > (0 : ℝ), ∀ n, Integrable (coordError (e n) (F n) i j) (box U R) ∧
      (∫ z, |coordError (e n) (F n) i j z| ∂box U R) ≤ B :=
  bounded_error h hU hR (coord_growth i j) (jump (stressMode i j))
    (g := fun n => coordError (e n) (F n) i j)
    (fun n => coord_error_meas (h.solution n U hU.le) R i j) (fun _ _ hh => coord_error_le hh i j)

/-- Uniform local L¹ control of the energy flux after subtracting the velocity term. -/
theorem energy_bound (h : LerayEntropy.Family e F C) (hU : 0 < U) (hR : 0 < R) (i : Fin 3) :
    ∃ B > (0 : ℝ), ∀ n, Integrable (energyError (e n) (F n) i) (box U R) ∧
      (∫ z, |energyError (e n) (F n) i z| ∂box U R) ≤ B :=
  bounded_error h hU hR (energy_growth i) (jump (heatMode i))
    (g := fun n => energyError (e n) (F n) i)
    (fun n => energy_error_meas (h.solution n U hU.le) R i) (fun _ _ hh => energy_error_le hh i)

end BoltzmannBlowup.Fluid.Spectral
