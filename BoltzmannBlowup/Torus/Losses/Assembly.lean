module

public import BoltzmannBlowup.Torus.Losses.C2
public import BoltzmannBlowup.Torus.Losses.Sign
public import BoltzmannBlowup.Torus.Regularity.BeforeFocus
public import BoltzmannBlowup.Torus.Fourier.Endpoints

/-!
# The losses at the focusing time: assembly

This file discharges the hypotheses of `slab_losses_of` (§4.5) with results
of §2–§4: the `C⁸` regularity before the focus (`sec:reg`), the continuity of
§2, the coefficient bound `|f_k(t,v)| ≲ d_k` and the `C²` endpoint of §4.4,
and the sign `eq:sign` (4.9). The result `slab_losses` is the pair of losses
`eq:holder` (1.4) and `eq:sob` (1.5) in Theorem 1 (`theo:main`) for the slab
solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

private theorem loss_smooth : LossGapSmooth := by
  obtain ⟨ε, hε, hε₁, h⟩ := slab_phase_smooth
  exact ⟨ε, hε, hε₁, fun d hd hds => (h d hd hds).1⟩

private theorem loss_continuous : LossGapContinuous := by
  obtain ⟨ε, hε, hε₁, h⟩ := slab_continuity
  exact ⟨ε, hε, hε₁, fun d hd hds => (h d hd hds).1⟩

private theorem loss_d_eq_dk (k : Lattice) : lossD k = dk k := by
  have hn : 0 < nk k := nk_pos k
  have hL : 0 < Lk k := Real.log_pos (by
    have := Real.add_one_le_exp 1; have := nk_pos k; linarith)
  simp only [dk, ck, bk, Rk]
  rw [show lossD k = nk k ^ (-(11 / 2 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) from rfl, div_div]
  rw [show nk k ^ (-(11 / 2 : ℝ)) = nk k ^ (-3 : ℝ) * nk k ^ (-(3 / 2 : ℝ)) * nk k ^ (-1 : ℝ) by
      rw [← Real.rpow_add hn, ← Real.rpow_add hn]; norm_num,
    show Lk k ^ (-(67 / 80 : ℝ)) = Lk k ^ (-(9 / 10 : ℝ)) * Lk k ^ (1 / 16 : ℝ) by
      rw [← Real.rpow_add hL]; norm_num]
  simp only [Real.rpow_neg hn.le, Real.rpow_neg hL.le, Real.rpow_one]
  have h1 : 0 < nk k ^ (3 : ℝ) := by positivity
  have h2 : 0 < nk k ^ (3 / 2 : ℝ) := by positivity
  have h3 : 0 < Lk k ^ (9 / 10 : ℝ) := by positivity
  have h4 : 0 < Lk k ^ (1 / 16 : ℝ) := by positivity
  field_simp

private theorem loss_coeff_bound : LossGapCoeff := by
  obtain ⟨ε, hε, hε₁, C, hC, h⟩ := slab_xCoeff_bound
  refine ⟨ε, hε, hε₁, fun d hd hds => ⟨C * d, by positivity, fun t ht k v => ?_⟩⟩
  rw [loss_d_eq_dk]
  exact h d hd hds t ht k v

/-- The losses (1.4)–(1.5) of Theorem 1 for the slab solution. -/
theorem slab_losses : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    (∀ U : Set Vel, IsOpen U → (0 : Vel) ∈ U → ∀ α : ℝ, 1 / 2 < α → α < 1 →
      Tendsto (fun t => holderNorm α U (fun x => slabSol d t x 0)) (𝓝[<] 1) (𝓝 ⊤) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, holderNorm α U (fun x => slabSol d t x 0) < ⊤) ∧
      holderNorm α U (fun x => slabSol d 1 x 0) = ⊤) ∧
    ∀ χ, Cutoff χ →
      (∀ s : ℝ, 4 < s → s ≤ 8 →
        Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * slabSol d t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
        ∀ t ∈ Ico (0 : ℝ) 1, mixedSobolevSq s (fun x v => χ x v * slabSol d t x v) < ⊤) ∧
      ∀ s : ℝ, 4 < s → mixedSobolevSq s (fun x v => χ x v * slabSol d 1 x v) = ⊤ :=
  slab_losses_of loss_smooth loss_continuous loss_coeff_bound loss_C2 loss_sign

end BoltzmannBlowup.Torus
