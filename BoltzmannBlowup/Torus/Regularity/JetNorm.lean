module

public import BoltzmannBlowup.Torus.Regularity.Input

/-!
# Per-order weighted jet norms (§3.2)

The paper's induction in §3.3 runs over the differentiation order `k ≤ 8`
with the norms `N_k` of `eq:dergain` (3.2). Here `volterraNorm k h t` is the maximum over orders
`j ≤ k` of the weighted moving-frame derivatives entering `jetNorm`, so that
`volterraNorm 8 = jetNorm` (`volterra_norm_eight`). The weight `W_*` is constant
along the moving frame (`volterra_Wstar_frame`), and the norms satisfy the
triangle inequality for `C⁸` moving-frame functions (`volterra_norm_add_le`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The weighted size of the `j`-th moving-frame derivative of `h` at `w`,
relative to `W_*`, with the position directions rescaled by `D(V)⁻¹`. -/
def volterraTerm (j : ℕ) (h : Gas) (t : ℝ) (w : Vel × Vel) : ℝ :=
  ‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2

/-- The per-order weighted jet norm `N_k` of §3.2: the maximum over the
orders `j ≤ min k 8`. -/
def volterraNorm (k : ℕ) (h : Gas) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (j : Fin 9) (_ : (j : ℕ) ≤ k) (w : Vel × Vel), ENNReal.ofReal (volterraTerm j h t w)

/-- The weighted size of a derivative is non-negative. -/
private theorem volterra_term_nonneg (j : ℕ) (h : Gas) (t : ℝ) (w : Vel × Vel) : 0 ≤ volterraTerm j h t w :=
  div_nonneg (norm_nonneg _) (Wstar_pos _ _ _).le

/-- Each weighted derivative of order `j ≤ k` is bounded by `N_k`. -/
theorem volterra_term_le_norm {j k : ℕ} (hj : j ≤ k) (hj8 : j ≤ 8) (h : Gas) (t : ℝ)
    (w : Vel × Vel) : ENNReal.ofReal (volterraTerm j h t w) ≤ volterraNorm k h t :=
  le_iSup_of_le (⟨j, by omega⟩ : Fin 9) (le_iSup_of_le hj (le_iSup_of_le w le_rfl))

/-- Bounding `N_k` by bounding each weighted derivative. -/
theorem volterra_norm_le {k : ℕ} {h : Gas} {t : ℝ} {c : ℝ≥0∞}
    (hc : ∀ j ≤ k, j ≤ 8 → ∀ w, ENNReal.ofReal (volterraTerm j h t w) ≤ c) :
    volterraNorm k h t ≤ c :=
  iSup_le fun j => iSup_le fun hj => iSup_le fun w => hc j hj (by have := j.isLt; omega) w

/-- `N_8` is the jet norm. -/
theorem volterra_norm_eight (h : Gas) (t : ℝ) : volterraNorm 8 h t = jetNorm h t := by
  refine le_antisymm (volterra_norm_le fun j _ hj8 w => ?_) (iSup_le fun j => iSup_le fun w => ?_)
  · exact le_iSup_of_le (⟨j, by omega⟩ : Fin 9) (le_iSup_of_le w le_rfl)
  · exact volterra_term_le_norm (by have := j.isLt; omega) (by have := j.isLt; omega) h t w

/-- The norms increase with the order. -/
theorem volterra_norm_mono {k k' : ℕ} (hk : k ≤ k') (h : Gas) (t : ℝ) :
    volterraNorm k h t ≤ volterraNorm k' h t :=
  volterra_norm_le fun _ hj hj8 w => volterra_term_le_norm (hj.trans hk) hj8 h t w

/-- Every `N_k` is bounded by the jet norm. -/
theorem volterra_norm_le_jetNorm (k : ℕ) (h : Gas) (t : ℝ) : volterraNorm k h t ≤ jetNorm h t := by
  rw [← volterra_norm_eight]
  exact volterra_norm_le fun _ _ hj8 w => volterra_term_le_norm hj8 hj8 h t w

/-- The weight `W_*` is constant along the moving frame. -/
theorem volterra_Wstar_frame (s t : ℝ) (w : Vel × Vel) :
    Wstar s (w.1 - τ s • w.2) w.2 = Wstar t (w.1 - τ t • w.2) w.2 := by
  simp only [Wstar, H, sub_add_cancel]

/-- The zero density has vanishing norms. -/
theorem volterra_norm_zero (k : ℕ) (t : ℝ) : volterraNorm k 0 t = 0 := by
  refine le_antisymm (volterra_norm_le fun j _ _ w => ?_) bot_le
  have h0 : movingFrame (0 : Gas) t = 0 := rfl
  have hz := map_zero (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w.2)⁻¹))
  simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply] at hz
  simp [volterraTerm, h0, hz]

/-- The triangle inequality for the norms of `C⁸` moving-frame functions. -/
theorem volterra_norm_add_le {k : ℕ} {h h₁ h₂ : Gas} {t : ℝ}
    (hrep : ∀ w, movingFrame h t w = movingFrame h₁ t w + movingFrame h₂ t w)
    (h1 : ContDiff ℝ 8 (movingFrame h₁ t)) (h2 : ContDiff ℝ 8 (movingFrame h₂ t)) :
    volterraNorm k h t ≤ volterraNorm k h₁ t + volterraNorm k h₂ t := by
  refine volterra_norm_le fun j hj hj8 w => ?_
  have he : movingFrame h t = movingFrame h₁ t + movingFrame h₂ t := funext hrep
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj8
  have hd : iteratedFDeriv ℝ j (movingFrame h t) w = iteratedFDeriv ℝ j (movingFrame h₁ t) w +
      iteratedFDeriv ℝ j (movingFrame h₂ t) w := by
    rw [he]; exact iteratedFDeriv_add_apply (h1.contDiffAt.of_le hj') (h2.contDiffAt.of_le hj')
  have hW := Wstar_pos t (w.1 - τ t • w.2) w.2
  calc ENNReal.ofReal (volterraTerm j h t w)
      ≤ ENNReal.ofReal (volterraTerm j h₁ t w + volterraTerm j h₂ t w) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold volterraTerm
        rw [hd, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hW.le
        have hadd := map_add (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
          (fun _ : Fin j => frameScale (D w.2)⁻¹)) (iteratedFDeriv ℝ j (movingFrame h₁ t) w)
          (iteratedFDeriv ℝ j (movingFrame h₂ t) w)
        simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply] at hadd
        rw [hadd]
        exact norm_add_le _ _
    _ = ENNReal.ofReal (volterraTerm j h₁ t w) + ENNReal.ofReal (volterraTerm j h₂ t w) :=
        ENNReal.ofReal_add (volterra_term_nonneg _ _ _ _) (volterra_term_nonneg _ _ _ _)
    _ ≤ _ := add_le_add (volterra_term_le_norm hj hj8 _ _ _) (volterra_term_le_norm hj hj8 _ _ _)

/-- A phase-regular density is `C⁸` in the moving frame before the focus. -/
theorem volterra_movingFrame_contDiff {h : Gas} (hh : PhaseRegular h) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : ContDiff ℝ 8 (movingFrame h t) := by
  have h1 := hh.1 t ht
  have h8 : ((8 : ℕ) : WithTop ℕ∞) = 8 := by norm_num
  rw [h8] at h1
  have he : movingFrame h t =
      (fun z : Vel × Vel => h t z.1 z.2) ∘ (fun w : Vel × Vel => (w.1 - τ t • w.2, w.2)) := rfl
  rw [he]
  exact h1.comp (by fun_prop)

/-! ### Bilinear sums -/

/-- The bilinear sum `∑_{i+j ≤ k} X_i Y_j` of (3.2). -/
def volterraBil (k : ℕ) (X Y : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), if i + j ≤ k then X i * Y j else 0

/-- A bound for the bilinear sum from a bound of its terms. -/
theorem volterra_bil_le {k : ℕ} {X Y : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hb : ∀ i j, i + j ≤ k → X i * Y j ≤ b) : volterraBil k X Y ≤ ((k + 1) * (k + 1) : ℕ) * b := by
  unfold volterraBil
  have h1 : ∀ i ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (k + 1), (if i + j ≤ k then X i * Y j else 0) ≤ (k + 1) • b := by
    intro i _
    have := Finset.sum_le_card_nsmul (Finset.range (k + 1))
      (fun j => if i + j ≤ k then X i * Y j else 0) b (fun j _ => by
        split_ifs with h
        · exact hb i j h
        · exact bot_le)
    simpa using this
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  simp only [Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [mul_assoc]

end BoltzmannBlowup.Torus
