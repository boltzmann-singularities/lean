module

public import BoltzmannBlowup.Fluid.PacketJets.Chart

/-!
# Ordinary derivatives after joint generators

For §3, `eq:liftdecay` (3.2), a bound on the parameter derivatives
through a finite order controls every word of affine generators up to
that order, followed by ordinary derivatives. The constants in
`word_bound` depend only on the generators and the derivative order,
so the same argument also preserves subpower bounds on a sequence.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

open Lift

/-- Pointwise derivative bounds through a specified order. -/
def Through {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (m : ℕ) (B : ℝ) : Prop :=
  ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ B

/-- A finite list of real numbers has a common positive bound. -/
theorem common (c : ℕ → ℝ) (m : ℕ) : ∃ C > (0:ℝ), ∀ j ≤ m, c j ≤ C := by
  obtain ⟨D,hD⟩ := ((finite_Iic m).image c).bddAbove
  exact ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),
    fun j hj => (hD (mem_image_of_mem c hj)).trans (le_max_right _ _)⟩

/-- A parameter derivative bound of order m+1 controls the derivative
of order m after applying one joint generator. -/
theorem generator_bound (X : Param) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ f : Phase → ℝ, ContDiff ℝ ∞ f → ∀ p B, 0 ≤ B →
      Through (pull f p) 0 (m+1) B → Through (pull (generator X f) p) 0 m (C * B) := by
  let c (j : ℕ) :=
    ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ (j-i) (coefficient X) 0‖
  obtain ⟨C,hC,hc⟩ := common c m
  refine ⟨C,hC,fun f hf p B hB hb j hj => ?_⟩
  rw [pull_generator hf]
  have hs := (pull_smooth hf p).fderiv_right (m := ∞) (by simp)
  refine (norm_iteratedFDeriv_clm_apply hs (coefficient_smooth X) 0 (by simp)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc j hj) hB)
  unfold c
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_iteratedFDeriv_fderiv, mul_right_comm _ (‖iteratedFDeriv ℝ (j-i) _ _‖) B]
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hb (i+1) (by omega)) (by positivity))
    (norm_nonneg (iteratedFDeriv ℝ (j-i) (coefficient X) 0))

/-- A word of affine fields costs exactly one extra parameter derivative
per generator, with a constant independent of the base point. -/
theorem word_bound (Xs : List Param) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ f : Phase → ℝ, ContDiff ℝ ∞ f → ∀ p B, 0 ≤ B →
      Through (pull f p) 0 (m+Xs.length) B → Through (pull (word Xs f) p) 0 m (C * B) := by
  induction Xs generalizing m with
  | nil => exact ⟨1,one_pos,fun _ _ _ B _ hb => by rw [one_mul]; exact hb⟩
  | cons X Xs ih =>
    obtain ⟨A,hA,ha⟩ := ih (m+1)
    obtain ⟨C,hC,hc⟩ := generator_bound X m
    refine ⟨C*A,mul_pos hC hA, fun f hf p B hB hb => ?_⟩
    rw [word, mul_assoc]
    rw [List.length_cons, show m + (Xs.length+1) = m + 1 + Xs.length by omega] at hb
    exact hc _ (word_smooth hf Xs) p _ (mul_nonneg hA.le hB) (ha f hf p B hB hb)

/-- Common right-hand side of the lift estimates without the constant. -/
def weight (K : ℝ) (L : ℕ) (p : Phase) : ℝ :=
  K^(-4:ℝ) * bracket (transverse p.2 p.1)^(-(L:ℝ)) * bracket (K⁻¹ • p.1)^(-(L:ℝ))

/-- The weight of a packet is strictly positive. -/
theorem weight_pos {K : ℝ} (hK : 0 < K) (L : ℕ) (p : Phase) : 0 < weight K L p := by
  unfold weight
  have ht := bracket_pos (transverse p.2 p.1)
  have hr := bracket_pos (K⁻¹ • p.1)
  positivity

/-- Full multilinear derivatives in the linear map and both translations. -/
def Controlled (A : ℝ → Phase → ℝ) (K₀ : ℝ) : Prop :=
  ∀ j L : ℕ, ∃ C > (0:ℝ), ∀ K ≥ K₀, ∀ p : Phase,
    ‖iteratedFDeriv ℝ j (pull (A K) p) 0‖ ≤ C * weight K L p

/-- Estimate (3.2) for arbitrary ordinary derivatives after any fixed
ordered product of simultaneous linear generators and translations. -/
def Mixed (A : ℝ → Phase → ℝ) (K₀ : ℝ) : Prop :=
  ∀ (Xs : List Param) (j L : ℕ), ∃ C > (0:ℝ), ∀ K ≥ K₀, ∀ y z,
    ‖iteratedFDeriv ℝ j (word Xs (A K)) (y,z)‖ ≤ C * K^(-4:ℝ) *
      bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ))

variable {A : ℝ → Phase → ℝ} {K₀ : ℝ}

/-- A common constant for all the parameter derivatives through a given order. -/
theorem Controlled.through (h : Controlled A K₀) (h₀ : 0 < K₀) (m L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ K₀, ∀ p, Through (pull (A K) p) 0 m (C * weight K L p) := by
  choose c _ hc using fun j => h j L
  obtain ⟨C,hC,hu⟩ := common c m
  exact ⟨C,hC,fun K hK p j hj => (hc j K hK p).trans
    (mul_le_mul_of_nonneg_right (hu j hj) (weight_pos (h₀.trans_le hK) L p).le)⟩

/-- Combining all derivatives in a single parameter proves the ordered
generator estimate, including mixed ordinary derivatives. -/
theorem Controlled.mixed (h : Controlled A K₀) (h₀ : 0 < K₀)
    (hs : ∀ K ≥ K₀, ContDiff ℝ ∞ (A K)) : Mixed A K₀ := by
  intro Xs j L
  obtain ⟨D,hD,hd⟩ := word_bound Xs j
  obtain ⟨C,hC,hc⟩ := h.through h₀ (j+Xs.length) L
  refine ⟨D*C,mul_pos hD hC,fun K hK y z => ?_⟩
  have hp := weight_pos (h₀.trans_le hK) L (y,z)
  refine (ordinary_le (word_smooth (hs K hK) Xs) _ j).trans ?_
  exact (hd _ (hs K hK) _ _ (mul_pos hC hp).le (hc K hK (y,z)) j le_rfl).trans_eq
    (by simp only [weight,mul_assoc])

end BoltzmannBlowup.Fluid.PacketJets
