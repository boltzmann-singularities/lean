module

public import BoltzmannBlowup.Signed.Equation
public import BoltzmannBlowup.Signed.Damping
public import BoltzmannBlowup.Signed.Product

/-!
# Common derivative bounds on the pre-focus slab

For §2.5 after `eq:product` (2.7), `signed_uniform_jet` bounds every
signed iterate by the manuscript's exact order-dependent weight, with
one constant for all admissible potentials and amplitudes. In the
exponential time estimate we integrate along a fixed characteristic.
`uniform_jet` passes the estimate to the solution through convergence of
the phase derivatives. `phase_bound_uniform` states the result in physical
coordinates.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace BoltzmannBlowup.Regular

variable {T t B : ℝ} {j : ℕ}

/-- One constant controls the signed sequence for all parameters, all
times on the closed slab and every direction list up to order j. -/
def SignedJetBound (T : ℝ) (j : ℕ) (B : ℝ) : Prop :=
  ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold → ∀ n : ℕ,
    ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length ≤ j → PaperJet k (signedField k d n) t B l

private theorem signed_jet_base (T : ℝ) : SignedJetBound T 0 1 := by
  intro k d hd hs n t ht l hl
  have hl' : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  intro z
  have hp : 2 * d ≤ 1 := by
    unfold SmallData.threshold at hs
    linarith
  have hY : focusY t (z.1 + t • z.2) z.2 = Y z := by
    unfold focusY Y
    module
  have h := envelope_le_paperWeight k ht.1 z
  rw [envelope,hY] at h
  simp only [List.map_nil,List.prod_nil,one_mul,List.length_nil]
  have hp' := profile_pos k z.2
  exact (signed_moving_bound k hd hs n t z).trans
    ((mul_le_of_le_one_left (by positivity) hp).trans h)

private theorem signed_damped (hT : T < 1) (hB : 0 ≤ B) (hlow : SignedJetBound T j B) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j+1 →
        PaperJet k (signedField k d n) t (D * Real.exp (K*t)) l := by
  obtain ⟨A,hA,ha⟩ := paper_initial_bound (j+1)
  obtain ⟨C,hC,hc⟩ := phase_product_bound (j+1) hT hB
  let D := 2*A+B
  let K := dampingRate C
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 ≤ K := damping_nonneg hC
  refine ⟨D,K,hD,hK,fun k d hd hs n => ?_⟩
  induction n with
  | zero =>
    intro t ht l h z
    rw [signed_jet_zero,abs_zero]
    have hp := prod_nonneg l
    have hw := paperWeight_pos k l.length t z
    positivity
  | succ n ih =>
    intro t ht l h z
    rw [signed_jet_step k hd hs n ⟨ht.1,ht.2.trans_lt hT⟩,h]
    have hp := prod_nonneg l
    have hw := paperWeight_pos k (j+1) t z
    have hE : |d| ≤ Real.exp (K*t) := by
      rw [abs_of_pos hd]
      have ht' := Real.one_le_exp_iff.mpr (mul_nonneg hK ht.1)
      unfold SmallData.threshold at hs
      linarith
    have h₁ := (ha k d l h t ht.1 z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hA) hp) hw.le)
    have h₂ : |∫ u in Icc 0 t, jet (collision k (signedField k d n)) l u z| ≤
        (D+B) / 2 * Real.exp (K*t) * (l.map norm).prod * paperWeight k (j+1) t z := by
      refine paper_damping_integral hC hB hD hp ht.1 z ?_
      intro u hu
      have hu' : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
      refine hc k _ (signed_jets k hd hs hT n) u hu' _ (by positivity) ?_ (ih u hu') l h z
      exact fun r hr => hlow k d hd hs n u hu' r (by omega)
    refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq ?_)
    unfold D K
    ring

/-- All bounds on the signed iterates in the original logarithmic and
Gaussian weights are uniform in γ, the amplitude and the iteration index. -/
theorem signed_uniform_jet (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ SignedJetBound T j C := by
  induction j with
  | zero => exact ⟨1,zero_le_one,signed_jet_base T⟩
  | succ j ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨D,K,hD,hK,H⟩ := signed_damped hT hB hb
    refine ⟨B + D * Real.exp K,by positivity,fun k d hd hs n t ht l hl => ?_⟩
    rcases hl.eq_or_lt with h | h
    · have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right hK (ht.2.trans hT.le))
      exact JetBound.mono (H k d hd hs n t ht l h) (fun _ => (paperWeight_pos ..).le)
        ((mul_le_mul_of_nonneg_left he hD).trans (le_add_of_nonneg_left hB))
    · exact JetBound.mono (hb k d hd hs n t ht l (by omega)) (fun _ => (paperWeight_pos ..).le)
        (le_add_of_nonneg_right (by positivity))

/-- Passing to the full limit in the moving-coordinate derivative estimates. -/
theorem uniform_jet (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f → ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length ≤ j →
        PaperJet k (moving f) t C l := by
  obtain ⟨C,hC,h⟩ := signed_uniform_jet hT j
  refine ⟨C,hC,fun k d hd hs f hf t ht l hl z => ?_⟩
  have hu := signed_derivatives_converge hf hd hs hT l (isCompact_singleton (x := z))
  exact le_of_tendsto (hu.tendsto_at (x := (t,z)) ⟨ht,mem_singleton _⟩).abs
    (Eventually.of_forall fun n => h k d hd hs n t ht l hl z)

private theorem physical_order (k : Kernel) (f : Gas) (hT : T < 1) (ht : t ∈ Icc 0 T)
    (hB : 0 ≤ B) (h : ∀ l : List Phase, l.length ≤ j → PaperJet k (moving f) t B l)
    (l : List Phase) (hl : l.length = j) (z : Phase) :
    |InitialChain.mixed (fun w => f t w.1 w.2) l z| ≤
      B * 2 ^ j * (l.map norm).prod * paperWeight k j t (backward t z) := by
  have he : (fun w : Phase => f t w.1 w.2) = fun w => moving f t (backward t w) := by
    funext w
    simp only [moving,backward,sub_add_cancel]
  rw [he,mixed_backward]
  have hb := backward_cost ⟨ht.1,ht.2.trans hT.le⟩ l
  rw [hl] at hb
  have h₁ := h (l.map (backward t)) (by simp [hl]) (backward t z)
  rw [List.length_map,hl] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hB) (paperWeight_pos ..).le).trans_eq (by ring))

/-- The uniform estimate of §2.5 for phase derivatives of the signed
iterates in the original physical coordinates. -/
theorem signed_phase_bound_uniform (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
        |InitialChain.mixed (fun w => picard (signedMap k d) n t w.1 w.2) l z| ≤
          C * (l.map norm).prod * paperWeight k j t (backward t z) := by
  obtain ⟨C,hC,H⟩ := signed_uniform_jet hT j
  exact ⟨C * 2 ^ j,by positivity,fun k d hd hs n t ht =>
    physical_order k (picard (signedMap k d) n) hT ht hC (H k d hd hs n t ht)⟩

/-- The same estimate holds for the solution on every pre-focus slab,
with a constant depending only on the slab and the derivative order. -/
theorem phase_bound_uniform (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f → ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
        |InitialChain.mixed (fun w => f t w.1 w.2) l z| ≤
          C * (l.map norm).prod * paperWeight k j t (backward t z) := by
  obtain ⟨C,hC,H⟩ := uniform_jet hT j
  exact ⟨C * 2 ^ j,by positivity,fun k d hd hs f hf t ht =>
    physical_order k f hT ht hC (H k d hd hs f hf t ht)⟩

end BoltzmannBlowup.Regular
