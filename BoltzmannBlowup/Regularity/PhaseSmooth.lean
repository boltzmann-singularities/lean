module

public import BoltzmannBlowup.Regularity.PhaseDerivative
public import BoltzmannBlowup.Regularity.Difference

/-!
# Smooth phase dependence from mixed increments

The pre-focus argument for Theorem 1 (`theo:main`, §2.5) uses estimates
on finite differences instead of compactness of derivatives of the
iterates. Passing to the limit in one difference preserves the estimates
for all remaining differences. `phase_diff_smooth` obtains all mixed
phase derivatives, jointly continuous in time and phase space, with
polynomial times Gaussian bounds.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace BoltzmannBlowup.Regular

/-- Mixed differences of order `j` after `m` directional derivatives.
The base-point dependence is the same at every time on the slab. -/
def PhaseBounds (F : Field) (T : ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
    Small l → ∀ z : Phase, |diff (F t) l z| ≤
      C * (l.map norm).prod * radius z ^ (m+j) * Real.exp (-(‖Y z‖ ^ 2) / 4)

variable {T : ℝ} {F : Field} {m : ℕ}

private theorem PhaseBounds.first (hb : PhaseBounds F T m) (t : ℝ) (ht : t ∈ Icc 0 T)
    (z : Phase) :
    ∃ A : ℝ, ∀ h : Phase, ‖h‖ ≤ 1 → |F t (z+h) - F t z| ≤ A * ‖h‖ := by
  obtain ⟨C,_,hC⟩ := hb 1
  refine ⟨C * radius z ^ (m+1) * Real.exp (-(‖Y z‖ ^ 2) / 4), fun h hh => ?_⟩
  have hs : Small [h] := by simpa only [Small, List.mem_singleton, forall_eq] using hh
  have hi := hC t ht [h] rfl hs z
  simp only [diff, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hi
  exact hi.trans_eq (by ring)

private theorem PhaseBounds.second (hb : PhaseBounds F T m) :
    ∃ b : ℝ × Phase → ℝ, Continuous b ∧
      ∀ t ∈ Icc 0 T, ∀ z, SecondBound (F t) z (b (t,z)) := by
  obtain ⟨C,_,hC⟩ := hb 2
  let b := fun p : ℝ × Phase => C * radius p.2 ^ (m+2) * Real.exp (-(‖Y p.2‖ ^ 2) / 4)
  refine ⟨b, by unfold b radius Y; fun_prop, ?_⟩
  intro t ht z h k hh hk
  have hs : Small [] := by simp [Small]
  have hi := hC t ht [h,k] rfl ((hs.cons hk).cons hh) z
  simp only [diff, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hi
  exact hi.trans_eq (by unfold b; ring)

/-- Every field with such bounds has a phase Fréchet derivative at every
point, including the time endpoints. -/
theorem PhaseBounds.differentiable (hb : PhaseBounds F T m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Differentiable ℝ (F t) := by
  obtain ⟨_,_,hs⟩ := hb.second
  intro z
  obtain ⟨_,h₁⟩ := hb.first t ht z
  exact (derivative_of_increments h₁ (hs t ht z)).1

/-- Continuity of the field passes to each mixed phase derivative
one direction at a time. -/
theorem PhaseBounds.continuous_deriv (hb : PhaseBounds F T m)
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (h : Phase) :
    ContinuousOn (fun p : ℝ × Phase => lineDeriv ℝ (F p.1) p.2 h) (Icc 0 T ×ˢ univ) := by
  obtain ⟨_,hm,hs⟩ := hb.second
  exact continuous_line_deriv hc hm hs hb.first h

private theorem diff_tendsto {G : Phase → ℝ} {Q : ℝ → Phase → ℝ}
    (hq : ∀ z, Tendsto (fun r => Q r z) (𝓝[≠] 0) (𝓝 (G z))) (l : List Phase) (z : Phase) :
    Tendsto (fun r => diff (Q r) l z) (𝓝[≠] 0) (𝓝 (diff G l z)) := by
  induction l generalizing z with
  | nil => exact hq z
  | cons h l ih => exact (ih (z+h)).sub (ih z)

/-- Passing to the limit in one increment preserves the estimate
for arbitrary further mixed differences. -/
theorem PhaseBounds.deriv (hb : PhaseBounds F T m) (h : Phase) :
    PhaseBounds (fun t z => lineDeriv ℝ (F t) z h) T (m+1) := by
  intro j
  obtain ⟨C,hC,hb'⟩ := hb (j+1)
  refine ⟨C * ‖h‖, mul_nonneg hC (norm_nonneg _), ?_⟩
  intro t ht l hl hs z
  let Q := fun (r : ℝ) (z : Phase) => quotient (F t) z h r
  have hq (z : Phase) : Tendsto (fun r => Q r z) (𝓝[≠] 0) (𝓝 (lineDeriv ℝ (F t) z h)) :=
    ((hb.differentiable ht z).lineDifferentiableAt (v := h)).hasLineDerivAt.tendsto_slope_zero
  refine le_of_tendsto (diff_tendsto hq l z).abs ?_
  filter_upwards [eventually_short_step h, eventually_mem_nhdsWithin] with r hr hn
  have hne : r ≠ 0 := hn
  have hi := hb' t ht ((r • h) :: l) (by rw [List.length_cons, hl]) (hs.cons hr) z
  rw [List.map_cons, List.prod_cons, norm_smul, Real.norm_eq_abs,
    show m + (j+1) = m+1+j by omega] at hi
  unfold Q quotient
  rw [diff_const_mul, diff_cons, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
  exact hi.trans_eq (by ring)

/-- The mixed derivatives retain the finite-difference estimates. This
also gives their joint continuity, before differentiating in time. -/
theorem PhaseBounds.mixed (hb : PhaseBounds F T 0)
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (l : List Phase) :
    PhaseBounds (fun t => InitialChain.mixed (F t) l) T l.length ∧
    ContinuousOn (fun p : ℝ × Phase => InitialChain.mixed (F p.1) l p.2) (Icc 0 T ×ˢ univ) := by
  induction l with
  | nil => exact ⟨hb,hc⟩
  | cons h l ih => exact ⟨ih.1.deriv h, ih.1.continuous_deriv ih.2 h⟩

/-- Joint continuity, existence of every next directional derivative,
and the order-dependent polynomial Gaussian bound in §2.5. The directions
are arbitrary and need not be coordinate vectors or have unit length. -/
theorem phase_diff_smooth
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Small l → ∀ z : Phase, |diff (F t) l z| ≤
        C * (l.map norm).prod * radius z ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4))
    (l : List Phase) :
    ContinuousOn (fun p : ℝ × Phase => InitialChain.mixed (F p.1) l p.2) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, ∀ z h : Phase, HasLineDerivAt ℝ (InitialChain.mixed (F t) l)
      (InitialChain.mixed (F t) (h::l) z) z h) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z, |InitialChain.mixed (F t) l z| ≤
      C * radius z ^ l.length * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
  have hb' : PhaseBounds F T 0 := by simpa only [PhaseBounds, zero_add] using hb
  obtain ⟨hm,hc'⟩ := hb'.mixed hc l
  refine ⟨hc',fun t ht z h =>
    ((hm.differentiable ht z).lineDifferentiableAt (v := h)).hasLineDerivAt, ?_⟩
  obtain ⟨C,hC,h⟩ := hm 0
  refine ⟨C,hC,fun t ht z => ?_⟩
  simpa only [diff, List.map_nil, List.prod_nil, mul_one, Nat.add_zero] using
    h t ht [] rfl (by simp [Small]) z

end BoltzmannBlowup.Regular
