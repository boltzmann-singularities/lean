module

public import BoltzmannBlowup.Signed.Regularity

/-!
# The differentiated signed iteration

Section 2.5 after `eq:product` (2.7) uses the equations for the iterates
to control their phase derivatives. In characteristic coordinates
`signed_jet_zero` gives the starting value and `signed_jet_step` gives
the exact integral recursion for every ordered list of directions.
Joint continuity on a closed slab justifies each exchange of a phase
derivative with the time integral.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannBlowup.Regular

variable {d t : ℝ}

/-- The zeroth signed iterate and all its mixed phase derivatives vanish. -/
theorem signed_jet_zero (k : Kernel) (d t : ℝ) (l : List Phase) (z : Phase) :
    jet (signedField k d 0) l t z = 0 := by
  induction l generalizing z with
  | nil => rfl
  | cons v l ih =>
    change deriv (fun r : ℝ => jet (signedField k d 0) l t (z + r • v)) 0 = 0
    simp only [ih]
    exact (hasDerivAt_const _ _).deriv

/-- Each phase derivative of the next signed iterate is the derivative
of the datum plus the integral of the corresponding derivative of the
previous collision term along the same characteristic. -/
theorem signed_jet_step (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (n : ℕ) (ht : t ∈ Ico (0 : ℝ) 1) (l : List Phase) (z : Phase) :
    jet (signedField k d (n+1)) l t z =
      InitialChain.mixed (fun w => datum k d w.1 w.2) l z +
        ∫ u in Icc 0 t, jet (collision k (signedField k d n)) l u z := by
  let T := (1+t)/2
  have h₀ : 0 < T := by unfold T; linarith only [ht.1]
  have hT : T < 1 := by unfold T; linarith only [ht.2]
  have htT : t ∈ Icc 0 T := ⟨ht.1,by unfold T; linarith only [ht.2]⟩
  have hi : signedField k d (n+1) 0 = fun w => datum k d w.1 w.2 := by
    funext w
    simpa [signedField, integral_Icc_eq_integral_Ioc] using
      signed_moving_equation k hd hs n (t := 0) (by norm_num) w
  have hj := signed_jets k hd hs hT n
  have hu := cascade_collision k (signedField k d n)
  have hc (a : List Phase) : ContinuousOn
      (fun p : ℝ × Phase => jet (collision k (signedField k d n)) a p.1 p.2)
      (Icc 0 T ×ˢ univ) := by
    obtain ⟨U,hU,he⟩ := hu.jet_member hj hT a
    exact (hU.tame hj hT).cont.congr fun p hp => congrFun (he p.1 hp.1) p.2
  have he : ∀ s ∈ Icc 0 T, ∀ w, jet (signedField k d (n+1)) l s w =
      jet (signedField k d (n+1)) l 0 w +
        ∫ u in Icc 0 s, jet (collision k (signedField k d n)) l u w := by
    induction l with
    | nil =>
      intro s h w
      simp only [jet, InitialChain.mixed, hi]
      exact signed_moving_equation k hd hs n ⟨h.1,h.2.trans (hT.le.trans one_le_two)⟩ w
    | cons v a ih =>
      exact integral_phase_swap h₀ (hc a) (hc (v::a)) ih
        ((signed_jets k hd hs hT (n+1)).deriv a v)
        (fun _ h w => hu.jet_deriv hj hT h a v w)
  simpa only [jet, hi] using he t htT z

end BoltzmannBlowup.Regular
