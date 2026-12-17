module

public import BoltzmannSoft.Signed.Regularity

/-!
# The differentiated signed iteration

Section 2.4 after `eq:product` (2.8) uses the equations for the iterates
to control their phase derivatives. In characteristic coordinates
`signed_jet_zero` gives the starting value and `signed_jet_step` gives
the exact integral recursion for every ordered list of directions.
Joint continuity on a closed slab justifies each exchange of a phase
derivative with the time integral.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace BoltzmannSoft.Regular

variable {d t T : ℝ} {F U : Field}

/-- Every mixed phase derivative of a generated field agrees with
another field of the family on the slab. -/
theorem Cascade.jet_member (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (l : List Phase) : ∃ V, Cascade F V ∧ ∀ t ∈ Icc 0 T, jet U l t = V t := by
  induction l with
  | nil => exact ⟨U,hu,fun _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨V,hV,he⟩ := ih
    obtain ⟨W,hW,hd⟩ := hV.phase hj hT v
    refine ⟨W,hW,fun t ht => funext fun z => ?_⟩
    change lineDeriv ℝ (jet U l t) z v = W t z
    rw [he t ht,(hd t ht z).lineDeriv]

/-- One more phase differentiation is defined pointwise on the slab. -/
theorem Cascade.jet_deriv (hu : Cascade F U) (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (l : List Phase) (v z : Phase) :
    HasLineDerivAt ℝ (jet U l t) (jet U (v::l) t z) z v := by
  obtain ⟨V,hV,he⟩ := hu.jet_member hj hT l
  obtain ⟨W,_,hd⟩ := hV.phase hj hT v
  change HasLineDerivAt ℝ (jet U l t) (lineDeriv ℝ (jet U l t) z v) z v
  rw [he t ht,(hd t ht z).lineDeriv]
  exact hd t ht z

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
theorem signed_jet_step (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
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
      exact signed_moving_equation k hd hs n ⟨h.1,h.2.trans_lt hT⟩ w
    | cons v a ih =>
      exact integral_phase_swap h₀ (hc a) (hc (v::a)) ih
        ((signed_jets k hd hs hT (n+1)).deriv a v)
        (fun _ h w => hu.jet_deriv hj hT h a v w)
  simpa only [jet, hi] using he t htT z

end BoltzmannSoft.Regular
