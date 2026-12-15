module

public import BoltzmannBlowup.Fluid.VelocityTail.Sharp
public import BoltzmannBlowup.Fluid.Conclusion.Incoming
public import BoltzmannBlowup.Fluid.Regular.Background

/-!
# Algebraic velocity tails of the singular initial data

The lower bound after `eq:data` (3.6) applies to the same incoming
population as in `eq:datum`. At time zero the line Y = 0 escapes every
bounded set in position as the speed tends to infinity. Here the regular
background is exactly Maxwellian, so the lower bound transfers to the
fluctuation as well as the total datum. See `Incoming.sharp`, `initial`
and `SingularData.fourth`.
-/

@[expose] public section
noncomputable section

open Filter Set Bornology

namespace BoltzmannBlowup.Fluid

open Pulse VelocityTail

variable {ε T U a δ δ' : ℝ} {u w : Field} {G : ℝ → Gas} {F H : Gas} {b : Bool}

/-- On the central annulus of every late shell, the actual incoming
population has at least half of the stated algebraic weight. -/
theorem Incoming.shell_lower (h : Incoming ε T w b δ H) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t x v, Y ε T t x v = 0 → Shell ε n v →
      sc n (-1) ^ densityPower b / 2 * bracket v ^ (-(3:ℝ)) ≤ H t x v := by
  obtain ⟨S,_,_,N,_,he,_⟩ := h.representation
  rw [he]
  filter_upwards [VelocityTail.shell_lower S hε (densityPower_upper b), eventually_ge_atTop N]
    with n hn hN t x v hy hv
  exact (hn N hN T t x v hy hv).1

/-- Two-sided sharp algebraic decay for every time slice of the pulse. -/
theorem Incoming.sharp (h : Incoming ε T w b δ H) (hε : 0 < ε) (t : ℝ) :
    Sharp ε T t (exponent (densityPower b)) (H t) := by
  obtain ⟨_,_,_,_,hN,he,_⟩ := h.representation
  rw [he]
  exact pulse_sharp hN hε (densityPower_lower b) (densityPower_upper b) T t

namespace VelocityTail

/-- Every sufficiently late starting shell from a slowly refined sequence
gives the complete incoming pulse and the full range of fixed improvements
in §3. The choice also controls every finite upper truncation. -/
theorem eventually_incoming {S : Packets} {η : ℝ} (hs : Tracks T w S) (hl : Slow S)
    (hε : 0 < ε) (hT : 0 < T) (hw : Profile T w) (b : Bool) (hδ : 0 < δ)
    (hη : 0 < η) (hη' : η < 1/130) :
    ∀ᶠ N in atTop, Incoming ε T w b δ (pulse ε T S (densityPower b) N) ∧
      PhasePulse.Data ε T δ η b (pulse ε T S (densityPower b) N) ∧
      ∀ J, PhasePulse.Data ε T δ η b (cut ε T S (densityPower b) N J) := by
  filter_upwards [PhasePulse.eventually_output hs hε hT hw b
    (show (0:ℝ) < 1/512 by norm_num) (by norm_num) hδ,
    PhasePulse.eventually_data S hε hT.le b hη hη' hδ, S.ready_from]
    with N ho hd hr
  exact ⟨⟨ho.1,ho.2.1,⟨S,hs,hl,N,hr,rfl,ho.2.2⟩,
    hr.peak hε T (densityPower_upper b),FocusTrace.observed hr hε T b⟩,hd⟩

/-- Quantitative content of algebraic decay for a singular datum in §1.
The same sharp exponent works for the fluctuation and the total datum. -/
structure SingularData (ε T : ℝ) (b : Bool) (F : Gas) : Prop where
  /-- Lower bound on each sufficiently late central annulus. -/
  shell : ∀ᶠ n in atTop, ∀ x v, Y ε T 0 x v = 0 → Shell ε n v →
    Real.exp (T / ε ^ 2) * (sc n (-1) ^ densityPower b / 2 * bracket v ^ (-(3:ℝ))) ≤
      F 0 x v - M v
  /-- The total datum has exact algebraic order. -/
  total : Sharp ε T 0 (exponent (densityPower b)) (F 0)
  /-- The departure from the Maxwellian has the same order. -/
  fluctuation : Sharp ε T 0 (exponent (densityPower b)) (fun x v => F 0 x v - M v)

/-- Lower bound in §3 for the full initial population, including the
compensating exponential of §5. -/
theorem SingularData.lower (h : SingularData ε T b F) :
    ∀ᶠ n in atTop, ∀ x v, Y ε T 0 x v = 0 → Shell ε n v →
      Real.exp (T / ε ^ 2) * (sc n (-1) ^ densityPower b / 2 * bracket v ^ (-(3:ℝ))) ≤
        F 0 x v := by
  filter_upwards [h.shell] with n hn x v hy hv
  exact (hn x v hy hv).trans (sub_le_self _ (M_pos v).le)

/-- A fourth velocity weight already diverges along the incoming line. -/
theorem SingularData.fourth (h : SingularData ε T b F) :
    Tendsto (fun v => bracket v ^ (4:ℕ) * F 0 (ray ε T 0 v) v) (cobounded Vel) atTop ∧
    Tendsto (fun v => bracket v ^ (4:ℕ) * (F 0 (ray ε T 0 v) v - M v)) (cobounded Vel) atTop := by
  have he := (exponent_range (densityPower_lower b) (densityPower_upper b)).2
  simpa only [Real.rpow_ofNat] using And.intro (h.total.diverges he) (h.fluctuation.diverges he)

/-- Uniform rapid velocity decay fails for both the total initial datum
and its fluctuation around the Maxwellian. -/
theorem SingularData.not_rapid (h : SingularData ε T b F) :
    ¬ Classical.Rapid (Function.uncurry (F 0)) ∧
    ¬ Classical.Rapid (fun z : Phase => F 0 z.1 z.2 - M z.2) := by
  have he := (exponent_range (densityPower_lower b) (densityPower_upper b)).2
  exact ⟨h.total.not_rapid he,h.fluctuation.not_rapid he⟩

private theorem exterior (hε : 0 < ε) (hT : 0 < T)
    (hg : Regular.Background ε T U δ' u G) (ha : a ∈ Regular.parameters ε) :
    (∀ᶠ v in cobounded Vel, G a 0 (ray ε T 0 v) v = M v) ∧
    ∀ᶠ n in atTop, ∀ x v, Y ε T 0 x v = 0 → Shell ε n v → G a 0 x v = M v := by
  obtain ⟨R,_,hout⟩ := hg.support
  have hp := div_pos hT hε
  have he (v : Vel) : ‖ray ε T 0 v‖ = T / ε * ‖v‖ := by
    rw [ray,sub_zero,norm_neg,norm_smul_of_nonneg hp.le]
  constructor
  · filter_upwards [((tendsto_norm_cobounded_atTop (E := Vel)).const_mul_atTop hp).eventually
      (eventually_ge_atTop R)] with v hv
    exact hout a ha _ _ (by rw [he]; exact hv)
  · filter_upwards [((velScale_top hε).const_mul_atTop hp).eventually (eventually_ge_atTop R)]
      with n hn x v hy hv
    have hx : x = ray ε T 0 v := add_eq_zero_iff_eq_neg.mp hy
    apply hout a ha
    rw [hx,he]
    exact hn.trans (mul_le_mul_of_nonneg_left ((shell_iff hε).mp hv).1 hp.le)

/-- Even the data with an upper truncation have this lower bound on
every late central annulus retained in the sum. -/
theorem truncated_initial (hε : 0 < ε) (hT : 0 < T)
    (hg : Regular.Background ε T U δ' u G) (ha : a ∈ Regular.parameters ε)
    (S : Packets) (b : Bool) :
    ∀ᶠ n in atTop, ∀ N ≤ n, ∀ J, n < N+J → ∀ x v, Y ε T 0 x v = 0 → Shell ε n v →
      Real.exp (T / ε ^ 2) * (sc n (-1) ^ densityPower b / 2 * bracket v ^ (-(3:ℝ))) ≤
        G a 0 x v + Real.exp (T / ε ^ 2) * cut ε T S (densityPower b) N J 0 x v - M v := by
  filter_upwards [(exterior hε hT hg ha).2, shell_lower S hε (densityPower_upper b)]
    with n hout hn N hN J hJ x v hy hv
  rw [hout x v hy hv, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left ((hn N hN T 0 x v hy hv).2 J hJ) (Real.exp_pos _).le

/-- Applying the compensation formula `eq:datum` to the actual incoming
population gives the sharp exponent, with no restriction on the choice
of the preparation parameter in its allowed interval. -/
theorem initial (hε : 0 < ε) (hT : 0 < T) (hU : 0 ≤ U)
    (hg : Regular.Background ε T U δ' u G) (ha : a ∈ Regular.parameters ε)
    (hh : Incoming ε T w b δ H)
    (hi : ∀ x v, F 0 x v = G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v) :
    SingularData ε T b F := by
  obtain ⟨hout,hann⟩ := exterior hε hT hg ha
  have hs := hh.sharp hε 0
  have h₀ : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,hU⟩
  have hq (v : Vel) : bracket v ^ exponent (densityPower b) ≤ bracket v ^ (4:ℕ) := by
    have he := (exponent_range (densityPower_lower b) (densityPower_upper b)).2
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) he.le
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hh.shell_lower hε,hann] with n hn he x v hy hv
    rw [hi,he x v hy hv,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (hn 0 x v hy hv) (Real.exp_pos _).le
  · rw [show F 0 = fun x v => G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v from
      funext fun x => funext (hi x)]
    apply hs.combine (Real.exp_pos _)
    · obtain ⟨C,hC,hc⟩ := hg.velocity 0 4
      refine ⟨C,hC,fun x v => (mul_le_mul_of_nonneg_right (hq v) (abs_nonneg _)).trans ?_⟩
      simpa only [norm_iteratedFDeriv_zero, Function.uncurry, Real.norm_eq_abs] using
        hc a ha 0 h₀ (x,v)
    · exact Eventually.of_forall fun v => (hg.positive a ha 0 h₀ _ v).le
  · have he : (fun x v => F 0 x v - M v) =
        fun x v => G a 0 x v - M v + Real.exp (T / ε ^ 2) * H 0 x v := by
      funext x v
      rw [hi]
      ring
    rw [he]
    apply hs.combine (Real.exp_pos _)
    · obtain ⟨C,hC,hc⟩ := hg.decay 0 4
      refine ⟨C,hC,fun x v => ?_⟩
      have hb : bracket v ≤ 1 + ‖(x,v)‖ := by
        rw [Prod.norm_def]
        exact (Pulse.bracket_le v).trans (add_le_add_right (le_max_right _ _) _)
      have hr := (hq v).trans (pow_le_pow_left₀ (bracket_pos v).le hb _)
      refine (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans ?_
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc a ha 0 h₀ (x,v)
    · filter_upwards [hout] with v hv
      rw [hv,sub_self]

end VelocityTail

end BoltzmannBlowup.Fluid
