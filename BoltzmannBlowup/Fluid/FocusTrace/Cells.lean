module

public import BoltzmannBlowup.Fluid.FocusTrace.Basic

/-!
# Single-shell moments at the centre

After the velocity substitution in `eq:pulse`, the mass is an integral
over a bounded velocity set. The speed on this set lies between fixed
multiples of εK/r, so the bounds extend to arbitrary natural moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

open Pulse

variable {ε T t d c : ℝ} {S : Packets} {n N : ℕ}

/-- Every moment of an individual shell exists at arbitrary times. -/
theorem cell_integrable (hn : Ready S n) (hε : 0 < ε)
    (T d t : ℝ) (x : Vel) (j : ℕ) :
    Integrable (weighted j (cell ε T S d n) t x) := by
  unfold weighted
  simpa only [smul_eq_mul, mul_comm] using
    hn.cell_integrable hε T d t x (g := fun v => ‖v‖ ^ j) (continuous_norm.pow j)

/-- Uniform constant for the mass bound after rescaling the velocity. -/
def unitMass : ℝ := 2 * (16 * Real.pi * 4 * 4^2)

/-- Positivity of the mass bound. -/
theorem unitMass_pos : 0 < unitMass := by unfold unitMass; positivity

/-- Upper bound for the cell density, uniform even at the focusing time. -/
theorem cell_mass_le (hn : Ready S n) (hε : 0 < ε) (hd : d ≤ 1/128)
    (T t : ℝ) : rho (cell ε T S d n) t 0 ≤ unitMass * sc n (-d) := by
  let L := displacement T t n
  let f := combined S d n L 0
  have hb (w : Vel) : ‖f w‖ ≤ 2 * sc n (-d) := by
    have hp : 0 ≤ f w := hn.core_nonneg hd _
    rw [Real.norm_of_nonneg hp]
    exact hn.core_le hd _
  have hs (w : Vel) (hw : f w ≠ 0) : ‖w‖ ≤ 4 ∧ ‖Lift.transverse 0 w‖ ≤ 4 := by
    have h := (hn.combined_sample d L).bound 0 w hw
    exact ⟨h, (transverse_le _ _).trans h⟩
  rw [rho_cell hε,smul_zero]
  change (∫ w, f w) ≤ _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, unitMass]
  exact (integral_tube (by norm_num) (by norm_num) 0 hb hs).trans_eq (by ring)

/-- The central lower bound continues to hold at the focusing time. -/
theorem cell_mass_final (S : Packets) (hε : 0 < ε) (hd : d ≤ 1/128) (T : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, c * sc n (-d) ≤ rho (cell ε T S d n) T 0 := by
  obtain ⟨c,hc,h⟩ := transverse_mass
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [S.eventually_ready,eventually_core_lower S hd] with n hn hl
  rw [rho_cell hε,smul_zero,displacement_eq,sub_self,zero_mul,div_mul_eq_mul_div,mul_div_assoc]
  apply h ((hn.combined_sample d 0).integrable 0)
  · exact fun w => hn.core_nonneg hd _
  · intro w hw
    have hu : gate n (Pulse.flight n 0 0 w) = 1 := mask_zero le_rfl (sc_nonneg _ _) hw
    simpa only [combined,hu,one_mul] using hl (Pulse.flight n 0 0 w)

/-- Lower moment estimate from the inner velocity radius. -/
theorem cell_moment_lower (hn : Ready S n) (hε : 0 < ε) (hd : d ≤ 1/128)
    (hm : c * sc n (-d) ≤ rho (cell ε T S d n) t 0) (j : ℕ) :
    (ε/2)^j * c * sc n (growth d j) ≤ moment j (cell ε T S d n) t := by
  have he : (ε/2)^j * c * sc n (growth d j) =
      (velScale ε n / 2)^j * (c * sc n (-d)) := by
    rw [velScale, mul_div_right_comm, mul_pow, sc_pow, growth, sub_eq_add_neg, ← sc_mul]
    ring
  have hv := half_pos (velScale_pos hε n)
  rw [he]
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg hv.le j)).trans ?_
  rw [rho,mass,← integral_const_mul,moment]
  refine integral_mono (((hn.cell_mass hε T d t 0).const_mul _)) (cell_integrable hn hε T d t 0 j)
    fun v => ?_
  rw [weighted]
  by_cases h : cell ε T S d n t 0 v = 0
  · simp only [h,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le ((active_of_cell h).speed hε).1 j)
    (hn.cell_nonneg hε hd _ _ _ _)

/-- Upper moment estimate from the outer velocity radius. -/
theorem cell_moment_upper (hn : Ready S n) (hε : 0 < ε) (hd : d ≤ 1/128)
    (T t : ℝ) (j : ℕ) :
    moment j (cell ε T S d n) t ≤ (4*ε)^j * unitMass * sc n (growth d j) := by
  have he : (4*ε)^j * unitMass * sc n (growth d j) =
      (4 * velScale ε n)^j * (unitMass * sc n (-d)) := by
    rw [velScale, ← mul_assoc (4:ℝ) ε, mul_pow (4*ε) (sc n _),
      sc_pow, growth, sub_eq_add_neg, ← sc_mul]
    ring
  have hv := velScale_pos hε n
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cell_mass_le hn hε hd T t)
    (by positivity : 0 ≤ (4 * velScale ε n)^j))
  rw [rho,mass,← integral_const_mul,moment]
  refine integral_mono (cell_integrable hn hε T d t 0 j) ((hn.cell_mass hε T d t 0).const_mul _)
    fun v => ?_
  rw [weighted]
  by_cases h : cell ε T S d n t 0 v = 0
  · simp only [h,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg v) ((active_of_cell h).speed hε).2 j)
    (hn.cell_nonneg hε hd _ _ _ _)

/-- A single shell gives a lower bound on the full series even at the focus. -/
theorem cell_le (hN : ReadyFrom S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (hn : N ≤ n) (T t : ℝ) (x v : Vel) :
    cell ε T S d n t x v ≤ pulse ε T S d N t x v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact le_trans (Finset.single_le_sum (f := fun j => cell ε T S d (N+j) t x v)
    (fun j _ => (hN.add j).cell_nonneg hε hd _ _ _ _) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    (hN.cut_le hε T hd _ t x v)

/-- A growing shell amplitude forces the extended moment to be infinite. -/
theorem pulse_infinite (hN : ReadyFrom S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (T : ℝ) (j : ℕ) (hp : 0 < growth d j) :
    Infinite T j (pulse ε T S d N) := by
  by_contra hfin
  let m := ∫⁻ v, ENNReal.ofReal (weighted j (pulse ε T S d N) T 0 v)
  obtain ⟨c,hc,hl⟩ := cell_mass_final S hε hd T
  have ht := (tendsto_sc hp).const_mul_atTop (by positivity : 0 < (ε/2)^j * c)
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_ge_atTop N).and
    (hl.and (ht.eventually (eventually_gt_atTop m.toReal)))).exists
  apply h₂.not_ge
  refine (cell_moment_lower (hN n hn) hε hd h₁ j).trans ?_
  apply (ENNReal.ofReal_le_iff_le_toReal (show m ≠ ⊤ from hfin)).mp
  unfold moment
  rw [ofReal_integral_eq_lintegral_ofReal (cell_integrable (hN n hn) hε T d T 0 j)
    (.of_forall fun v => mul_nonneg (pow_nonneg (norm_nonneg _) _) ((hN n hn).cell_nonneg hε hd _ _ _ _))]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (cell_le hN hε hd hn T T 0 v) (by positivity : 0 ≤ ‖v‖^j))

end BoltzmannBlowup.Fluid.FocusTrace
