module

public import BoltzmannBlowup.Characteristics.Line
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-!
# The large-velocity gain remainder

The revised manuscript's `eq:remainder` follows from a two-scale estimate.
For a fixed deflection threshold δ we first send the bracket R to infinity,
then send δ to zero. The estimates of the separate collision regions are
inputs to the scalar recursion. We prove the geometric estimate for small
deflections and divergence of the actual concentration factor separately.

§2.6, `eq:remainder` (2.8). Main declarations `radialWidth_atTop`, `remainder_tendsto` and
`gain_remainder`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup

open Filter Topology

/-- Small deflections in the second region of `eq:remainder`.
Conservation of momentum makes the displacement of the other outgoing
velocity exactly the size of the deflection. -/
theorem small_deflection {v w z y : Vel} {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1 / 4)
    (hw : δ * bracket v ≤ ‖w‖) (hz : ‖v - z‖ < δ * ‖v - w‖ / 4)
    (hm : v + w = z + y) : ‖y - w‖ ≤ ‖w‖ / 2 := by
  have he : y - w = v - z := by
    calc
      y - w = (z + y) - w - z := by abel
      _ = v - z := by rw [← hm]; abel
  have hv : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (by linarith)
  have h₁ := (mul_le_mul_of_nonneg_left hv hδ.le).trans hw
  have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (norm_nonneg w)
  have h₃ := mul_le_mul_of_nonneg_left (norm_sub_le v w) hδ.le
  rw [he]
  linarith only [h₁, h₂, h₃, hz]

/-- In the complementary deflection region, the extra Gaussian gains a
factor A⁻¹ with A the concentration at the faster outgoing velocity. Here
u is its displacement and r is the incoming relative speed. The
bound is uniform in the time horizon `T`. -/
theorem deflected_gaussian_bound (T : ℝ) (Y u : Vel) {A δ r : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (hr : 0 < r) (hu : δ * r / 4 ≤ ‖u‖) :
    (∫ s : ℝ in Set.Icc 0 T, Real.exp (-(A ^ 2 * ‖Y + (1 - s) • u‖ ^ 2))) ≤
      Real.sqrt Real.pi / (A * (δ * r / 4)) := by
  have hp : 0 < δ * r / 4 := by positivity
  have hn : 0 < ‖A • u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA]
    exact mul_pos hA (hp.trans_le hu)
  have h := gaussian_line_bound_on T (A • Y) (A • u) (norm_pos_iff.mp hn)
  have he (s : ℝ) :
      ‖A • Y + (1 - s) • (A • u)‖ ^ 2 = A ^ 2 * ‖Y + (1 - s) • u‖ ^ 2 := by
    rw [smul_comm (1 - s) A u, ← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos hA, mul_pow]
  simp only [he, norm_smul, Real.norm_eq_abs, abs_of_pos hA] at h
  exact h.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    (mul_pos hA hp) (mul_le_mul_of_nonneg_left hu hA.le))

/-- Scalar form of D before composition with the bracket. -/
def radialWidth (k : Kernel) (R : ℝ) : ℝ :=
  R ^ widthExponent k * Real.log (Real.exp 1 + R) ^ (1 / 24 : ℝ)

/-- The extra concentration scale diverges for every admissible γ. -/
theorem radialWidth_atTop (k : Kernel) : Tendsto (radialWidth k) atTop atTop := by
  have ha : 0 < widthExponent k := by
    unfold widthExponent
    linarith [k.le_one]
  refine tendsto_atTop_mono' _ ?_ (tendsto_rpow_atTop ha)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hl : 1 ≤ Real.log (Real.exp 1 + R) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hR)
  exact le_mul_of_one_le_right (Real.rpow_nonneg hR _)
    (Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1 / 24))

/-- The four contributions after the supremum in `eq:remainder`. C multiplies
the recursive term. The remaining three estimates use an independent K. The threshold for R may depend on δ. -/
def GainRecursion (H D : ℝ → ℝ) (C K d : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ᶠ R in atTop,
    H R ≤ C * d * H (R / Real.sqrt 2) + K * d ^ 2 * δ ^ 2 +
      K * d ^ 2 / (δ * R) + K * d ^ 2 / (δ * D R)

/-- Absorption of the tail recursion in `eq:remainder`. Antitonicity and
nonnegativity suffice to give a finite limit of the real-valued H.
The two vanishing error terms need no uniform estimate in δ. -/
theorem remainder_tendsto {H D : ℝ → ℝ} {C K d : ℝ} (hm : Antitone H)
    (hn : ∀ R, 0 ≤ H R) (hD : Tendsto D atTop atTop) (hsmall : C * d < 1)
    (hrec : GainRecursion H D C K d) : Tendsto H atTop (𝓝 0) := by
  let L := ⨅ R, H R
  have hb : BddBelow (Set.range H) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact hn R
  have hl : Tendsto H atTop (𝓝 L) := tendsto_atTop_ciInf hm hb
  have h0 : 0 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall hn)
  have hid : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have hshift : Tendsto (fun R => H (R / Real.sqrt 2)) atTop (𝓝 L) :=
    hl.comp (hid.atTop_div_const (by positivity : 0 < Real.sqrt 2))
  have hcut (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1 / 4) :
      L ≤ C * d * L + K * d ^ 2 * δ ^ 2 := by
    have h₁ := (hid.const_mul_atTop hδ).const_div_atTop (K * d ^ 2)
    have h₂ := (hD.const_mul_atTop hδ).const_div_atTop (K * d ^ 2)
    have hr := (((hshift.const_mul (C * d)).add_const (K * d ^ 2 * δ ^ 2)).add h₁).add h₂
    simpa only [add_zero] using le_of_tendsto_of_tendsto hl hr (hrec δ hδ hd)
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun δ : ℝ => C * d * L + K * d ^ 2 * δ ^ 2) (𝓝[>] 0) (𝓝 (C * d * L)) := by
    simpa using ((hδ.pow 2).const_mul (K * d ^ 2)).const_add (C * d * L)
  have hle : L ≤ C * d * L := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hr ?_
    filter_upwards [eventually_mem_nhdsWithin, hδ.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with δ hpos hlt
    exact hcut δ hpos hlt
  have he : L = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) h0
    exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hp)
  rw [he] at hl
  exact hl

/-- The large-velocity conclusion with the D of the revised manuscript. -/
theorem gain_remainder (k : Kernel) {H : ℝ → ℝ} {C K d : ℝ} (hm : Antitone H)
    (hn : ∀ R, 0 ≤ H R) (hsmall : C * d < 1)
    (hrec : GainRecursion H (radialWidth k) C K d) : Tendsto H atTop (𝓝 0) :=
  remainder_tendsto hm hn (radialWidth_atTop k) hsmall hrec

end BoltzmannBlowup
