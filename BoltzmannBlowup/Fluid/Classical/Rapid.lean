module

public import BoltzmannBlowup.Fluid.Classical.Frame

/-!
# Rapidly decreasing pullbacks

Section 5, `eq:control`. For a fixed rapid approximation, all derivatives
of the moving frame pullback have rapidly decreasing bounds locally in
the parameter. No control uniform in the approximation index is needed
to differentiate the collision integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace View

variable (a : View) {K : Set Phase}

/-- The derivatives of the transformed phase point grow at most linearly
in the untransformed velocity, locally uniformly in the parameters. -/
theorem point_bound (hK : IsCompact K) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ m, ∀ p ∈ K, ∀ w,
      ‖iteratedFDeriv ℝ i (a.point w) p‖ ≤ M * bracket w := by
  let g (z : ℝ × Vel) (p : Phase) : Phase :=
    (z.1 • a.x p, a.A p z.2 + z.1 • a.b p)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    have hx := a.smoothx
    have hb := a.smoothb
    have ha := a.smoothA
    unfold Function.uncurry g
    fun_prop
  obtain ⟨M,hM,hm⟩ := compact_partial hg (isCompact_closedBall 0 1) hK m
  refine ⟨M,hM,fun i hi p hp w => ?_⟩
  let q := bracket w
  have hq : 0 < q := bracket_pos w
  let z : ℝ × Vel := (q⁻¹, q⁻¹ • w)
  have hz : z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change max ‖q⁻¹‖ ‖q⁻¹ • w‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    exact max_le (inv_le_one_of_one_le₀ (one_le_bracket w))
      ((inv_mul_le_iff₀ hq).mpr (by rw [mul_one]; exact norm_le_bracket w))
  have he : a.point w = q • g z := by
    funext y
    simp only [point, Motion.vel, Pi.smul_apply, g, z, Prod.smul_mk, map_smul, smul_add,
      smul_inv_smul₀ hq.ne']
  have hgs : ContDiff ℝ ∞ (g z) :=
    hg.comp (show ContDiff ℝ ∞ (fun p : Phase => (z,p)) by fun_prop)
  rw [he, iteratedFDeriv_const_smul_apply (hgs.of_le (by simp)).contDiffAt, norm_smul,
    Real.norm_of_nonneg hq.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hm i hi z hz p hp) hq.le

/-- Local uniform comparison of the two velocity brackets. -/
theorem bracket_bound (hK : IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ p ∈ K, ∀ w, bracket w ≤ M * bracket (a.vel w p) := by
  have hc : Continuous (fun p => 1 + (1 + ‖a.b p‖) / a.r p) :=
    continuous_const.add ((continuous_const.add a.smoothb.continuous.norm).div
      a.smoothr.continuous (fun p => (a.pos p).ne'))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, le_max_left .., fun p hp w => ?_⟩
  have hr := a.pos p
  have hx : 1 + (1 + ‖a.b p‖) / a.r p ≤ max 1 C :=
    (le_abs_self _).trans ((hC p hp).trans (le_max_right ..))
  have h1 := one_le_bracket (a.vel w p)
  have hw := norm_le_bracket (a.vel w p)
  refine (bracket_le w).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (bracket_pos _).le))
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  apply add_le_add h1
  rw [le_div_iff₀ hr, mul_comm]
  obtain ⟨O,hO⟩ := a.similar p
  have hu : a.r p * ‖w‖ ≤ ‖a.vel w p‖ + ‖a.b p‖ := by
    have h := norm_sub_le (a.vel w p) (a.b p)
    simpa only [Motion.vel, add_sub_cancel_right, hO, norm_smul, Real.norm_of_nonneg hr.le,
      O.norm_map] using h
  rw [add_mul, one_mul]
  exact hu.trans (add_le_add hw (le_mul_of_one_le_right (norm_nonneg _) h1))

end View

variable {S : ℝ} {F : Gas}

/-- A common velocity bound on a given finite set of phase derivatives. -/
theorem Slab.finite_bound (h : Slab S F) (m k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ m, ∀ t ∈ Icc 0 S, ∀ z : Phase,
      bracket z.2 ^ k * ‖jet i F t z‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := common_bound (m := m) (fun i _ => h.bound i k)
  refine ⟨M,hM,fun i hi t ht z => ?_⟩
  obtain ⟨A,hA,_,ha⟩ := hm i hi
  exact (ha t ht z).trans hA

/-- The moving phase arguments preserve rapid velocity decay. -/
theorem Slab.point_decay (h : Slab S F) (a : View) {K : Set Phase} (hK : IsCompact K)
    (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ p ∈ K, ∀ w,
      ‖iteratedFDeriv ℝ m (Function.uncurry (F t) ∘ a.point w) p‖ ≤
        C * (bracket w ^ k)⁻¹ := by
  obtain ⟨A,hA,ha⟩ := a.point_bound hK m
  obtain ⟨B,hB,hb⟩ := a.bracket_bound hK
  obtain ⟨D,hD,hd⟩ := h.finite_bound m (k+m)
  have ha0 := zero_le_one.trans hA
  have hb0 := zero_le_one.trans hB
  have hd0 := zero_le_one.trans hD
  refine ⟨m.factorial * (B ^ (k+m) * D) * A ^ m, by positivity, fun t ht p hp w => ?_⟩
  have hw := bracket_pos w
  have h' (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (Function.uncurry (F t)) (a.point w p)‖ ≤
        B ^ (k+m) * D / bracket w ^ (k+m) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hw.le (hb p hp w) _) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd i hi t ht (a.point w p)) (by positivity)
  refine (chain_bound (h.smooth t ht) (a.smooth_point w) m p
    (one_le_mul_of_one_le_of_one_le hA (one_le_bracket w)) h'
    (fun i _ hi => ha i hi p hp w)).trans_eq ?_
  rw [pow_add (bracket w), mul_pow]
  field_simp

/-- The pullback including the Jacobian has all the same velocity bounds. -/
theorem Slab.pull_decay (h : Slab S F) (a : View) {K : Set Phase} (hK : IsCompact K)
    (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ m, ∀ t ∈ Icc 0 S, ∀ p ∈ K, ∀ w,
      ‖iteratedFDeriv ℝ i (a.pull (Function.uncurry (F t)) w) p‖ ≤
        C * (bracket w ^ k)⁻¹ := by
  obtain ⟨A,hA,ha⟩ := compact_jet (a.smoothr.pow 3) hK m
  obtain ⟨B,hB,hb⟩ := common_bound (m := m) (fun i _ => h.point_decay a hK i k)
  have ha0 := zero_le_one.trans hA
  have hb0 := zero_le_one.trans hB
  refine ⟨2 ^ m * (A * B), by positivity, fun i hi t ht p hp w => ?_⟩
  have hw := bracket_pos w
  have h' (j : ℕ) (hj : j ≤ i) :
      ‖iteratedFDeriv ℝ j (Function.uncurry (F t) ∘ a.point w) p‖ ≤ B * (bracket w ^ k)⁻¹ := by
    obtain ⟨D,hD,_,hd⟩ := hb j (hj.trans hi)
    exact (hd t ht p hp w).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  refine (product_bound' (a.smoothr.pow 3) ((h.smooth t ht).comp (a.smooth_point w)) i p
    (fun j hj => ha j (hj.trans hi) p hp) h').trans ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
    (by positivity : 0 ≤ A * (B * (bracket w ^ k)⁻¹))).trans_eq (by ring)

end BoltzmannBlowup.Fluid.Classical
