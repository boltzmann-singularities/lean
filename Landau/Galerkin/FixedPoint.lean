module

public import Landau.Linear.Mixed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc

/-!
# The coefficient ODE on an entire closed interval

The system from §3.1 has a continuous matrix depending on time and
a Lipschitz constant L uniform in time for its dependence on the
coefficient vector. In variables weighted by exp(−2Lt), the Picard
integral operator contracts by a factor one half on the whole interval,
even when L depends badly on the dimension of the mode space.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace Landau.Galerkin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t L M : ℝ}

/-- Integrating the exponential weight cancels the Lipschitz loss L. -/
private theorem weighted_integral_le {G : ℝ → E} (ht : a ≤ t) (hM : 0 ≤ M)
    (h : ∀ s ∈ Ioc a t, ‖G s‖ ≤ L * (Real.exp (2 * L * s) * M)) :
    ‖(Real.exp (2 * L * t))⁻¹ • (∫ s in Ioc a t, G s)‖ ≤ 1 / 2 * M := by
  let B := fun s => Real.exp (2 * L * s) * (2 * L) * (1 / 2 * M)
  have hB : Continuous B := by unfold B; fun_prop
  have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (2 * L * r) * (1 / 2 * M)) (B s) s := by
    simpa only [mul_one] using
      (((hasDerivAt_id' s).const_mul (2 * L)).exp.mul_const (1 / 2 * M))
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  have hle : ‖∫ s in Ioc a t, G s‖ ≤ ∫ s in Ioc a t, B s := by
    apply norm_integral_le_of_norm_le (hB.intervalIntegrable a t).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (h s hs).trans_eq (by unfold B; ring)
  rw [← intervalIntegral.integral_of_le (f := B) ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hB.intervalIntegrable a t)] at hle
  exact hle.trans (sub_le_self _ (by positivity))

/-- Existence from zero for a globally Lipschitz field on a prescribed
time interval. Continuity is required only along continuous curves. -/
theorem exists_ode_zero [CompleteSpace E] {F : ℝ → E → E} (hab : a ≤ b) (hL : 0 ≤ L)
    (hc : ∀ u : ℝ → E, ContinuousOn u (Icc a b) →
      ContinuousOn (fun t => F t (u t)) (Icc a b))
    (hl : ∀ t ∈ Icc a b, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖) :
    ∃ u : ℝ → E, u a = 0 ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (F t (u t)) (Icc a b) t := by
  let unweight (u : C(Icc a b, E)) (t : ℝ) :=
    Real.exp (2 * L * t) • u (projIcc a b hab t)
  have hu (u : C(Icc a b, E)) : Continuous (unweight u) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (2 * L * t))).smul
      (u.continuous.comp continuous_projIcc)
  let G (u : C(Icc a b, E)) (t : ℝ) := F t (unweight u t)
  have hG (u) : ContinuousOn (G u) (Icc a b) := hc _ (hu u).continuousOn
  let J (u : C(Icc a b, E)) (t : ℝ) := ∫ s in Ioc a t, G u s
  have hd (u) (t) (ht : t ∈ Icc a b) : HasDerivWithinAt (J u) (G u t) (Icc a b) t :=
    Linear.hasDerivWithinAt_of_integral (u := J u) (hG u) (by intro s _; simp [J]) ht
  have hJ (u) : ContinuousOn (J u) (Icc a b) :=
    fun t ht => (hd u t ht).continuousWithinAt
  have hw : Continuous (fun t : Icc a b => (Real.exp (2 * L * t))⁻¹) := by
    simp_rw [← Real.exp_neg]
    fun_prop
  let T : C(Icc a b, E) → C(Icc a b, E) := fun u =>
    ⟨fun t => (Real.exp (2 * L * t))⁻¹ • J u t,
      hw.smul (continuousOn_iff_continuous_domRestrict.mp (hJ u))⟩
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v =>
      (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_⟩
    rw [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    change ‖(Real.exp (2 * L * t))⁻¹ • J u t -
      (Real.exp (2 * L * t))⁻¹ • J v t‖ ≤ _
    have hi (w) := ((hG w).mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc
      (μ := volume) t.2.1
    unfold J
    rw [← smul_sub, ← integral_sub (hi u).1 (hi v).1]
    apply weighted_integral_le t.2.1 dist_nonneg
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans t.2.2⟩
    refine (hl s hs' (unweight u s) (unweight v s)).trans ?_
    unfold unweight
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (Real.exp_pos _).le) hL
  obtain ⟨u, hfix, _⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
  have he (t) (ht : t ∈ Icc a b) : unweight u t = J u t := by
    have h := DFunLike.congr_fun (show T u = u from hfix) ⟨t, ht⟩
    change (Real.exp (2 * L * t))⁻¹ • J u t = u ⟨t, ht⟩ at h
    unfold unweight
    rw [projIcc_of_mem _ ht, ← h, smul_inv_smul₀ (Real.exp_pos _).ne']
  refine ⟨unweight u, by rw [he a ⟨le_rfl, hab⟩]; simp [J], fun t ht => ?_⟩
  exact (hd u t ht).congr he (he t ht)

end Landau.Galerkin
