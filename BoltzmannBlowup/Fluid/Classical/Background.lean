module

public import BoltzmannBlowup.Fluid.Classical.Joint
public import BoltzmannBlowup.Fluid.Pulse.Jet

/-!
# Commuting derivative estimates for the regular datum

Section 5, `eq:datum` and `eq:background`. The regular datum agrees
exactly with the Maxwellian outside a ball. Therefore the germ of its
simultaneous perturbation at each exterior position agrees with that at
a single bounded reference position. Inside the larger ball, rapid
velocity decay absorbs all factors introduced by the affine change of
variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T R : ℝ} {x v : Vel} {g : Gas}

/-- A smooth slice of compact support has rapid velocity decay. -/
theorem compact_rapid {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Rapid f := by
  refine ⟨hf,?_⟩
  intro m k
  let b (z : Phase) := bracket z.2 ^ k * ‖iteratedFDeriv ℝ m f z‖
  have hb : Continuous b := by
    apply Continuous.mul (by unfold bracket; fun_prop)
    exact (hf.continuous_iteratedFDeriv (by simp)).norm
  have hs : HasCompactSupport b := (hc.iteratedFDeriv _).norm.mul_left
  obtain ⟨z,hz⟩ := hb.exists_forall_ge_of_hasCompactSupport hs
  exact ⟨b z,mul_nonneg (pow_nonneg (bracket_pos _).le _) (norm_nonneg _),hz⟩

/-- Six powers of velocity suffice for the strong transported weight. -/
theorem inverse_le_weight (ε T t : ℝ) (x v : Vel) :
    (bracket v ^ (6 : ℕ))⁻¹ ≤ weight ε T t x v := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (bracket_pos _).le]
  refine (Gain.decay_mono (by norm_num : (11 : ℝ)/2 ≤ ↑(6:ℕ)) v).trans ?_
  rw [← neg_div]
  exact Gain.power_le_short ε T t x v

/-- Ordinary derivative estimates for rapid initial data. -/
theorem Rapid.ordinary (h : Rapid (Function.uncurry (g 0))) (ε T : ℝ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ Ordinary ε T 0 g m D := by
  obtain ⟨D,hD,hd⟩ := h.bound m 6
  refine ⟨D,hD,fun x v => ?_⟩
  have hh : ‖jet m g 0 (x,v)‖ ≤ D * (bracket v ^ 6)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (bracket_pos _) _),mul_comm]
    exact hd (x,v)
  exact hh.trans (mul_le_mul (le_mul_of_one_le_right hD (one_le_pow₀ (one_le_bracket _)))
    (inverse_le_weight ..) (inv_nonneg.mpr (pow_nonneg (bracket_pos _).le _))
    (mul_nonneg hD (pow_nonneg (bracket_pos _).le _)))

/-- Linear part of a simultaneous change of position and velocity. -/
def displacement (ε T : ℝ) (x v : Vel) : Pulse.Param →L[ℝ] Phase :=
  let A := ContinuousLinearMap.fst ℝ (Vel →L[ℝ] Vel) Vel
  let b := ContinuousLinearMap.snd ℝ (Vel →L[ℝ] Vel) Vel
  let L (z : Vel) := (ContinuousLinearMap.apply ℝ Vel z).comp A
  (L x - (T / ε) • b).prod (L v + b)

/-- Affine representation of the transformed datum. -/
theorem transform_affine (ε T : ℝ) (g : Gas) (x v : Vel) :
    Pulse.transform ε T g x v =
      fun p => Function.uncurry (g 0) ((x,v) + displacement ε T x v p) := by
  funext p
  change g 0 (x + p.1 x - (T/ε) • p.2) (v + p.1 v + p.2) =
    g 0 (x + (p.1 x - (T/ε) • p.2)) (v + (p.1 v + p.2))
  rw [add_sub_assoc,add_assoc]

/-- At bounded positions each derivative costs at most one velocity bracket. -/
theorem norm_displacement (ε T : ℝ) (hx : ‖x‖ ≤ R) (v : Vel) :
    ‖displacement ε T x v‖ ≤ (R + |T/ε| + 2) * bracket v := by
  have hR := (norm_nonneg _).trans hx
  have hv := bracket_pos v
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  change max ‖p.1 x - (T/ε) • p.2‖ ‖p.1 v + p.2‖ ≤ _
  rw [mul_comm _ ‖p‖]
  apply max_le
  · refine (norm_sub_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,mul_comm |T/ε|]
    refine (add_le_add ((p.1.le_opNorm x).trans <|
      mul_le_mul (norm_fst_le p) hx (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le p) (abs_nonneg _))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith : R + |T/ε| ≤ R + |T/ε| + 2)
      (le_mul_of_one_le_right (by positivity) (one_le_bracket v))) (norm_nonneg _)
  · refine (norm_add_le ..).trans ?_
    refine (add_le_add ((p.1.le_opNorm v).trans <|
      mul_le_mul (norm_fst_le p) (norm_le_bracket v) (norm_nonneg _) (norm_nonneg _))
      ((norm_snd_le p).trans <| le_mul_of_one_le_right (norm_nonneg p)
        (one_le_bracket v))).trans ?_
    rw [← mul_add, ← two_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hv.le) (norm_nonneg _)

/-- Outside the initial support the germ of the transform at the identity
is independent of the position. -/
theorem germ (ε T : ℝ) (hs : ∀ x v, R ≤ ‖x‖ → g 0 x v = M v)
    (hx : R < ‖x‖) (v : Vel) :
    Pulse.transform ε T g x v =ᶠ[𝓝 0] fun p => M (v + p.1 v + p.2) := by
  have h : Continuous (fun p : Pulse.Param => ‖x + p.1 x - (T/ε) • p.2‖) := by fun_prop
  have hz : R < ‖x + (0 : Pulse.Param).1 x - (T/ε) • (0 : Pulse.Param).2‖ := by
    simpa using hx
  filter_upwards [(h.tendsto 0).eventually (lt_mem_nhds hz)] with p hp
  exact hs _ _ hp.le

/-- Reduce the estimate on the full space to positions in a fixed larger ball. -/
theorem bounded_germ (ε T : ℝ) (hR : 0 < R) (hs : ∀ x v, R ≤ ‖x‖ → g 0 x v = M v)
    (x v : Vel) :
    ∃ y : Vel, ‖y‖ ≤ R + 1 ∧ Pulse.transform ε T g x v =ᶠ[𝓝 0] Pulse.transform ε T g y v := by
  rcases le_or_gt ‖x‖ R with hx|hx
  · exact ⟨x,hx.trans (lt_add_one R).le,EventuallyEq.rfl⟩
  let y := ((R+1)/‖x‖) • x
  have he : ‖y‖ = R+1 := by
    have h := hR.trans hx
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ h.ne']
  exact ⟨y,he.le,(germ ε T hs hx v).trans
    (germ ε T hs ((lt_add_one R).trans_eq he.symm) v).symm⟩

/-- No position weight is needed for transformed derivatives of the
regular datum. -/
theorem Rapid.joint (h : Rapid (Function.uncurry (g 0)))
    (hR : 0 < R) (hs : ∀ x v, R ≤ ‖x‖ → g 0 x v = M v) (ε T : ℝ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x v,
      ‖iteratedFDeriv ℝ m (Pulse.transform ε T g x v) 0‖ ≤ D * weight ε T 0 x v := by
  obtain ⟨D,hD,hd⟩ := h.bound m (6+m)
  let K := R + 1 + |T/ε| + 2
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨D * K^m,by positivity,fun x v => ?_⟩
  obtain ⟨y,hy,he⟩ := bounded_germ ε T hR hs x v
  have hv := bracket_pos v
  have hb : ‖iteratedFDeriv ℝ m (Function.uncurry (g 0)) (y,v)‖ ≤ D / bracket v^(6+m) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hd (y,v)
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds,transform_affine]
  calc
    _ ≤ _ := Pulse.jet_affine h.smooth (displacement ε T y v) (y,v) m
    _ ≤ D / bracket v^(6+m) * (K * bracket v)^m := mul_le_mul hb
      (pow_le_pow_left₀ (norm_nonneg _) (norm_displacement ε T hy v) m)
      (by positivity) (by positivity)
    _ = D * K^m * (bracket v ^ 6)⁻¹ := by rw [pow_add,mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_le_weight ..) (by positivity)

end BoltzmannBlowup.Fluid.Classical
