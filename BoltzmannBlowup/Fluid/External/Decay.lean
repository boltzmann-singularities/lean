module

public import BoltzmannBlowup.Fluid.External.Input
public import BoltzmannBlowup.Fluid.Hydro.Net
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Continuity on the orbit of the similarity profile

We use (1.3) from [AB] to control the profile and its spatial derivative
by fixed elements of L⁶ and L². This proves the continuity needed for
`eq:profile` along joint changes of phase and orthogonal coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {W : Field}

/-- The space used for the two changing orthogonal maps. -/
abbrev SpatialMap := Vel →L[ℝ] Vel

/-- A linear map preserving the norm at all arguments. -/
def PreservesNorm (A : SpatialMap) : Prop := ∀ x, ‖A x‖ = ‖x‖

/-- The action on the similarity profile. -/
def orbit (W : Field) (s : ℝ) (A B : SpatialMap) (x : Vel) : Vel :=
  A (W s (B x))

private theorem decays_memLp (p k : ℕ) (hp : p ≠ 0) (hpk : 3 < k*p) (C : ℝ) :
    MemLp (fun x : Vel => C / (1 + ‖x‖)^k) p volume := by
  simp_rw [div_eq_mul_inv]
  apply MemLp.const_mul
  have h : (Module.finrank ℝ Vel : ℝ) < (↑(k*p) : ℝ) := by
    simp only [Vel, finrank_euclideanSpace_fin]
    exact_mod_cast hpk
  have hi : Integrable (fun x : Vel => (1 + ‖x‖) ^ (-(↑(k*p):ℝ))) :=
    integrable_one_add_norm h
  refine (integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hp) (by simp)).mp ?_
  convert hi using 1
  funext x
  rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_natCast, Real.rpow_natCast,
    inv_pow, ← pow_mul, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- Spatial derivative of the profile in changing orthogonal coordinates. -/
theorem RotatingProfile.deriv (h : RotatingProfile W) (s : ℝ) (A B : SpatialMap) (x : Vel) :
    fderiv ℝ (orbit W s A B) x = A.comp ((fderiv ℝ (W s) (B x)).comp B) :=
  (A.hasFDerivAt.comp x ((((h.smooth s).differentiable (by simp) (B x)).hasFDerivAt).comp x
    B.hasFDerivAt)).fderiv

private theorem orbit_smooth (h : RotatingProfile W) (s : ℝ) (A B : SpatialMap) :
    ContDiff ℝ ∞ (orbit W s A B) :=
  A.contDiff.comp ((h.smooth s).comp B.contDiff)

private theorem orbit_dominated (h : RotatingProfile W) :
    ∃ G : Vel → ℝ, MemLp G 2 volume ∧
      ∀ s A B, PreservesNorm A → PreservesNorm B → ∀ i x,
        ‖spatialDerivative i (orbit W s A B) x‖ ≤ G x := by
  obtain ⟨C, -, hC⟩ := h.decay
  have hd : MemLp (fun x : Vel => C / (1 + ‖x‖)^2) 2 volume := by
    simpa using decays_memLp 2 2 (by norm_num) (by norm_num) C
  refine ⟨_, hd, fun s A B ha hb i x => ?_⟩
  rw [spatialDerivative, h.deriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ha]
  have H := (fderiv ℝ (W s) (B x)).le_opNorm (B (axis i))
  rw [hb, show ‖axis i‖ = 1 by simp [axis], mul_one] at H
  exact H.trans (by simpa only [hb x] using (hC s (B x)).2)

/-- The decay bounds imply membership in X in every orthogonal coordinate system. -/
theorem RotatingProfile.orbit_mem (h : RotatingProfile W) (s : ℝ) {A B : SpatialMap}
    (ha : PreservesNorm A) (hb : PreservesNorm B) : MemX (orbit W s A B) := by
  have hs := orbit_smooth h s A B
  refine ⟨hs, ?_, fun i => ?_⟩
  · obtain ⟨C, -, hC⟩ := h.decay
    have hd : MemLp (fun x : Vel => C / (1 + ‖x‖)) 6 volume := by
      simpa using decays_memLp 6 1 (by norm_num) (by norm_num) C
    refine hd.mono' hs.continuous.aestronglyMeasurable (.of_forall fun x => ?_)
    unfold orbit
    rw [ha]
    simpa only [hb x] using (hC s (B x)).1
  · obtain ⟨G,hG,hG'⟩ := orbit_dominated h
    have hd : Continuous (spatialDerivative i (orbit W s A B)) :=
      (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hG.mono' hd.aestronglyMeasurable (.of_forall (hG' s A B ha hb i))

/-- The original profile corresponds to the identity coordinate system. -/
theorem RotatingProfile.mem (h : RotatingProfile W) (s : ℝ) : MemX (W s) :=
  h.orbit_mem s (A := .id ℝ Vel) (B := .id ℝ Vel) (fun _ => rfl) (fun _ => rfl)

/-- Membership of (1.4) in X before time one. -/
theorem RotatingProfile.similar_mem (h : RotatingProfile W) {t : ℝ} (ht : t < 1) :
    MemX (similarFlow W t) :=
  (h.mem _).rescale (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr ht)))

/-- Closure of the norm preservation condition in operator norm. -/
theorem preservesNorm_of_limit {A : ℕ → SpatialMap} {a : SpatialMap}
    (he : ∀ n, PreservesNorm (A n)) (ha : Tendsto A atTop (𝓝 a)) : PreservesNorm a := by
  intro x
  have hd : Continuous (fun f : SpatialMap => ‖f x‖) :=
    (continuous_id.clm_apply continuous_const).norm
  exact tendsto_nhds_unique ((hd.tendsto a).comp ha)
    (tendsto_const_nhds.congr' (.of_forall fun n => (he n x).symm))

/-- Joint continuity of the orbit map with values in X. -/
theorem RotatingProfile.orbit_limit (h : RotatingProfile W)
    {A B : ℕ → SpatialMap} {s : ℕ → ℝ} {a b : SpatialMap} {c : ℝ}
    (hA : ∀ n, PreservesNorm (A n)) (hB : ∀ n, PreservesNorm (B n))
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) (hs : Tendsto s atTop (𝓝 c)) :
    XLimit (fun n => orbit W (s n) (A n) (B n)) atTop (orbit W c a b) := by
  refine xLimit_of_dominated (h.orbit_mem c (preservesNorm_of_limit hA ha)
    (preservesNorm_of_limit hB hb))
    (.of_forall fun n => h.orbit_mem _ (hA n) (hB n)) ?_ ?_
  · intro i
    obtain ⟨G,hG,hG'⟩ := orbit_dominated h
    exact ⟨G,hG,.of_forall fun n => hG' _ _ _ (hA n) (hB n) i⟩
  · intro i x
    have hd : Continuous (fun z : ℝ × SpatialMap × SpatialMap =>
        spatialDerivative i (orbit W z.1 z.2.1 z.2.2) x) := by
      simp only [spatialDerivative, h.deriv, ContinuousLinearMap.comp_apply]
      refine continuous_snd.fst.clm_apply (Continuous.clm_apply ?_
        (continuous_snd.snd.clm_apply continuous_const))
      exact h.gradient.comp (continuous_fst.prodMk (continuous_snd.snd.clm_apply continuous_const))
    exact (hd.tendsto (c,a,b)).comp (hs.prodMk_nhds (ha.prodMk_nhds hb))

end BoltzmannBlowup.Fluid
