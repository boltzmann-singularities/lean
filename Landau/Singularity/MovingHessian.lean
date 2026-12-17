module

public import Landau.Singularity.IncomingVelocity
public import Landau.Singularity.FineRhs
public import Landau.Singularity.ScaleLimits
public import Landau.Singularity.TraceLimit

/-!
# The Y Hessian at zero velocity

Equation `eq:curv`. The difference between the Y and Z Hessians tends
to zero uniformly in space on v=0. At x=0, rotation invariance makes
each of these Hessians exactly scalar.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}
variable {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → Vel}

/-- Squeeze by an eventual bound on the absolute value. -/
theorem tendsto_zero_of_abs_le {f F : α → ℝ} (h : Tendsto F l (𝓝 0))
    (hf : ∀ᶠ a in l, |f a| ≤ F a) : Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => abs_nonneg _) hf

/-- Decompose each Y direction as a velocity derivative and a scaled spatial one. -/
theorem yDir_unscaled (s : ℝ) (i : Fin 3) :
    yDir s i = dir 1 (false, i) + s • dir 1 (true, i) := by
  ext <;> simp [dir, yDir]

/-- Term-by-term expansion of the velocity Hessian. -/
theorem Y2_expand (s : ℝ) (F : Phase → ℝ) (i j : Fin 3) (q : Phase) :
    Y2 s F i j q =
      mixed (zz i j) 1 F q + s * mixed (pairWord (true, i) (false, j)) 1 F q +
      s * mixed (pairWord (false, i) (true, j)) 1 F q + s ^ 2 * mixed (xx i j) 1 F q := by
  simp only [Y2, yDir_unscaled, zz, xx, mixed_pair, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Expanding the velocity Hessian after any fixed differentiating word. -/
theorem mixed_Y2 (I : Word n) (s : ℝ) {F : Phase → ℝ} (hf : ContDiff ℝ ∞ F)
    (i j : Fin 3) :
    mixed I 1 (Y2 s F i j) = Y2 s (mixed I 1 F) i j := mixed_hessian I 1 _ _ hf

/-- Retaining the scaled powers of time kills all spatial errors in
the local bounds at fixed v. -/
theorem tendsto_scaled_local {j : ℕ} (hj : 1 ≤ j) (v : Vel) :
    Tendsto (fun s : ℝ => s ^ j * localGrowth j s v) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun s : ℝ => s ^ j) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hj)] using
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).pow j
  have h := (hp.mul_const (D (bracket v) ^ j)).add
    (tendsto_Lambda_pow_mul_rpow 2 zero_lt_one)
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hk : s ^ j = s * s ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  rw [localGrowth, ite_eq_right (Nat.ne_of_gt hj), rpow_one, mul_add,
    ← mul_assoc, show s ^ j * (s ^ (j - 1))⁻¹ = s by
      rw [hk, mul_assoc, mul_inv_cancel₀ (pow_pos hs' _).ne', mul_one], mul_comm s]

/-- The local derivative error vanishes at v=0, with no restriction on x. -/
theorem tendsto_scaled_mixed (hg : Controlled ε C g) (I : Word n) (hI : 1 ≤ wCount I)
    (ht : Tendsto t l (𝓝[<] 1)) (x : α → Vel) :
    Tendsto (fun a => (1 - t a) ^ wCount I * mixed I 1 (g (t a)) (x a, 0)) l (𝓝 0) := by
  have h := ((tendsto_scaled_local hI 0).comp (tendsto_remaining_time.comp ht)).const_mul
    (localGConst C n)
  rw [mul_zero] at h
  refine tendsto_zero_of_abs_le h ?_
  filter_upwards [ht.eventually eventually_preFocus] with a ha
  have hs := sub_pos.mpr ha.2
  have hp : P (x a) 0 ≤ 1 := (P_le_B _ _).trans (B_le_one (one_le_bracket _))
  have hq := (hg.local_g I ha (x a, 0)).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (localGConst_nonneg hg n) hp) (localGrowth_pos _ hs _).le)
  rw [abs_mul, abs_of_pos (pow_pos hs _)]
  exact (mul_le_mul_of_nonneg_left hq (pow_pos hs _).le).trans_eq (mul_left_comm _ _ _)

/-- The Y and Z Hessians differ by a quantity tending to zero at v=0. -/
theorem tendsto_Y2_sub_zz (hg : Controlled ε C g)
    (ht : Tendsto t l (𝓝[<] 1)) (x : α → Vel) (i j : Fin 3) :
    Tendsto (fun a => Y2 (1 - t a) (g (t a)) i j (x a, 0) -
      mixed (zz i j) 1 (g (t a)) (x a, 0)) l (𝓝 0) := by
  have h₁ := tendsto_scaled_mixed hg (pairWord (true, i) (false, j)) (by simp [cost]) ht x
  have h₂ := tendsto_scaled_mixed hg (pairWord (false, i) (true, j)) (by simp [cost]) ht x
  have h₃ := tendsto_scaled_mixed hg (xx i j) (by simp) ht x
  have h := (h₁.add h₂).add h₃
  simp only [count_pair, cost, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add,
    count_xx, pow_one] at h
  refine h.congr fun a => ?_
  rw [Y2_expand]
  ring

/-- The unscaled velocity Hessian at the centre is scalar by symmetry. -/
theorem zz_scalar (hg : Controlled ε C g) (hr : RotationInvariant g)
    {r : ℝ} (ht : r ∈ Ico (0 : ℝ) 1) (i j : Fin 3) :
    mixed (zz i j) 1 (g r) 0 = if i = j then mixed (zz 0 0) 1 (g r) 0 else 0 := by
  have h := radial_hessian_entry (vel_radial hr ht) (vel_smooth (hg.smooth r ht)) i j
  rw [vel_hessian (hg.smooth r ht), vel_hessian (hg.smooth r ht)] at h
  rw [mixed_zz, mixed_zz]
  exact h

/-- The same symmetry holds for the exact Y Hessian before taking limits. -/
theorem Y2_scalar (hg : Controlled ε C g) (hr : RotationInvariant g)
    {r : ℝ} (ht : r ∈ Ico (0 : ℝ) 1) (s : ℝ) (i j : Fin 3) :
    Y2 s (g r) i j 0 = if i = j then Y2 s (g r) 0 0 0 else 0 := by
  have hF : Function.IsRadial (fun v : Vel => g r (0 + s • v, v)) := by
    rw [Function.isRadial_iff_comp_linearIsometryEquiv]
    intro Q
    funext v
    simpa using hr r ht Q (s • v) v
  have h := radial_hessian_entry hF (velocity_slice_smooth (hg.smooth r ht) 0 s) i j
  rw [velocity_slice_hessian (hg.smooth r ht), velocity_slice_hessian (hg.smooth r ht),
    smul_zero, zero_add] at h
  exact h

/-- At the centre the diffusion term is exactly the product of the trace
and a single velocity second derivative. -/
theorem diffuse_center (hg : Controlled ε C g) (hr : RotationInvariant g)
    {r : ℝ} (ht : r ∈ Ico (0 : ℝ) 1) (s : ℝ) (A : Mat) :
    diffuse s A (g r) 0 = A.trace * Y2 s (g r) 0 0 0 := by
  change (∑ i, ∑ j, A i j * Y2 s (g r) i j 0) = _
  calc
    _ = ∑ i, ∑ j, A i j * (if i = j then Y2 s (g r) 0 0 0 else 0) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (A i j * ·) (Y2_scalar hg hr ht s i j)
    _ = _ := by simp [mul_ite, Matrix.trace, Finset.sum_mul]

end Landau.Singularity
