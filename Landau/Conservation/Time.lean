module

public import Landau.Conservation.Moving
public import Landau.Conservation.Local
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Constancy of the moments along the moving equation

Section 4.1, (1.1) (`eq:Landau`) and (2.1) (`eq:g`). Differentiating
the phase integral in moving variables removes the transport term
exactly. This argument needs only a second velocity moment even for
energy. We then change variables back, apply Fubini and use the
collision cancellation at each position.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau

open Conservation

/-- The global moment evaluated in moving coordinates. -/
def movingMoment (ε : ℝ) (p : Invariant) (g : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  ∫ q, tested ε p (g t) q ∂volume.prod volume

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Changing back to fixed position reduces the integral of the moving
right hand side to the local collision identity. -/
theorem integral_tested_rhs (ht : t ∈ Ico (0 : ℝ) 1) (p : Invariant) :
    (∫ q, tested ε p (movingRhs ε (1 - t) (g t)) q ∂volume.prod volume) = 0 := by
  let f := tested ε p (movingRhs ε (1 - t) (g t))
  let F := fun z : Phase => f (z.1 + (1 - t) • z.2, z.2)
  have hi : Integrable F (volume.prod volume) :=
    (measurePreserving_flight_shear (1 - t)).integrable_comp_of_integrable
      (hg.integrable_tested_rhs ht p)
  rw [← integral_flight_shear (1 - t) f, integral_prod _ hi]
  have he (x : Vel) : (∫ v, F (x, v)) = 0 := by
    simp only [F, f, tested, ← collision_physical (hg.smooth _ ht)]
    exact (hg.slice ht x).collision_zero p
  simp only [he, integral_zero]

/-- Continuity of the moment all the way down to the initial endpoint. -/
theorem continuousOn_movingMoment (p : Invariant) :
    ContinuousOn (movingMoment ε p g) (Ico (0 : ℝ) 1) := by
  unfold movingMoment
  refine continuousOn_of_dominated
    (fun t ht => (hg.integrable_tested ht p).aestronglyMeasurable)
    (fun t ht => .of_forall fun q => norm_tested_le hg.pos.le (hg.moving_value_le ht q) p)
    (integrable_energyWeight.const_mul (ε * C 0)) ?_
  exact .of_forall fun q t ht => continuousWithinAt_const.mul
    (continuousWithinAt_const.mul (hg.equation ht q).continuousWithinAt)

/-- Differentiating the moving moment gives zero throughout the interior. -/
theorem movingMoment_deriv (ht : t ∈ Ioo (0 : ℝ) 1) (p : Invariant) :
    HasDerivAt (movingMoment ε p g) 0 t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  let F := fun r => tested ε p (g r)
  let F' := fun r => tested ε p (movingRhs ε (1 - r) (g r))
  have hn : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 htT
  have hmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (volume.prod volume) := by
    filter_upwards [Ico_mem_nhds ht.1 ht.2] with r hr
    exact (hg.integrable_tested hr p).aestronglyMeasurable
  have hd (q : Phase) (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (fun u => F u q) (F' r q) r := by
    have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hT⟩
    exact (((hg.equation hr' q).hasDerivAt (Ico_mem_nhds hr.1 hr'.2)).const_mul ε).const_mul
      (p.test q.2)
  have hb (q : Phase) (r : ℝ) (hr : r ∈ Ioo 0 T) :
      ‖F' r q‖ ≤ ε * (C 0 * ε * Lambda (1 - T)) * energyWeight q :=
    norm_tested_le hg.pos.le (hg.movingRhs_le hT ⟨hr.1.le, hr.2.le⟩ q) p
  rw [← hg.integral_tested_rhs ht' p]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hn hmeas
    (hg.integrable_tested ht' p) (hg.integrable_tested_rhs ht' p).aestronglyMeasurable
    (.of_forall hb) (integrable_energyWeight.const_mul _) (.of_forall hd)).2

/-- The mean value theorem yields equality with the initial moment for
every pre-focusing time, including zero. -/
theorem movingMoment_eq (ht : t ∈ Ico (0 : ℝ) 1) (p : Invariant) :
    movingMoment ε p g t = movingMoment ε p g 0 := by
  rcases ht.1.eq_or_lt with h | h
  · exact congrArg (movingMoment ε p g) h.symm
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope (movingMoment ε p g) (fun _ => 0) h
    ((hg.continuousOn_movingMoment p).mono (Icc_subset_Ico_right ht.2))
    (fun _ hc => hg.movingMoment_deriv ⟨hc.1, hc.2.trans ht.2⟩ p)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')

end Controlled
end Landau
