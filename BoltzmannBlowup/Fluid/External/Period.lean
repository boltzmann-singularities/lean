module

public import BoltzmannBlowup.Fluid.External.Decay

/-!
# Reduction of phase to a compact interval

For the compactness argument in `eq:profile` an arbitrary number of
periods can be removed from similarity time. We keep both orthogonal
coordinate maps in the closed operator ball, including reflections.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {W : Field}

/-- An isometry in the closed unit ball of linear maps. -/
theorem PreservesNorm.mem_ball {A : SpatialMap} (h : PreservesNorm A) :
    A ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact A.opNorm_le_bound zero_le_one fun x => by rw [h, one_mul]

private theorem remove_periods {S : ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}
    (hR : ∀ s x, W (s+S) x = R (W s (R.symm x))) (n : ℕ) :
    ∃ A B : SpatialMap, PreservesNorm A ∧ PreservesNorm B ∧
      ∀ s, W (s+n*S) = orbit W s A B := by
  induction n with
  | zero =>
    exact ⟨.id ℝ Vel, .id ℝ Vel, fun _ => rfl, fun _ => rfl, fun s => by simp; rfl⟩
  | succ n ih =>
    obtain ⟨A,B,hA,hB,H⟩ := ih
    let R₁ := R.toContinuousLinearEquiv.toContinuousLinearMap
    let R₂ := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨R₁.comp A, B.comp R₂, fun x => ?_, fun x => ?_, fun s => ?_⟩
    · exact (R.norm_map _).trans (hA x)
    · exact (hB _).trans (R.symm.norm_map x)
    · funext x
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hR, H]
      rfl

/-- Reduce the base phase while retaining equality for every observation time. -/
theorem RotatingProfile.reduce (h : RotatingProfile W) :
    ∃ S > (0 : ℝ), ∀ t ≥ (0:ℝ), ∃ θ ∈ Icc 0 S, ∃ A B : SpatialMap,
      PreservesNorm A ∧ PreservesNorm B ∧ ∀ s, W (t-s) = orbit W (θ-s) A B := by
  obtain ⟨S,hS,R,hR⟩ := h.period
  refine ⟨S,hS, fun t ht => ?_⟩
  let n := ⌊t/S⌋₊
  obtain ⟨A,B,hA,hB,H⟩ := remove_periods hR n
  refine ⟨t-n*S, ⟨?_,?_⟩, A,B,hA,hB, fun s => ?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hS).mp (Nat.floor_le (div_nonneg ht hS.le)))
  · have hh := (div_lt_iff₀ hS).mp (Nat.lt_floor_add_one (t/S))
    unfold n
    linarith
  · rw [← H]
    congr 1
    ring

/-- Along a subsequence of phase shifts the orbit converges at all converging offsets. -/
theorem RotatingProfile.subsequence (h : RotatingProfile W) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s : ℝ, ∃ v : Vel → Vel,
      ∀ (ψ : ℕ → ℕ) (σ : ℕ → ℝ), Tendsto ψ atTop atTop → Tendsto σ atTop (𝓝 s) →
        XLimit (fun n => W (t (φ (ψ n)) - σ n)) atTop v := by
  obtain ⟨S, -, H⟩ := h.reduce
  choose θ hθ A B hA hB he using fun n => H _ (ht n)
  have hc := (isCompact_Icc (a := 0) (b := S)).prod
    ((isCompact_closedBall (0 : SpatialMap) 1).prod (isCompact_closedBall (0 : SpatialMap) 1))
  obtain ⟨⟨c,a,b⟩, -,φ, hφ, ht⟩ := hc.tendsto_subseq (x := fun n => (θ n,A n,B n))
    (fun n => ⟨hθ n, (hA n).mem_ball, (hB n).mem_ball⟩)
  refine ⟨φ,hφ,fun s => ⟨orbit W (c-s) a b, fun ψ σ hψ hσ => ?_⟩⟩
  simp only [he]
  exact h.orbit_limit (fun n => hA (φ (ψ n))) (fun n => hB (φ (ψ n)))
    (ht.snd_nhds.fst_nhds.comp hψ) (ht.snd_nhds.snd_nhds.comp hψ) ((ht.fst_nhds.comp hψ).sub hσ)

end BoltzmannBlowup.Fluid
