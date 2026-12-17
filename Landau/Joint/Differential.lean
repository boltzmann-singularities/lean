module

public import Landau.Joint.Spatial

/-!
# Joint differentials from fixed spatial words

For the final time regularity assertion of §3, combine the time
derivative of a word with the six spatial derivatives of the same word.
The mean value estimate in the spatial variable gives the joint
differential even at t = 0. In the time component the directions of
the word are held fixed, as required for (3.2) (`eq:rhs`).
-/

@[expose] public section

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

namespace Landau.Joint

open Bernstein

/-- Continuous linear form corresponding to one phase coordinate. -/
def coordinate (d : Direction) : Phase →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) d.2).comp
    (if d.1 then ContinuousLinearMap.fst ℝ Vel Vel else ContinuousLinearMap.snd ℝ Vel Vel)

/-- Coordinate evaluation in the fixed basis. -/
theorem coordinate_apply (d : Direction) (v : Phase) : coordinate d v = phaseCoord v d := by
  unfold coordinate phaseCoord
  split <;> rfl

/-- Reconstruction of a continuous phase differential from its six entries. -/
theorem reconstruct (A : Phase →L[ℝ] ℝ) :
    A = ∑ d : Direction, A (dir 1 d) • coordinate d := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    A v = A (∑ d, phaseCoord v d • dir 1 d) := by rw [sum_phaseCoord_smul_dir]
    _ = _ := by simp only [map_sum, map_smul, sum_apply, smul_apply, coordinate_apply,
      smul_eq_mul, mul_comm]

/-- Joint estimates for the spatial Fréchet derivative of a word. -/
theorem Spatial.deriv {m n : ℕ} {w : Phase → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Spatial m w g) (I : Word n) :
    Regular m w (fun z => fderiv ℝ (mixed I 1 (g z.1)) z.2) := by
  have hs := Regular.sum Finset.univ fun d _ =>
    (hg.word (prepend d I)).postcomp (ContinuousLinearMap.toSpanSingleton ℝ (coordinate d))
  refine hs.congr ?_
  intro z hz
  rw [reconstruct (fderiv ℝ (mixed I 1 (g z.1)) z.2)]
  exact Finset.sum_congr rfl fun d _ => by
    rw [mixed_cons d I 1 (hg.smooth _ hz.1)]
    rfl

/-- Combine the separate time and space derivatives. Only the spatial
derivative needs joint continuity for this step. -/
theorem hasDeriv_joint {u : ℝ → Phase → ℝ} {v : Space → ℝ} {D : Space → Phase →L[ℝ] ℝ}
    (ht : ∀ z ∈ domain, HasDerivWithinAt (fun r => u r z.2) (v z) (Ico 0 1) z.1)
    (hx : ∀ z ∈ domain, HasFDerivAt (u z.1) (D z) z.2)
    (hc : ContinuousOn D domain) (z : Space) (hz : z ∈ domain) :
    HasFDerivWithinAt (fun p : Space => u p.1 p.2)
      (v z • ContinuousLinearMap.fst ℝ ℝ Phase +
        (D z).comp (ContinuousLinearMap.snd ℝ ℝ Phase)) domain z := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (hc z hz) (ε / 2) hε'
  have hd := (ht z hz).comp_hasFDerivWithinAt (𝕜 := ℝ) z (hasFDerivWithinAt_fst (𝕜 := ℝ))
    (show MapsTo Prod.fst domain (Ico 0 1) from mapsTo_fst_prod)
  filter_upwards [hd.isLittleO.bound hε', self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)] with y hy hy' hyr
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hyr
  let f : Phase → ℝ := fun p => u y.1 p - D z p
  have h₁ (p : Phase) (_ : p ∈ ball z.2 δ) :
      HasFDerivWithinAt f (D (y.1, p) - D z) (ball z.2 δ) p :=
    ((hx (y.1, p) ⟨hy'.1, mem_univ _⟩).sub (D z).hasFDerivAt).hasFDerivWithinAt
  have h₂ (p : Phase) (hp : p ∈ ball z.2 δ) : ‖D (y.1, p) - D z‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (hb (x := (y.1, p)) ⟨hy'.1, mem_univ _⟩
      (by rw [Prod.dist_eq]; exact max_lt hyr.1 hp)).le
  have h₃ := (convex_ball z.2 δ).norm_image_sub_le_of_norm_hasFDerivWithin_le h₁ h₂
    (mem_ball_self hδ) (show y.2 ∈ ball z.2 δ from hyr.2)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (norm_snd_le (y - z)) hε'.le)
  have he : u y.1 y.2 - u z.1 z.2 -
      (v z • ContinuousLinearMap.fst ℝ ℝ Phase +
        (D z).comp (ContinuousLinearMap.snd ℝ ℝ Phase)) (y - z) =
      (u y.1 z.2 - u z.1 z.2 - (v z • ContinuousLinearMap.fst ℝ ℝ Phase) (y - z)) +
      (f y.2 - f z.2) := by
    simp only [f, add_apply, ContinuousLinearMap.comp_apply,
      show ∀ p : Space, (ContinuousLinearMap.snd ℝ ℝ Phase) p = p.2 from fun _ => rfl,
      map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hy h₄).trans_eq (by ring))

/-- One more order of joint regularity follows if the two partial
derivatives are regular to the preceding order. -/
theorem regular_succ {m : ℕ} {w : Phase → ℝ} {u : ℝ → Phase → ℝ}
    {v : Space → ℝ} {D : Space → Phase →L[ℝ] ℝ}
    (hb : Growth w (fun z => u z.1 z.2))
    (ht : ∀ z ∈ domain, HasDerivWithinAt (fun r => u r z.2) (v z) (Ico 0 1) z.1)
    (hx : ∀ z ∈ domain, HasFDerivAt (u z.1) (D z) z.2)
    (hv : Regular m w v) (hD : Regular m w D) :
    Regular (m + 1) w (fun z => u z.1 z.2) :=
  .step hb (hasDeriv_joint ht hx hD.cont.continuousOn)
    ((hv.postcomp (ContinuousLinearMap.toSpanSingleton ℝ
      (ContinuousLinearMap.fst ℝ ℝ Phase))).add
      (hD.postcomp ((ContinuousLinearMap.compL ℝ Space Phase ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ Phase))))

end Landau.Joint
