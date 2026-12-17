module

public import Landau.Joint.Regular
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Algebra of the slab estimates

For the time differentiation of (2.1) (`eq:g`) in §3, we close
`Regular` under the operations in the equation. The bilinear rule is
proved for vector-valued functions, so the derivative itself uses
the very same rule.
-/

@[expose] public section

noncomputable section
open Set

namespace Landau.Joint.Regular

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {w : Phase → ℝ} {m : ℕ} {f g : Space → E}

/-- Zero satisfies every estimate at each order. -/
theorem zero : Regular m w (fun _ => (0 : E)) := by
  induction m generalizing E with
  | zero => exact base continuousOn_const Growth.zero
  | succ m ih => exact step Growth.zero (fun z _ => hasFDerivWithinAt_const _ z _) ih

/-- Constant functions have polynomial growth with all derivatives. -/
theorem const (c : E) : Regular m 1 (fun _ => c) := by
  have hb : Growth 1 (fun _ => c) := .of_bound (norm_nonneg c) (fun _ _ => le_rfl)
  cases m with
  | zero => exact base continuousOn_const hb
  | succ m => exact step hb (fun z _ => hasFDerivWithinAt_const c z _) zero

/-- Pointwise addition preserves the estimates. -/
theorem add (hf : Regular m w f) (hg : Regular m w g) :
    Regular m w (fun z => f z + g z) := by
  induction m generalizing E with
  | zero => exact base (hf.cont.continuousOn.add hg.cont.continuousOn) (hf.growth.add hg.growth)
  | succ m ih =>
    exact step (hf.growth.add hg.growth) (fun z hz => (hf.hasDeriv z hz).add (hg.hasDeriv z hz))
      (ih hf.deriv hg.deriv)

/-- Finite sums, including the sums over the products of a mixed word. -/
theorem sum {ι : Type} {u : ι → Space → E} (s : Finset ι)
    (hu : ∀ i ∈ s, Regular m w (u i)) : Regular m w (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- Bilinear products with the prescribed weight on the second factor. -/
theorem bilinear {h : Space → F} (hf : Regular m 1 f) (hh : Regular m w h)
    (B : E →L[ℝ] F →L[ℝ] G) : Regular m w (fun z => B (f z) (h z)) := by
  induction m generalizing E F G with
  | zero =>
    exact base ((B.continuous.comp_continuousOn hf.cont.continuousOn).clm_apply
      hh.cont.continuousOn) (hf.growth.bilinear hh.growth B)
  | succ m ih =>
    exact step (hf.growth.bilinear hh.growth B)
      (fun z hz => B.hasFDerivWithinAt_of_bilinear (hf.hasDeriv z hz) (hh.hasDeriv z hz))
      ((ih hf.lower hh.deriv (B.precompR Space)).add (ih hf.deriv hh.lower (B.precompL Space)))

/-- Apply a fixed linear map, for example to reconstruct a differential
from its coordinate functions. -/
theorem postcomp (hf : Regular m w f) (L : E →L[ℝ] F) :
    Regular m w (fun z => L (f z)) :=
  (const L).bilinear hf (ContinuousLinearMap.id ℝ _)

/-- Multiplication of scalar fields. -/
theorem mul {a b : Space → ℝ} (ha : Regular m 1 a) (hb : Regular m w b) :
    Regular m w (fun z => a z * b z) :=
  ha.bilinear hb (ContinuousLinearMap.mul ℝ ℝ)

/-- Multiplication by a constant. -/
theorem const_mul {a : Space → ℝ} (ha : Regular m w a) (c : ℝ) :
    Regular m w (fun z => c * a z) := (const c).mul ha

/-- The factor s in the direction Y and in the translation. -/
theorem remaining : Regular m 1 (fun z => 1 - z.1) := by
  have hb : Growth 1 (fun z => 1 - z.1) := by
    refine .of_bound zero_le_one (fun z hz => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hz.1.2.le)]
    exact sub_le_self _ hz.1.1
  cases m with
  | zero => exact base (by fun_prop) hb
  | succ m =>
    exact step hb (fun _ _ => hasFDerivWithinAt_fst.const_sub (1 : ℝ))
      (const (-(ContinuousLinearMap.fst ℝ ℝ Phase)))

end Landau.Joint.Regular
