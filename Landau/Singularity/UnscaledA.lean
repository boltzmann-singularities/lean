module

public import Landau.Singularity.CoefficientBound
public import Landau.Diffusion.Smooth

/-!
# Differentiated diffusion bounds in unscaled coordinates

Combining the convolution estimates of §4.4 and the differentiation
theorem for the matrix gives the bounds used for both first and second
spatial derivatives of the solution.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau.Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- Spatial smoothness of a coefficient on each slice. -/
theorem smooth_A (hg : Controlled ε C g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun p => diffusion (1 - t) (g t) p i j) :=
  diffusion_smooth ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
    (hg.smooth _ ht) (fun k => ⟨C k, hg.norm k _ ht⟩) i j

/-- Bound unscaled derivatives of the matrix with at most two spatial
directions and arbitrarily many velocity directions. -/
theorem unscaled_A (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 2)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (i j : Fin 3) :
    |mixed I 1 (fun p => diffusion (1 - t) (g t) p i j) q| ≤
      coeffConst C n * coeffRate (wCount I) (1 - t) := by
  rw [mixed_diffusion_at ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩ (hg.smooth _ ht)
    (fun k => ⟨C k, hg.norm k _ ht⟩)]
  exact convolution_word hg I hI ht q i j

end Landau.Singularity
