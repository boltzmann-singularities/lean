module

public import BoltzmannBlowup.Fluid.MatrixNorm.Rate

/-!
# Gradient growth of the current and of the prescribed field

The new versions of Theorem 1 (iii), `eq:match`, are
`Matches.matrix_rate` and `RoughMatches.matrix_rate`. For both
target classes we record convergence of the gradient norms to positive
infinity, using both norm conventions. The corresponding statements
for the prescribed field itself follow from `eq:profile`. The proofs
of divergence for this field use only membership and the lower clause
of (H).
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid

open Rough CompactProfile MatrixNorm

variable {ε T : ℝ} {w : Field} {dw : Gradient} {F : Gas}

/-- The same gradient power law in the two norms for smooth slices. -/
theorem MatrixNorm.classical_rate {v : Field} (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, MemX (v t)) (hr : QuarterRate T (fun t => gradNorm (v t))) :
    QuarterRate T (fun t => homogeneous (derivative v t)) :=
  QuarterRate.matrix (a := fun t => classical (v t)) hr
    ((eventually_time hT).mono fun _ ht => finite_classical (hm _ ht))

/-- Two-sided growth of the L² norm of the Euclidean gradient matrix of
the unprojected current in part (iii). -/
theorem Matches.matrix_rate (h : Matches ε T w F) (hT : 0 < T) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
      c * (T-t) ^ (-(1:ℝ)/4) ≤ homogeneous (derivative (current ε F) t) ∧
      homogeneous (derivative (current ε F) t) ≤ C * (T-t) ^ (-(1:ℝ)/4) :=
  classical_rate hT h.mem h.rate

/-- The two-sided matrix rate for the current matching a weak target. -/
theorem RoughMatches.matrix_rate (h : RoughMatches ε T w dw F) (hT : 0 < T) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
      c * (T-t) ^ (-(1:ℝ)/4) ≤ homogeneous (derivative (current ε F) t) ∧
      homogeneous (derivative (current ε F) t) ≤ C * (T-t) ^ (-(1:ℝ)/4) :=
  classical_rate hT h.mem h.rate

/-- Divergence of the sum of the three L² column norms of the current. -/
theorem Matches.gradNorm_tendsto_atTop (h : Matches ε T w F) :
    Tendsto (fun t => gradNorm (current ε F t)) (𝓝[<] T) atTop :=
  QuarterRate.tendsto_atTop h.rate

/-- Divergence of the L² matrix norm of the current gradient. -/
theorem Matches.matrix_tendsto_atTop (h : Matches ε T w F) (hT : 0 < T) :
    Tendsto (fun t => homogeneous (derivative (current ε F) t)) (𝓝[<] T) atTop :=
  QuarterRate.tendsto_atTop (h.matrix_rate hT)

/-- Divergence of the current gradient in the column sum norm for a weak target. -/
theorem RoughMatches.gradNorm_tendsto_atTop (h : RoughMatches ε T w dw F) :
    Tendsto (fun t => gradNorm (current ε F t)) (𝓝[<] T) atTop :=
  QuarterRate.tendsto_atTop h.rate

/-- Divergence of the current gradient in the Euclidean norm for a weak target. -/
theorem RoughMatches.matrix_tendsto_atTop (h : RoughMatches ε T w dw F) (hT : 0 < T) :
    Tendsto (fun t => homogeneous (derivative (current ε F) t)) (𝓝[<] T) atTop :=
  QuarterRate.tendsto_atTop (h.matrix_rate hT)

/-- The lower clause of (H) forces divergence of the column sum norm
of the smooth prescribed profile itself. -/
theorem Profile.gradNorm_tendsto_atTop (h : Profile T w) :
    Tendsto (fun t => gradNorm (w t)) (𝓝[<] T) atTop :=
  tendsto_of_scaled_lower h.lower

/-- The lower clause of (H) forces divergence of the column sum norm
of the prescribed weak gradient. -/
theorem RoughProfile.grad_tendsto_atTop (h : RoughProfile T w dw) :
    Tendsto (fun t => grad (atTime w dw t)) (𝓝[<] T) atTop :=
  tendsto_of_scaled_lower h.lower

/-- Divergence in the Euclidean matrix norm of the prescribed weak gradient. -/
theorem RoughProfile.matrix_tendsto_atTop (h : RoughProfile T w dw) (hT : 0 < T) :
    Tendsto (fun t => homogeneous (dw t)) (𝓝[<] T) atTop :=
  homogeneous_tendsto_atTop (a := atTime w dw) h.grad_tendsto_atTop
    ((eventually_time hT).mono fun _ ht => h.mem _ ht)

/-- Divergence in the Euclidean matrix norm of the smooth target gradient. -/
theorem Profile.matrix_tendsto_atTop (h : Profile T w) (hT : 0 < T) :
    Tendsto (fun t => homogeneous (derivative w t)) (𝓝[<] T) atTop :=
  homogeneous_tendsto_atTop (a := fun t => classical (w t)) h.gradNorm_tendsto_atTop
    ((eventually_time hT).mono fun _ ht => finite_classical (h.mem _ ht))

/-- Compactness adds the upper estimate to the lower bound for a weak
target, giving the same power as for its matching current. -/
theorem RoughProfile.matrix_rate (h : RoughProfile T w dw) (hT : 0 < T) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
      c * (T-t) ^ (-(1:ℝ)/4) ≤ homogeneous (dw t) ∧
      homogeneous (dw t) ≤ C * (T-t) ^ (-(1:ℝ)/4) := by
  have hc := (weak_iff h.mem h.weak).mpr ⟨h.continuous,h.net⟩
  have hr := rate_of_scaled_bounds h.lower (hc.bounded hT h.mem h.weak)
  exact hr.matrix (a := atTime w dw) ((eventually_time hT).mono fun _ ht => h.mem _ ht)

/-- The smooth target obeys the same two-sided power law as the current. -/
theorem Profile.matrix_rate (h : Profile T w) (hT : 0 < T) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
      c * (T-t) ^ (-(1:ℝ)/4) ≤ homogeneous (derivative w t) ∧
      homogeneous (derivative w t) ≤ C * (T-t) ^ (-(1:ℝ)/4) :=
  (of_smooth h).matrix_rate hT

end BoltzmannBlowup.Fluid
