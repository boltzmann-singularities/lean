module

public import BoltzmannSoft.Plane.Data.Analytic
public import BoltzmannSoft.Plane.Mild.Radial
public import BoltzmannSoft.Angular.Critical

/-!
# Logarithmic growth of radial mass

Remark 4 on dimension two. Section 2.2, `eq:log` (2.6). Specialise the comparison
of critical powers in `Critical.profile_annulus` and `Critical.profile_exterior`
to the soft kernel. Inside 2 ≤ r ≤ 1/|1−t| the logarithmic correction is retained.
The Gaussian accounts for the exterior.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace BoltzmannSoft.Plane.AngularLog

/-- The soft power and the polynomial part of B give a critical
tail without any loss in the logarithmic power. -/
theorem profile_annulus (k : Kernel) {R : ℝ} {u : Vel} (h : ‖u‖ ∈ Icc 2 R) :
    ‖u‖ ^ k.γ * profile k u ≤ Critical.annulus 2 R ‖u‖ :=
  Critical.profile_annulus h (norm_le_bracket u) (degree_pos k) (by simp [degree])

/-- The simpler polynomial estimate suffices outside the transition radius. -/
theorem profile_exterior (k : Kernel) {u : Vel} (hu : 0 < ‖u‖) :
    ‖u‖ ^ k.γ * profile k u ≤ 1 / ‖u‖ ^ 2 :=
  Critical.profile_exterior hu (norm_le_bracket u) (degree_pos k) (by simp [degree])
    (one_le_profile_log u)

end BoltzmannSoft.Plane.AngularLog
