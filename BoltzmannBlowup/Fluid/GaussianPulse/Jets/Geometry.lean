module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Step

/-!
# Bounded parameters for both angular factors

For the derivative estimate following `eq:data` (3.6), the polynomial
transverse coordinate is $|u|^2 y-(y\cdot u)u$ for the varying direction
$u$. Its increment contains the large position only through the bounded
product of the position and the turn. The same holds for the increment
of the axial scalar product.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Unit direction, turn times position, turn, and position scale. -/
abbrev Geometry := Phase × (ℝ × ℝ)

/-- The four parameters entering the angular increments. -/
def geometry (n : ℕ) (p : Phase) : Geometry :=
  ((unit p,turn n p • p.1),turn n p,width n p)

/-- The varying direction in the local model. -/
def direction (g : Geometry) (q : Phase) := g.1.1 + g.2.1 • q.2

/-- Increment of the scalar product before dividing by the speed. -/
def along (g : Geometry) (q : Phase) : ℝ :=
  ⟪g.1.2,q.2⟫ + g.2.2 * ⟪q.1,direction g q⟫

/-- Increment of the polynomial projection, in bounded parameters. -/
def across (g : Geometry) (q : Phase) : Vel :=
  (⟪g.1.1,q.2⟫ + ⟪q.2,direction g q⟫) • g.1.2 -
    ⟪g.1.2,g.1.1⟫ • q.2 - ⟪g.1.2,q.2⟫ • direction g q +
    g.2.2 • wedge (direction g q) q.1

variable {n : ℕ} {p : Phase}

/-- The parameters lie in a fixed compact ball. -/
theorem geometry_le (h : speed n/2 ≤ ‖p.2‖) : ‖geometry n p‖ ≤ 4 := by
  simp only [geometry,Prod.norm_def,unit_norm h,Real.norm_of_nonneg (width_pos n p).le]
  exact max_le (max_le (by norm_num) ((turn_mul_le h).trans (by norm_num)))
    (max_le ((turn_le h).trans (by norm_num)) ((width_le n p).trans (by norm_num)))

/-- The polynomial coordinate in the initial unit direction is the projection. -/
theorem wedge_unit (h : speed n/2 ≤ ‖p.2‖) :
    wedge (unit p) p.1 = transverse p.2 p.1 := by
  rw [wedge_eq,unit_norm h,one_pow,one_smul,unit,
    transverse_smul (inv_pos.mpr (velocity_ne h))]

/-- At the initial point the scalar product gives the axial coordinate. -/
theorem inner_unit (p : Phase) : ⟪p.1,unit p⟫ = axial p.2 p.1 := by
  rw [unit,real_inner_smul_right,axial,div_eq_inv_mul]

/-- The axial increment recovers the scalar product exactly. -/
theorem along_eq (n : ℕ) (p q : Phase) :
    ⟪(vary n p q).1,shifted n p q⟫ = ⟪p.1,unit p⟫ + along (geometry n p) q := by
  simp only [vary_eq,along,geometry,direction,shifted,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

private theorem wedge_shift (u y b : Vel) (t : ℝ) :
    wedge (u+t • b) y = wedge u y +
      ((⟪u,b⟫ + ⟪b,u+t • b⟫) • (t • y) -
        ⟪t • y,u⟫ • b - ⟪t • y,b⟫ • (u+t • b)) := by
  simp only [wedge,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    add_smul,smul_add,smul_smul]
  module

/-- The polynomial transverse increment is exact. -/
theorem across_eq (n : ℕ) (p q : Phase) :
    wedge (shifted n p q) (vary n p q).1 = wedge (unit p) p.1 + across (geometry n p) q := by
  have ha (w x y : Vel) : wedge w (x+y) = wedge w x + wedge w y := by
    rw [wedge,wedge,wedge,inner_add_left,smul_add,add_smul]
    abel
  rw [vary_eq,ha,wedge_smul]
  change wedge (unit p + turn n p • q.2) p.1 + _ = _
  rw [wedge_shift,add_assoc]
  rfl

/-- The shifted direction remains nonzero near the base point. -/
theorem shifted_ne (h : speed n/2 ≤ ‖p.2‖) : ∀ᶠ q in 𝓝 0, 0 < ‖shifted n p q‖ := by
  have hc : Continuous (fun q => ‖shifted n p q‖) := by unfold shifted; fun_prop
  exact (hc.tendsto _).eventually (lt_mem_nhds (by simp [shifted,unit_norm h]))

/-- Changing the length of the direction leaves the axial coordinate unchanged. -/
theorem axial_shifted (h : speed n/2 ≤ ‖p.2‖) (q : Phase) :
    axial (shifted n p q) (vary n p q).1 = axial (vary n p q).2 (vary n p q).1 := by
  have hu := inv_pos.mpr (velocity_ne h)
  rw [shifted_eq,axial,axial,real_inner_smul_right,norm_smul_of_nonneg hu.le,
    mul_div_mul_left _ _ hu.ne']

/-- A scalar product written using the signed axial distance. -/
theorem inner_axial (y z : Vel) : ⟪y,z⟫ = axial z y * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [axial,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
