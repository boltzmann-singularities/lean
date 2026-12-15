module

public import BoltzmannBlowup.Fluid.Regular.VelocityFields

/-!
# The physical collision operator in relative coordinates

For `sec:regular`, the signed quadratic collision in physical coordinates
is the difference of the two pair averages. This gives continuity of the
time derivative on each characteristic and a form of the collision
operator closed under phase and time differentiation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Regular (Split outgoing incoming)

namespace BoltzmannBlowup.Fluid.Regular

/-- Physical collision field expressed through pair averages. -/
def signed (U : Material) : Material := fun t z =>
  average outgoing U U t z - average incoming U U t z

/-- Outgoing pair average in physical coordinates. -/
theorem average_gain (U V : Material) (t : ℝ) (z : Phase) :
    average outgoing U V t z =
      Qplus (fun u => U t (z.1,u)) (fun u => V t (z.1,u)) z.2 := by
  have he (p : CollisionSpace) : pairTerm outgoing U V t z p =
      QplusTerm (fun u => U t (z.1,u)) (fun u => V t (z.1,u)) z.2 (z.2+p.1,p.2) := by
    rcases z with ⟨x,v⟩
    simp only [pairTerm,outgoing,Prod.mk_add_mk,add_zero,translate_postV,
      translate_postW,QplusTerm]
  simp only [average,he,translate_collision,Qplus]

/-- Incoming pair average in physical coordinates. -/
theorem average_loss (U V : Material) (t : ℝ) (z : Phase) :
    average incoming U V t z = U t z * mass (fun u => V t (z.1,u)) := by
  have he (p : CollisionSpace) : pairTerm incoming U V t z p =
      U t z * V t (z.1,z.2+p.1) := by
    rcases z with ⟨x,v⟩
    simp only [pairTerm,incoming,Prod.mk_add_mk,add_zero]
  simp only [average,he,integral_const_mul]
  change U t z * (∫ p : CollisionSpace, V t (z.1,z.2+p.1)
    ∂(volume : Measure Vel).prod scattering) = _
  rw [integral_fun_fst (fun u => V t (z.1,z.2+u)),probReal_univ,one_smul,
    integral_add_left_eq_self (fun u => V t (z.1,u)),mass]

/-- The signed pair average is the quadratic physical collision operator. -/
theorem signed_eq (U : Material) (t : ℝ) (z : Phase) :
    signed U t z = Q (fun u => U t (z.1,u)) (fun u => U t (z.1,u)) z.2 := by
  rw [signed,average_gain,average_loss,Q]
  ring

/-- The physical collision operator preserves continuous rapid velocity decay. -/
theorem VelocityField.signed {S : ℝ} {U : Material} (hu : VelocityField S U) :
    VelocityField S (signed U) := by
  unfold BoltzmannBlowup.Fluid.Regular.signed
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (hu.average hu outgoing).add ((hu.average hu incoming).scale (-1))

end BoltzmannBlowup.Fluid.Regular
