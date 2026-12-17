module

public import Landau.Construction.Delay
public import Landau.Kernel.Transport
public import Landau.Bernstein.Words
public import Mathlib.Algebra.Order.Star.Real

/-!
# Positivity and the zeroth coefficient estimate

The comparison with P in §2.2 (`eq:coeff`) gives finiteness of the
potential and the matrix entries. A square cut-off preserves positive
semidefiniteness even at points where it vanishes. The bound for
`form_diffusion_le` retains the dissipation used in (`eq:CS`).
-/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Landau

variable {s N : ℝ} {k : ℕ} {h : Phase → ℝ}

/-- Dropping orders from a word estimate. -/
theorem NormBound.lower (hh : NormBound k s N h) {l : ℕ} (hl : l ≤ k) : NormBound l s N h :=
  fun _ hm => hh (hm.trans hl)

/-- The empty word controls the profile itself. -/
theorem NormBound.zero (hh : NormBound k s N h) (p : Phase) :
    |h p| ≤ N * P p.1 p.2 := by
  simpa [wCount, weight] using hh (Nat.zero_le _) Fin.elim0 p

/-- The constant in any nonempty collection of word estimates is nonnegative. -/
theorem NormBound.nonneg (hh : NormBound k s N h) : 0 ≤ N :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hh.zero 0)) (P_pos _ _)

/-- The profile majorant makes the Coulomb potential finite at any point of
positive remaining time. -/
theorem NormBound.hasPotential (hh : NormBound k s N h) (hs : 0 < s)
    (hm : Measurable h) (q : Phase) : HasPotential (h ∘ shift s q) := by
  refine ((coulomb_integrable hs q.1 q.2).const_mul N).mono'
    (measurable_norm.inv.mul (hm.comp (continuous_shift _ _).measurable)).aestronglyMeasurable ?_
  refine .of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹)]
  exact (mul_le_mul_of_nonneg_left (hh.zero (shift s q u)) (by positivity : 0 ≤ ‖u‖⁻¹)).trans_eq
    (mul_left_comm _ _ _)

/-- Diffusion is positive semidefinite, without assuming strict positivity. -/
theorem diffusion_posSemidef (hs : 0 < s) (hm : Measurable h)
    (hh : NormBound k s N h) (hp : 0 ≤ h) (q : Phase) : (diffusion s h q).PosSemidef :=
  average_posSemidef (hh.hasPotential hs hm q)
    (hm.comp (continuous_shift _ _).measurable) fun _ => hp _

/-- Pointwise positivity also holds after multiplying by the square of the cut-off. -/
theorem cutMatrix_posSemidef (hs : 0 < s) (hm : Measurable h) (hn : NormBound 0 s N h)
    (hp : 0 ≤ h) (χ : Phase → ℝ) (q : Phase) : (cutMatrix χ s h q).PosSemidef :=
  (diffusion_posSemidef hs hm hn hp q).smul (sq_nonneg _)

/-- Size of the matrix quadratic form in the undifferentiated coefficient. -/
theorem form_diffusion_le (hs : 0 < s) (hm : Measurable h) (hh : NormBound k s N h)
    (hp : 0 ≤ h) (q : Phase) (x : Vel) :
    form (diffusion s h q) x x ≤ N * potential s q.1 q.2 * ‖x‖ ^ 2 := by
  have hi := hh.hasPotential hs hm q
  refine (form_average_le hi (hm.comp (continuous_shift _ _).measurable) (fun _ => hp _) x).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [potential, ← integral_const_mul]
  refine integral_mono hi ((coulomb_integrable hs q.1 q.2).const_mul N) fun u => ?_
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hh.zero (shift s q u)))
    (by positivity : 0 ≤ ‖u‖⁻¹)).trans_eq (mul_left_comm _ _ _)

/-- Absolute estimate for signed inputs and any entry of the matrix. -/
theorem abs_diffusion_le (hs : 0 < s) (hm : Measurable h) (hh : NormBound k s N h)
    (q : Phase) (i j : Fin 3) :
    |diffusion s h q i j| ≤ N * potential s q.1 q.2 := by
  have hi := (hh.hasPotential hs hm q).entry (hm.comp (continuous_shift _ _).measurable) i j
  rw [potential, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs
    ((coulomb_integrable hs q.1 q.2).const_mul N) ?_)
  intro u
  simp only [abs_mul]
  exact (mul_le_mul (abs_K_le_inv u i j) (hh.zero (shift s q u)) (abs_nonneg _)
    (by positivity)).trans_eq (mul_left_comm _ _ _)

end Landau
