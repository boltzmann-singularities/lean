module

public import BoltzmannBlowup.Remainder.Fibre
public import BoltzmannBlowup.Mild.Map

/-!
# The tail supremum and its time fibres in (2.8)

We take the actual supremum of the integral term of (2.5) divided
by W over all nonnegative times, including a zero value for convenience.
On each collision fibre `outgoing_estimate` uses the fixed point equation
at the faster outgoing particle and the upper barrier at the other one.

§2.6, `eq:remainder` (2.8).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real

namespace BoltzmannBlowup

/-- Values whose supremum defines H in `eq:remainder`. -/
def gainTailValues (k : Kernel) (f : Gas) (R : ℝ) : Set ℝ :=
  {a | a = 0 ∨ ∃ t ∈ Ici (0 : ℝ), ∃ x v : Vel, R ≤ bracket v ∧
    a = integratedGain k f t x v / envelope k t x v}

/-- The time-integrated gain at high velocity, relative to W. -/
def gainTail (k : Kernel) (f : Gas) (R : ℝ) : ℝ :=
  sSup (gainTailValues k f R)

variable {k : Kernel} {f : Gas} {d : ℝ}

/-- Nonempty, even without exhibiting a velocity outside a prescribed ball. -/
theorem gainTailValues_nonempty (k : Kernel) (f : Gas) (R : ℝ) :
    (gainTailValues k f R).Nonempty := ⟨0, Or.inl rfl⟩

/-- The gain part is bounded by the fixed point itself. -/
theorem IsMildFixedPoint.gainTailValues_bdd (hf : IsMildFixedPoint k d f) (R : ℝ) :
    BddAbove (gainTailValues k f R) := by
  refine ⟨2 * d, ?_⟩
  rintro a (rfl | ⟨t, ht, x, v, _, rfl⟩)
  · exact hf.1.radius_nonneg
  apply (div_le_iff₀ (envelope_pos _ _ _ _)).mpr
  have h := hf.1.le t x v
  rw [hf.eq_global ht] at h
  have hf₀ : 0 ≤ free k d t x v :=
    mul_nonneg (mul_nonneg (by linarith only [hf.1.radius_nonneg]) (profile_pos _ _).le)
      (Real.exp_pos _).le
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (attenuation_pos _ _ _ _ _ _).le hf₀)) h

/-- Nonnegativity of the gain supremum. -/
theorem IsMildFixedPoint.gainTail_nonneg (hf : IsMildFixedPoint k d f) (R : ℝ) :
    0 ≤ gainTail k f R :=
  le_csSup (hf.gainTailValues_bdd R) (Or.inl rfl)

/-- Larger velocity cutoffs give smaller suprema. -/
theorem IsMildFixedPoint.gainTail_antitone (hf : IsMildFixedPoint k d f) :
    Antitone (gainTail k f) := by
  intro R S h
  apply csSup_le_csSup (hf.gainTailValues_bdd R) (gainTailValues_nonempty k f S)
  rintro a (rfl | ⟨t, ht, x, v, hv, rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨t, ht, x, v, h.trans hv, rfl⟩

/-- Direct application of the supremum back on the line. -/
theorem IsMildFixedPoint.integratedGain_le_tail (hf : IsMildFixedPoint k d f)
    {R t : ℝ} (ht : 0 ≤ t) (x v : Vel) (hv : R ≤ bracket v) :
    integratedGain k f t x v ≤ gainTail k f R * envelope k t x v :=
  (div_le_iff₀ (envelope_pos _ _ _ _)).mp
    (le_csSup (hf.gainTailValues_bdd R) (Or.inr ⟨t, ht, x, v, hv, rfl⟩))

/-- At a high outgoing velocity one factor obeys a sharper estimate
than the upper barrier in (2.6). -/
theorem IsMildFixedPoint.fast_factor (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    {R s : ℝ} (hs : 0 ≤ s) (x z : Vel) (hz : R ≤ bracket z) :
    f s x z ≤ (d * concentration k s x z + gainTail k f R) * envelope k s x z := by
  rw [hf.eq_global hs, add_mul, ← free_concentration]
  exact add_le_add
    (mul_le_of_le_one_left (datum_pos hd k _ _).le (hf.1.attenuation_le_global le_rfl x z))
    (hf.integratedGain_le_tail hs x z hz)

/-- Nonlinear collision integrand in line coordinates. -/
def nonlinearLineGain (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel)
    (u : CollisionSpace × ℝ) : ℝ :=
  gainTerm k (f u.2 (flight t u.2 x v)) (f u.2 (flight t u.2 x v)) v u.1

/-- Nonnegative collision term before either integration. -/
theorem GasBall.nonlinearLineGain_nonneg {B : ℝ} (hf : GasBall k B f)
    (t : ℝ) (x v : Vel) (u : CollisionSpace × ℝ) :
    0 ≤ nonlinearLineGain k f t x v u :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (hf.nonneg _ _ _) (hf.nonneg _ _ _))

/-- The genuine product-space integral is finite and either order of
integration therefore computes the same number. -/
theorem GasBall.nonlinearLineGain_integrable {B : ℝ} (hf : GasBall k B f)
    (t : ℝ) (x v : Vel) :
    Integrable (nonlinearLineGain k f t x v)
      (collisionMeasure.prod (volume.restrict (Icc 0 t))) := by
  have hme := (gainTerm_measurable k (f := f) (g := f) hf.1 hf.1).comp
      (show Measurable (fun u : CollisionSpace × ℝ =>
        ((u.2, flight t u.2 x v, v), u.1)) by unfold flight; fun_prop)
  simp only [Function.comp_def] at hme
  have hm : Measurable (nonlinearLineGain k f t x v) := hme
  refine ((envelope_gain_on_line_on t k t x v).1.const_mul (B * B)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  exact gainTerm_bound k (f := f) (g := f) (hf.abs_le u.2 (flight t u.2 x v))
    (hf.abs_le u.2 (flight t u.2 x v)) v u.1

/-- Use (2.5) at z and (2.6) at y. The choice of z depends on the
partner and scattering direction but stays fixed throughout the time fibre. -/
theorem IsMildFixedPoint.outgoing_estimate (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    {R s : ℝ} {p : CollisionSpace} {v z y : Vel}
    (hs : 0 ≤ s) (hv : R ≤ bracket v) (hp : FastPair v p z y)
    (t : ℝ) (x : Vel) :
    nonlinearLineGain k f t x v (p,s) ≤
      2 * d * gainTail k f (R / √2) * lineGain k t x v (p,s) +
      2 * d ^ 2 * (concentration k s (flight t s x v) z * lineGain k t x v (p,s)) := by
  let X := flight t s x v
  have hz := (div_le_div_of_nonneg_right hv (sqrt_nonneg 2)).trans hp.geometry.1
  have he := hf.fast_factor hd hs X z hz
  have h := mul_le_mul he (hf.1.le s X y) (hf.1.nonneg s X y) ((hf.1.nonneg s X z).trans he)
  simp only [nonlinearLineGain, lineGain, gainTerm, hp.product]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  unfold X
  ring

end BoltzmannBlowup
