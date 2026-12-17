module

public import Landau.Galerkin.Cube
public import Landau.Galerkin.Frequencies
public import Landau.Galerkin.Projection

/-!
# Real modes on the Galerkin cube

The changes of coordinates are linear. Thus a torus character lifts
to the complex exponential of a real linear form times i. Its two
components give a sine and cosine pair. Any constant directional
derivative interchanges these components up to a constant factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Real ContDiff

namespace Landau.Galerkin.Cube

open Bernstein

variable (c : Cube)

/-- Angular phase 2πk·x in the coordinates of the unit cube. -/
def angle (k : Lattice) : Phase →L[ℝ] ℝ :=
  ∑ i, (2 * π * k i) •
    ((ContinuousLinearMap.proj i : (Direction → ℝ) →L[ℝ] ℝ).comp c.chart.toContinuousLinearMap)

/-- Evaluation of the real linear form specifying the angular phase. -/
theorem angle_apply (k : Lattice) (q : Phase) :
    c.angle k q = ∑ i, 2 * π * k i * c.chart q i := by
  simp only [angle, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply,
    smul_eq_mul]

/-- Pull back a torus character by the cube chart. -/
def character (k : Lattice) (q : Phase) : ℂ := UnitAddTorus.mFourier k (c.toTorus q)

/-- All pulled back characters are continuous on phase space. -/
theorem continuous_character (k : Lattice) : Continuous (c.character k) :=
  (UnitAddTorus.mFourier k).continuous.comp c.continuous_toTorus

/-- Opposite frequencies have complex conjugate characters. -/
theorem character_neg (k : Lattice) (q : Phase) :
    c.character (-k) q = conj (c.character k q) :=
  UnitAddTorus.mFourier_neg

/-- The lifted character is the exponential of a real linear phase. -/
theorem character_exp (k : Lattice) (q : Phase) :
    c.character k q = Complex.exp ((c.angle k q : ℂ) * Complex.I) := by
  simp only [character, UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply,
    angle_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg Complex.exp ?_
  push_cast
  ring

/-- True selects the cosine, false the sine. -/
def realMode (k : Lattice) (b : Bool) (q : Phase) : ℝ :=
  if b then Real.cos (c.angle k q) else Real.sin (c.angle k q)

/-- Decomposition of each character into its real modes. -/
theorem character_eq (k : Lattice) (q : Phase) :
    c.character k q = (c.realMode k true q : ℂ) + c.realMode k false q * Complex.I := by
  rw [character_exp, Complex.exp_mul_I]
  simp [realMode]

/-- The real part equals the cosine. -/
theorem character_re (k : Lattice) (q : Phase) :
    (c.character k q).re = c.realMode k true q := by
  rw [character_eq]
  simp

/-- The imaginary part equals the sine. -/
theorem character_im (k : Lattice) (q : Phase) :
    (c.character k q).im = c.realMode k false q := by
  rw [character_eq]
  simp

/-- Both real modes are smooth everywhere, including on the boundary. -/
theorem realMode_smooth (k : Lattice) (b : Bool) : ContDiff ℝ ∞ (c.realMode k b) := by
  cases b
  · exact (c.angle k).contDiff.sin
  · exact (c.angle k).contDiff.cos

/-- The signed factor arising when differentiating a mode. -/
def multiplier (k : Lattice) (b : Bool) (v : Phase) : ℝ :=
  if b then -(c.angle k v) else c.angle k v

/-- On each frequency pair the derivative matrix is skew-symmetric. -/
theorem multiplier_not (k : Lattice) (b : Bool) (v : Phase) :
    c.multiplier k (!b) v = -c.multiplier k b v := by
  cases b <;> simp [multiplier]

/-- A derivative in any phase direction interchanges the two real modes. -/
theorem directional_realMode (k : Lattice) (b : Bool) (v : Phase) (q : Phase) :
    directional v (c.realMode k b) q = c.multiplier k b v * c.realMode k (!b) q := by
  cases b
  · change fderiv ℝ (fun p => Real.sin (c.angle k p)) q v = _
    rw [((c.angle k).hasFDerivAt.sin).fderiv]
    simp [realMode, multiplier, mul_comm]
  · change fderiv ℝ (fun p => Real.cos (c.angle k p)) q v = _
    rw [((c.angle k).hasFDerivAt.cos).fderiv]
    simp [realMode, multiplier, mul_comm]

/-- Higher spatial derivatives of a real mode stay at the same frequency. -/
theorem mixed_realMode {n : ℕ} (I : Word n) (s : ℝ) (k : Lattice) (b : Bool) :
    ∃ (a : ℝ) (b' : Bool), mixed I s (c.realMode k b) = fun q => a * c.realMode k b' q := by
  induction n with
  | zero => exact ⟨1, b, by simp⟩
  | succ n ih =>
    obtain ⟨d, J, rfl⟩ := exists_prepend I
    obtain ⟨a, b', ha⟩ := ih J
    refine ⟨a * c.multiplier k b' (dir s d), !b', ?_⟩
    rw [mixed_cons d J s (c.realMode_smooth _ _), ha]
    funext q
    rw [← mixed_single, mixed_const_mul _ _ _ (c.realMode_smooth _ _), mixed_single,
      directional_realMode, mul_assoc]

/-- Real Fourier projection retaining all lattice points of length at most N.
The analysis carries the normalization by the cube's volume. -/
def fourier (N : ℕ) : Projector c.region where
  ι := ↥(frequencies N) × Bool
  mode i := c.realMode i.1 i.2
  test i q := (volume.real c.region)⁻¹ * c.realMode i.1 i.2 q
  smooth i := c.realMode_smooth i.1 i.2
  continuous i := continuous_const.mul (c.realMode_smooth i.1 i.2).continuous

/-- Orthogonality with a complex exponential can be expressed using these
two unnormalised real moments. -/
def moment (k : Lattice) (b : Bool) (u : Phase → ℝ) : ℝ :=
  ∫ q in c.region, c.realMode k b q * u q

/-- Real sine-cosine formula for the entire projection. -/
theorem real_apply (N : ℕ) (u : Phase → ℝ) (q : Phase) :
    (c.fourier N).apply u q = ∑ k ∈ frequencies N,
      ((volume.real c.region)⁻¹ * c.moment k true u * c.realMode k true q +
       (volume.real c.region)⁻¹ * c.moment k false u * c.realMode k false q) := by
  unfold Projector.apply Projector.synth Projector.analyse
  change (∑ i : ↥(frequencies N) × Bool, (∫ p in c.region,
    (volume.real c.region)⁻¹ * c.realMode i.1 i.2 p * u p) * c.realMode i.1 i.2 q) = _
  rw [Fintype.sum_prod_type]
  let t : Lattice → ℝ := fun k =>
    (volume.real c.region)⁻¹ * c.moment k true u * c.realMode k true q +
    (volume.real c.region)⁻¹ * c.moment k false u * c.realMode k false q
  refine Eq.trans ?_ (Finset.sum_coe_sort (frequencies N) t)
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_bool]
  simp only [t, moment, mul_assoc, integral_const_mul]

/-- Any word derivative of any mode belongs to the same finite expansion. -/
theorem fourier_stable (N : ℕ) {n : ℕ} (I : Word n) (i : (c.fourier N).ι) :
    (c.fourier N).InRange (mixed I 1 ((c.fourier N).mode i)) := by
  classical
  change ↥(frequencies N) × Bool at i
  obtain ⟨a, b, ha⟩ := c.mixed_realMode I 1 i.1 i.2
  let j : (c.fourier N).ι := (i.1, b)
  refine ⟨fun l => if j = l then a else 0, ?_⟩
  ext q
  rw [Projector.synth]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact congrFun ha q

end Landau.Galerkin.Cube
