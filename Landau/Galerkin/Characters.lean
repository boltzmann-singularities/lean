module

public import Landau.Galerkin.Modes

/-!
# Complex form and orthogonality of the real Fourier projection

The paired sine and cosine representation is the real part of the
complex Fourier sum on the symmetric frequency set. Conjugation
interchanges opposite frequencies, so the sum is already real.
Orthogonality on the unit torus then gives the exact projection
identity for each of the sine and cosine tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Landau.Galerkin.Cube

variable (c : Cube)

/-- Unnormalised complex Fourier integral. -/
def complexMoment (k : Lattice) (u : Phase → ℝ) : ℂ :=
  ∫ q in c.region, conj (c.character k q) * (u q : ℂ)

/-- Extract the two real integrals from the complex one. -/
theorem complexMoment_eq (k : Lattice) {u : Phase → ℝ} (hu : Continuous u) :
    c.complexMoment k u = (c.moment k true u : ℂ) - c.moment k false u * Complex.I := by
  have hi (b : Bool) : Integrable (fun q => c.realMode k b q * u q)
      (volume.restrict c.region) :=
    ((c.realMode_smooth k b).continuous.mul hu).continuousOn.integrableOn_compact c.compact
  rw [complexMoment, moment, moment, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_mul_const, ← integral_sub (hi true).ofReal ((hi false).ofReal.mul_const _)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [character_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
  ring

/-- The moment of the negative frequency is the conjugate moment. -/
theorem complexMoment_neg (k : Lattice) (u : Phase → ℝ) :
    c.complexMoment (-k) u = conj (c.complexMoment k u) := by
  rw [complexMoment, complexMoment, ← integral_conj]
  exact integral_congr_ae (.of_forall fun q => by
    simp only [character_neg, map_mul, Complex.conj_ofReal])

/-- The complex Fourier representation of the actual real projector. -/
theorem complex_apply (N : ℕ) {u : Phase → ℝ} (hu : Continuous u) (q : Phase) :
    ((c.fourier N).apply u q : ℂ) = ∑ k ∈ frequencies N,
      ((volume.real c.region : ℂ)⁻¹ * ∫ x in c.region, conj (c.character k x) * (u x : ℂ)) *
        c.character k q := by
  let f : Lattice → ℂ := fun k =>
    ((volume.real c.region : ℂ)⁻¹ * c.complexMoment k u) * c.character k q
  have hreal : conj (∑ k ∈ frequencies N, f k) = ∑ k ∈ frequencies N, f k := by
    rw [map_sum]
    refine Eq.trans ?_ (sum_neg_frequency N f)
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, character_neg, complexMoment_neg, map_mul, map_inv₀, Complex.conj_ofReal]
  have he : (c.fourier N).apply u q = (∑ k ∈ frequencies N, f k).re := by
    rw [real_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, complexMoment_eq c k hu, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, character_re, character_im]
    ring
  rw [he]
  exact Complex.conj_eq_iff_re.mp hreal

/-- Character orthogonality on the original cube with the correct volume. -/
theorem character_pair (k l : Lattice) :
    (∫ q in c.region, c.character l q * conj (c.character k q)) =
      (volume.real c.region : ℂ) * if k = l then 1 else 0 := by
  exact (c.integral_torus (fun x =>
    UnitAddTorus.mFourier l x * conj (UnitAddTorus.mFourier k x))).trans
      (congrArg ((volume.real c.region : ℂ) * ·) (torus_orthogonality k l))

/-- Each retained complex coefficient is unchanged by the projection. -/
theorem complexMoment_project {N : ℕ} {k : Lattice} (hk : k ∈ frequencies N)
    {u : Phase → ℝ} (hu : Continuous u) :
    c.complexMoment k ((c.fourier N).apply u) = c.complexMoment k u := by
  let A : Lattice → ℂ := fun l => (volume.real c.region : ℂ)⁻¹ * c.complexMoment l u
  have he (q : Phase) :
      conj (c.character k q) * ((c.fourier N).apply u q : ℂ) =
      ∑ l ∈ frequencies N, A l * (c.character l q * conj (c.character k q)) := by
    rw [complex_apply c N hu q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold A complexMoment
    ring
  change (∫ q in c.region, conj (c.character k q) * ((c.fourier N).apply u q : ℂ)) =
    c.complexMoment k u
  simp_rw [he]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single k]
    · rw [integral_const_mul, character_pair, ite_eq_left rfl, mul_one]
      have hV : (volume.real c.region : ℂ) ≠ 0 := by exact_mod_cast c.volume_ne_zero
      unfold A
      field_simp
    · intro l _ hl
      rw [integral_const_mul, character_pair, ite_eq_right (Ne.symm hl), mul_zero, mul_zero]
    · exact fun h => False.elim (h hk)
  · intro l _
    have hc := c.continuous_character l
    have hd := c.continuous_character k
    exact (show Continuous (fun q => A l * (c.character l q * conj (c.character k q)))
      by fun_prop).continuousOn.integrableOn_compact c.compact

/-- Each real mode in the frequency set is orthogonal to the residual. -/
theorem moment_project {N : ℕ} {k : Lattice} (hk : k ∈ frequencies N) (b : Bool)
    {u : Phase → ℝ} (hu : Continuous u) :
    c.moment k b ((c.fourier N).apply u) = c.moment k b u := by
  have h := c.complexMoment_project hk hu
  rw [complexMoment_eq c k ((c.fourier N).smooth_apply u).continuous,
    complexMoment_eq c k hu] at h
  cases b
  · simpa using congrArg Complex.im h
  · simpa using congrArg Complex.re h

/-- Projection preserves all pairings with the mode family. -/
theorem fourier_orthogonal (N : ℕ) (i : (c.fourier N).ι)
    (u : Phase → ℝ) (hu : Continuous u) :
    (∫ q in c.region, (c.fourier N).mode i q * (c.fourier N).apply u q) =
      ∫ q in c.region, (c.fourier N).mode i q * u q := by
  change ↥(frequencies N) × Bool at i
  exact c.moment_project i.1.2 i.2 hu

end Landau.Galerkin.Cube
