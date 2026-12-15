module

public import BoltzmannBlowup.Fluid.GapEnergy.Projection
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Density

/-!
# The spatial energy and its microscopic part

This is the precise H² in §2.2 (`sec:regular`), with one component
for each ordered coordinate word of length at most two. The results
`Valid.graph_norm` and `Valid.pairing` identify sums of finite phase
integrals with the Hilbert norm and inner product of the same data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Phase representatives of the thirteen H² components. -/
abbrev Family := H2.Index → Phase → ℝ

/-- The family has jointly measurable square-integrable components. -/
def Valid (u : Family) : Prop :=
  ∀ i, SquareBound phaseVolume (u i) (∫ z, u i z ^ 2 ∂phaseVolume)

/-- The sum of the squares of the phase norms through order two. -/
def sqNorm (u : Family) : ℝ := ∑ i, ∫ z, u i z ^ 2 ∂phaseVolume

/-- Hilbert norm for the thirteen components. -/
def length (u : Family) : ℝ := Real.sqrt (sqNorm u)

/-- Phase scalar products, summed over the derivative index. -/
def pair (u w : Family) : ℝ := ∑ i, ∫ z, u i z * w i z ∂phaseVolume

/-- Spatial derivatives of an actual gas, indexed by the H² words. -/
def derivatives (e : Gas) (t : ℝ) : Family := fun i => jet i.val e t

/-- Norm E of the current error at time t. -/
def E (e : Gas) (t : ℝ) := length (derivatives e t)

/-- Microscopic norm Z at time t. Commutation with weak derivatives
is verified separately in `micro_represents`. -/
def Z (e : Gas) (t : ℝ) := length (fun i => micro (derivatives e t i))

variable {u w : Family} {e : Gas} {A S t c : ℝ}

/-- The norm is nonnegative. -/
theorem length_nonneg (u : Family) : 0 ≤ length u := Real.sqrt_nonneg _

/-- The square consists of the original sum of phase integrals. -/
theorem length_sq (u : Family) : length u ^ 2 = sqNorm u :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- The differentiated gas has finite spatial energy. -/
theorem derivatives_valid (he : Controlled S e A) (ht : t ∈ Icc 0 S) :
    Valid (derivatives e t) := by
  intro i
  have h := he.square ((mem_words.mp i.property).trans (by decide : 2 ≤ 6)) ht
  exact SquareBound.of_int h.meas h.int

/-- Uniform bounds on each jet give a uniform bound on the spatial norm. -/
theorem length_bound (h : ∀ i, (∫ z, u i z ^ 2 ∂phaseVolume) ≤ A) :
    length u ≤ Real.sqrt (Fintype.card H2.Index * A) := by
  apply Real.sqrt_le_sqrt
  unfold sqNorm
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The controlled coefficients and residuals obey this bound on the whole slab. -/
theorem E_bound (he : Controlled S e A) (ht : t ∈ Icc 0 S) :
    E e t ≤ Real.sqrt (Fintype.card H2.Index * A) :=
  length_bound fun i => (he.square ((mem_words.mp i.property).trans (by decide : 2 ≤ 6)) ht).le

namespace Valid

/-- Any set of componentwise square bounds gives valid data. -/
theorem of_square {B : H2.Index → ℝ} (h : ∀ i, SquareBound phaseVolume (u i) (B i)) :
    Valid u := fun i => SquareBound.of_int (h i).meas (h i).int

/-- Projection on the orthogonal complement preserves square integrability. -/
theorem microscopic (hu : Valid u) : Valid (fun i => micro (u i)) :=
  of_square (fun i => micro_square (hu i))

/-- The velocity operator also preserves phase square integrability. -/
theorem linear (hu : Valid u) : Valid (fun i => Energy.linear (u i)) :=
  of_square (fun i => (hu i).linear)

/-- View the data in the corresponding Hilbert product. -/
def graph (hu : Valid u) : H2.Data :=
  WithLp.toLp 2 fun i => (hu i).memLp.toLp (u i)

/-- Each class agrees with the chosen representative almost everywhere. -/
theorem graph_ae (hu : Valid u) (i : H2.Index) :
    hu.graph i =ᵐ[phaseVolume] u i := (hu i).memLp.coeFn_toLp

/-- The concrete norm agrees with the Hilbert norm in the H² graph. -/
theorem graph_norm (hu : Valid u) : ‖hu.graph‖ = length u := by
  rw [length,← Real.sqrt_sq (norm_nonneg hu.graph),PiLp.norm_sq_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => LerayEntropy.norm_square (hu i).memLp)

/-- The scalar product in the graph is given by the explicit sum of integrals. -/
theorem pairing (hu : Valid u) (hw : Valid w) : ⟪hu.graph,hw.graph⟫ = pair u w := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => LerayEntropy.pairing (hu i).memLp (hw i).memLp

/-- Cauchy–Schwarz in the spatial energy norm. -/
theorem abs_pair (hu : Valid u) (hw : Valid w) :
    |pair u w| ≤ length u * length w := by
  rw [← hu.pairing hw,← hu.graph_norm,← hw.graph_norm]
  exact abs_real_inner_le_norm _ _

/-- Against a microscopic source one can replace the full error by its
orthogonal component before applying Cauchy–Schwarz. -/
theorem abs_pair_micro (hu : Valid u) (hw : Valid w)
    (ho : ∀ i x, Spectral.P (atX (w i) x) = 0) :
    |pair u w| ≤ length (fun i => micro (u i)) * length w := by
  have h : pair u w = pair (fun i => micro (u i)) w :=
    Finset.sum_congr rfl fun i _ => pair_micro (hu i) (hw i) (ho i)
  rw [h]
  exact hu.microscopic.abs_pair hw

end Valid

/-- The microscopic coercivity constant is unchanged on summing the
thirteen differentiated scalar products. -/
theorem Gap.spatial (hc : Gap c) (hu : Valid u) :
    c * length (fun i => micro (u i))^2 ≤ -2 * pair u (fun i => linear (u i)) := by
  rw [length_sq,sqNorm,pair,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hc.phase (hu i)

end BoltzmannBlowup.Fluid.GapEnergy
