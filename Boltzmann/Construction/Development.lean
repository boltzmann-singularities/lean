module

public import Boltzmann.Construction.Fixed
public import Boltzmann.Construction.Bilinear
public import Boltzmann.Limit.Propagation
public import Boltzmann.Existence.Continuation

/-!
# Uniform estimates on an arbitrary interval of regularised existence

For Proposition 3 (`prop:uniform`) one first works on any closed interval reached
by a regularised solution. Phase smoothness and the differentiated equations here
are consequences of the fixed-kernel construction. The constants used for initial
data do not depend on the cutoff or the amplitude.

Main declarations
* `Regularized.development`
* `Development.source`
* `Development.hasDerivAt`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set
open scoped ContDiff

/-- Bounds of the initial transport words. -/
abbrev WordConstants := List TransportField → ℝ

/-- A smooth nonnegative datum with all initial words on the indicated
amplitude scale. The function g below is its time-zero slice. -/
structure WeightedData (p ε : ℝ) (U : WordConstants) (g : Vel → Vel → ℝ) : Prop where
  /-- The datum is nonnegative. -/
  nonneg : ∀ x v, 0 ≤ g x v
  /-- Smoothness of the datum. -/
  smooth : ContDiff ℝ ∞ (fun z : Vel × Vel => g z.1 z.2)
  /-- Every word is controlled with constants independent of the cutoff. -/
  bound : ∀ I, SliceBound p 0 (U I * ε) (word I (fun _ => g))

variable {p γ s ε T t : ℝ} {N : Bool} {A : AngularLaw s N} {n : ℕ}
variable {U : WordConstants} {g : Vel → Vel → ℝ} {f : Gas}

/-- Each datum has the fixed-kernel smoothness needed for propagation. -/
theorem WeightedData.kernelSmooth (hg : WeightedData p ε U g) :
    KernelSmooth p 0 (fun _ => g) :=
  ⟨hg.smooth, fun I => ⟨|U I * ε|, abs_nonneg _, (hg.bound I).mono (le_abs_self _)⟩⟩

/-- The differentiated source for a regularisation indexed by a positive
integer n, with radial order zero before differentiation. -/
def commutedSource (γ : ℝ) {s : ℝ} {N : Bool} (A : AngularLaw s N) (n : ℕ)
    (I : List TransportField) (f : Gas) : Gas :=
  (KernelExpr.expand 0 I).eval (regularQ γ (A.μn n) n) f f

/-- An arbitrary interval of existence of an approximation. -/
structure Development (p γ s : ℝ) {N : Bool} (A : AngularLaw s N)
    (U : WordConstants) (ε : ℝ) (n : ℕ) (T : ℝ) (f : Gas) : Prop where
  /-- The allowed exponents. -/
  params : Parameters p γ s N
  /-- Positive cutoff index. -/
  index : 0 < n
  /-- Positive amplitude. -/
  amplitude : 0 < ε
  /-- The interval fits in the target slab. -/
  endpoint : T ∈ Icc (0 : ℝ) 2
  /-- Smoothness and finite weighted bounds which may depend on n. -/
  smooth : SmoothSlab p 0 T f
  /-- Nonnegativity from the mild construction. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ f t x v
  /-- Initial word bounds. -/
  initial : ∀ I, SliceBound p 0 (U I * ε) (word I f)
  /-- Exact equations, at all orders. -/
  derivative : ∀ I, ∀ t ∈ Icc (0 : ℝ) T, ∀ y v,
    HasDerivWithinAt (fun r => word I f r (y + r • v) v)
      (commutedSource γ A n I f t (y + t • v) v) (Icc 0 T) t

/-- The construction of the commuted solution uses no assumptions on
differentiability of a solution from the order-zero local theory. -/
theorem Regularized.development (hf : Regularized p (radialApprox γ n) (A.μn n) g T f)
    (hp : Parameters p γ s N) (hn : 0 < n) (hε : 0 < ε)
    (hT : T ∈ Icc (0 : ℝ) 2) (hg : WeightedData p ε U g) :
    Development p γ s A U ε n T f := by
  have hQ := regularQ_smooth hp.p_gt hp.γ_gt hp.γ_le (Nat.cast_pos.mpr hn) (A.ae_mem_n n)
  have he := fun F => regularQ_zero γ (A.μn n) n F F
  have hs := hf.smoothSlab hT (by linarith [hp.p_gt]) hg.kernelSmooth hQ he
  refine ⟨hp, hn, hε, hT, hs, hf.nonneg, ?_, fun I _ ht => hf.word_transport hT hs hQ he I ht⟩
  intro I
  exact (hg.bound I).congr (word_congr (funext fun x => funext fun v => (hf.initial x v).symm) I)

/-- The source belongs to the weighted slab for each fixed cutoff. The
bound used to advance the comparison can thus depend on n. -/
theorem Development.source (h : Development p γ s A U ε n T f) (I : List TransportField) :
    WeightedSlab p 0 T (commutedSource γ A n I f) := by
  have hp := h.params
  have hQ := regularQ_smooth hp.p_gt hp.γ_gt hp.γ_le
    (Nat.cast_pos.mpr h.index) (A.ae_mem_n n)
  exact (KernelExpr.expand 0 I).weighted hQ ⟨le_rfl,h.endpoint.1,h.endpoint.2⟩ h.smooth h.smooth

/-- Usual transport derivative in the open slab. -/
theorem Development.hasDerivAt (h : Development p γ s A U ε n T f)
    (I : List TransportField) (ht : t ∈ Ioo (0 : ℝ) T) (y v : Vel) :
    HasDerivAt (fun r => word I f r (y + r • v) v)
      (commutedSource γ A n I f t (y + t • v) v) t :=
  (h.derivative I t (Ioo_subset_Icc_self ht) y v).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Restriction to a shorter interval. -/
theorem Development.restrict (h : Development p γ s A U ε n T f)
    (ht : t ∈ Icc (0 : ℝ) T) : Development p γ s A U ε n t f := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  refine ⟨h.params,h.index,h.amplitude,⟨ht.1,ht.2.trans h.endpoint.2⟩,?_,
    fun r hr => h.nonneg r (hsub hr), h.initial,
    fun I r hr y v => (h.derivative I r (hsub hr) y v).mono hsub⟩
  exact ⟨fun r hr => h.smooth.smooth r (hsub hr), fun I => (h.smooth.words I).mono le_rfl ht.2⟩

end Boltzmann
