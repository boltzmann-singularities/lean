module

public import Boltzmann.Fast.Coordinates

/-!
# Phase derivatives on tuples of coordinate vectors

The regularity argument in §5 works with scalar derivatives on the six
Cartesian directions. Reconstructing the tensor yields joint continuity
also for the normed Fréchet derivatives used in `eq:approx` (1.3).

See `Fast.jets_from_lines` and `Fast.Jets.chain`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology
open scoped ContDiff

/-- The phase slice of a gas at fixed time. -/
def atTime (f : Gas) (t : ℝ) : Vel × Vel → ℝ := fun z => f t z.1 z.2

/-- Joint continuity on a set of times and the entire phase space. -/
def Joint (S : Set ℝ) (f : Gas) : Prop :=
  ContinuousOn (jointGas f) (S ×ˢ univ)

/-- One Cartesian phase derivative. -/
def axis (i : PhaseIndex) (f : Gas) : Gas := fun t x v =>
  fderiv ℝ (atTime f t) (x, v) (phaseAxis i)

/-- Successive phase derivatives, applied from left to right in the list. -/
def chain (I : List PhaseIndex) (f : Gas) : Gas := I.foldl (fun h i => axis i h) f

/-- The empty chain acts by identity. -/
@[simp] theorem chain_nil (f : Gas) : chain [] f = f := rfl

/-- The first direction acts first. -/
theorem chain_cons (i : PhaseIndex) (I : List PhaseIndex) (f : Gas) :
    chain (i :: I) f = chain I (axis i f) := rfl

/-- The last direction acts last. -/
@[simp] theorem chain_last (I : List PhaseIndex) (i : PhaseIndex) (f : Gas) :
    chain (I ++ [i]) f = axis i (chain I f) := by simp [chain, List.foldl_append]

/-- The list giving the component of a tensor indexed by J. -/
def directions : {j : ℕ} → (Fin j → PhaseIndex) → List PhaseIndex
  | 0, _ => []
  | _ + 1, J => directions (Fin.tail J) ++ [J 0]

/-- Each finite list occurs in this way. -/
theorem directions_surj (I : List PhaseIndex) : ∃ (j : ℕ) (J : Fin j → PhaseIndex),
    directions J = I := by
  induction I using List.reverseRecOn with
  | nil => exact ⟨0, Fin.elim0, rfl⟩
  | append_singleton I i ih =>
    obtain ⟨j, J, rfl⟩ := ih
    exact ⟨j + 1, Fin.cons i J, by simp [directions]⟩

/-- All phase derivatives are smooth in phase and jointly continuous. -/
structure Jets (S : Set ℝ) (f : Gas) : Prop where
  /-- Smoothness in phase at every time of S. -/
  smooth : ∀ t ∈ S, ContDiff ℝ ∞ (atTime f t)
  /-- Joint continuity in time and phase at every phase order. -/
  joint : ∀ I, Joint S (chain I f)

variable {S : Set ℝ} {f g : Gas} {t : ℝ}

/-- A single direction preserves smoothness. -/
theorem axis_smooth (hf : ContDiff ℝ ∞ (atTime f t)) (i : PhaseIndex) :
    ContDiff ℝ ∞ (atTime (axis i f) t) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Phase chains depend only on the given time slice. -/
theorem chain_congr (he : f t = g t) (I : List PhaseIndex) :
    chain I f t = chain I g t := by
  induction I using List.reverseRecOn with
  | nil => exact he
  | append_singleton I i ih =>
    funext x v
    rw [chain_last, chain_last, axis, axis]
    unfold atTime
    rw [ih]

/-- Chains are precisely the Cartesian components of the full tensor. -/
theorem chain_eval (hf : ContDiff ℝ ∞ (atTime f t)) {j : ℕ} (J : Fin j → PhaseIndex)
    (x v : Vel) :
    chain (directions J) f t x v = evalAxes j (phaseD j f t x v) J := by
  induction j generalizing x v with
  | zero =>
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := atTime f t)
      (x := (x, v)) (fun i => phaseAxis (J i))).symm
  | succ j ih =>
    have hd := hf.differentiable_iteratedFDeriv (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j) (x, v)
    rw [directions, chain_last, axis]
    unfold atTime
    simp only [ih]
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun i => phaseAxis (J i))).symm

/-- Obtain continuity of the raw profile. -/
theorem Jets.continuous (h : Jets S f) : Joint S f := h.joint []

/-- Restriction to a time slice of a continuous profile. -/
theorem Joint.atTime (h : Joint S f) (ht : t ∈ S) : Continuous (Fast.atTime f t) :=
  ContinuousOn.comp_continuous h (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

/-- A different extension outside S has the same regularity. -/
theorem Jets.congr (h : Jets S f) (he : ∀ t ∈ S, f t = g t) : Jets S g := by
  refine ⟨fun t ht => ?_, fun I => ?_⟩
  · have hu := h.smooth t ht
    unfold atTime at hu ⊢
    rwa [he t ht] at hu
  · exact ContinuousOn.congr (h.joint I) fun z hz =>
      congrFun (congrFun (chain_congr (he z.1 hz.1) I).symm z.2.1) z.2.2

/-- The phase regularity class is stable under each Cartesian partial derivative. -/
theorem Jets.axis (h : Jets S f) (i : PhaseIndex) : Jets S (Fast.axis i f) :=
  ⟨fun t ht => axis_smooth (h.smooth t ht) i, fun I => h.joint (i :: I)⟩

/-- Joint continuity of every tensor recovered by coordinate evaluation. -/
theorem Jets.tensor (h : Jets S f) (j : ℕ) :
    ContinuousOn (fun z : ℝ × Vel × Vel => phaseD j f z.1 z.2.1 z.2.2) (S ×ˢ univ) := by
  obtain ⟨R, hR⟩ := exists_reconstruction j
  have he : ContinuousOn (fun z : ℝ × Vel × Vel =>
      evalAxes j (phaseD j f z.1 z.2.1 z.2.2)) (S ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro J
    exact ContinuousOn.congr (h.joint (directions J)) fun z hz =>
      (chain_eval (h.smooth z.1 hz.1) J _ _).symm
  exact (R.continuous.comp_continuousOn he).congr fun z _ => (hR _).symm

/-- Tensor continuity implies the scalar formulation. -/
theorem jets_of_tensor (h : ∀ t ∈ S, ContDiff ℝ ∞ (atTime f t))
    (hj : ∀ j, ContinuousOn (fun z : ℝ × Vel × Vel =>
      phaseD j f z.1 z.2.1 z.2.2) (S ×ˢ univ)) : Jets S f := by
  refine ⟨h, fun I => ?_⟩
  obtain ⟨j, J, rfl⟩ := directions_surj I
  have : FiniteDimensional ℝ (PhaseTensor j) :=
    FiniteDimensional.of_injective (evalAxes j) (evalAxes_injective j)
  have hc := (evalAxes j).continuous_of_finiteDimensional.comp_continuousOn (hj j)
  exact ((continuousOn_pi.mp hc) J).congr
    fun z hz => chain_eval (h z.1 hz.1) J z.2.1 z.2.2

/-- Initial phase information obtained by compactness. -/
theorem jets_slabD {K i : ℕ} (hf : PhaseRegular K f) (hi : i ≤ K) :
    Jets (Icc 0 2) (slabD i f) := jets_of_tensor (hf.phase i hi) (hf.joint i hi)

/-- Any direction applied on a smooth phase slice is an ordinary derivative
along the associated line. -/
theorem hasDerivAt_axis (hf : Differentiable ℝ (atTime f t)) (i : PhaseIndex)
    (z : Vel × Vel) (a : ℝ) :
    HasDerivAt (fun b : ℝ => atTime f t (z + b • phaseAxis i))
      (atTime (axis i f) t (z + a • phaseAxis i)) a := by
  have h : HasDerivAt (fun b : ℝ => z + b • phaseAxis i) (phaseAxis i) a := by
    simpa using ((hasDerivAt_id' a).smul_const (phaseAxis i)).const_add z
  exact (hf _).hasFDerivAt.comp_hasDerivAt a h

/-- A class of jointly continuous profiles closed under line derivatives
is smooth in phase. It is also closed under the corresponding chains. -/
theorem jets_from_lines (P : Gas → Prop)
    (hc : ∀ {g}, P g → Joint S g)
    (he : ∀ {g h}, P g → (∀ t ∈ S, g t = h t) → P h)
    (hd : ∀ {g}, P g → ∀ i, ∃ h, P h ∧ ∀ t ∈ S, ∀ z a,
      HasDerivAt (fun b : ℝ => atTime g t (z + b • phaseAxis i))
        (atTime h t (z + a • phaseAxis i)) a) (hf : P f) :
    Jets S f ∧ ∀ I, P (chain I f) := by
  have h₁ {g} (hg : P g) : ∃ D : PhaseIndex → Gas, (∀ i, P (D i)) ∧
      ∀ t ∈ S, ∀ x, HasFDerivAt (atTime g t)
        (∑ i, atTime (D i) t x • component i) x := by
    choose D hD hline using hd hg
    exact ⟨D, hD, fun t ht => phase_from_lines
      (fun i => (hc (hD i)).atTime ht) (fun i => hline i t ht)⟩
  have hdiff {g} (hg : P g) (t) (ht : t ∈ S) : Differentiable ℝ (atTime g t) := by
    obtain ⟨_, _, h⟩ := h₁ hg
    exact fun z => (h t ht z).differentiableAt
  have hAxis {g} (hg : P g) (i : PhaseIndex) : P (axis i g) := by
    obtain ⟨h, hh, hline⟩ := hd hg i
    refine he hh (fun t ht => ?_)
    funext x v
    have h₂ := (hline t ht (x, v) 0).unique (hasDerivAt_axis (hdiff hg t ht) i _ _)
    simpa [atTime] using h₂
  have hchain (I : List PhaseIndex) : P (chain I f) := by
    induction I using List.reverseRecOn with
    | nil => exact hf
    | append_singleton I i ih =>
      rw [chain_last]
      exact hAxis ih i
  refine ⟨⟨fun t ht => contDiff_infty.mpr ?_, fun I => hc (hchain I)⟩, hchain⟩
  intro n
  clear hchain
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (hc hf).atTime ht
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hdiff hf t ht, by simp, ?_⟩
    obtain ⟨D, hD, h⟩ := h₁ hf
    rw [show fderiv ℝ (atTime f t) =
        fun z => ∑ i, atTime (D i) t z • component i from funext fun z => (h t ht z).fderiv]
    exact ContDiff.sum fun i _ => (ih (hD i)).smul contDiff_const

/-- All scalar coordinate entries remain smooth in phase. -/
theorem Jets.chain (hf : Jets S f) (I : List PhaseIndex) : Jets S (Fast.chain I f) := by
  induction I using List.reverseRecOn with
  | nil => exact hf
  | append_singleton I i ih =>
    rw [chain_last]
    exact ih.axis i

end Boltzmann.Fast
