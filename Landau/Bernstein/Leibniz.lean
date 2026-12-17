module

public import Landau.Bernstein.Words
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Leibniz rule for commutation with the diffusion matrix

This gives the split of derivative positions in `eq:coeff`, `eq:comm`
and `eq:prod`. An `Expansion` records the exceptional term separately
and indexes all other terms by a finite type. Its cardinality keeps the
multiplicity of repeated directions. Both derivative order and the number
of W factors are additive in each `Split`.

`Expansion.mul_local` and `abs_mixed_mul_le` only require smoothness in a
neighbourhood of the point. This permits local changes of variables away
from the singularity of the kernel.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace Landau.Bernstein

variable {n : ℕ}

/-- A pair of words in which the first factor has been differentiated at least
once. The counts are the two invariants needed for the estimates. -/
structure Split (I : Word n) where
  /-- Derivative order on the first factor. -/
  l : ℕ
  /-- Derivative order on the second factor. -/
  r : ℕ
  /-- Derivatives assigned to the first factor. -/
  left : Word l
  /-- Derivatives assigned to the second factor. -/
  right : Word r
  /-- The leading, undifferentiated-coefficient term is excluded. -/
  pos : 0 < l
  /-- Every position is counted once. -/
  lengths : l + r = n
  /-- Every W position is counted once. -/
  counts : wCount left + wCount right = wCount I

/-- An exact Leibniz identity for a word. The same index family works for
every pair of functions and hence for every component of the matrix. -/
structure Expansion (I : Word n) where
  /-- Labels for the non-leading terms. -/
  ι : Type
  /-- The set of labels is finite. -/
  [finite : Fintype ι]
  /-- Assignment of a derivative pair to each label. -/
  part : ι → Split I
  /-- Including the leading term there are two choices at each position. -/
  card : Fintype.card ι + 1 = 2 ^ n
  /-- Pointwise product identity. -/
  mul : ∀ (s : ℝ) {f g : Phase → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ q : Phase,
    mixed I s (fun p => f p * g p) q = f q * mixed I s g q +
      ∑ i, mixed (part i).left s f q * mixed (part i).right s g q

attribute [instance] Expansion.finite

private def Split.first (d : Direction) (I : Word n) : Split (prepend d I) where
  l := 1
  r := n
  left := ![d]
  right := I
  pos := Nat.zero_lt_one
  lengths := by omega
  counts := by simp

private def Split.extendLeft {I : Word n} (d : Direction) (p : Split I) : Split (prepend d I) where
  l := p.l + 1
  r := p.r
  left := prepend d p.left
  right := p.right
  pos := Nat.succ_pos _
  lengths := by have := p.lengths; omega
  counts := by simp [add_assoc, p.counts]

private def Split.extendRight {I : Word n} (d : Direction) (p : Split I) : Split (prepend d I) where
  l := p.l
  r := p.r + 1
  left := p.left
  right := prepend d p.right
  pos := p.pos
  lengths := by have := p.lengths; omega
  counts := by rw [wCount_prepend, wCount_prepend, ← p.counts]; omega

/-- First-derivative product rule with the leading term written first. -/
theorem directional_mul (v : Phase) {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (q : Phase) :
    directional v (fun p => f p * g p) q =
      f q * directional v g q + directional v f q * g q := by
  simp only [directional, fderiv_fun_mul (hf.differentiable (by simp) q)
    (hg.differentiable (by simp) q), add_apply, smul_apply, smul_eq_mul]
  ring

/-- First-derivative sum rule. -/
theorem directional_add (v : Phase) {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (q : Phase) :
    directional v (fun p => f p + g p) q = directional v f q + directional v g q := by
  simp only [directional, fderiv_fun_add (hf.differentiable (by simp) q)
    (hg.differentiable (by simp) q), add_apply]

/-- Interchanging a fixed direction with a finite sum. -/
theorem directional_sum (v : Phase) {ι : Type*} (F : Finset ι) (g : ι → Phase → ℝ)
    (hg : ∀ i ∈ F, ContDiff ℝ ∞ (g i)) (q : Phase) :
    directional v (fun p => ∑ i ∈ F, g i p) q = ∑ i ∈ F, directional v (g i) q := by
  unfold directional
  rw [fderiv_fun_sum (fun i hi => (hg i hi).differentiable (by simp) q)]
  exact sum_apply _ _ _

private def Expansion.step {I : Word n} (e : Expansion I) (d : Direction) : Expansion (prepend d I) where
  ι := Unit ⊕ e.ι ⊕ e.ι
  part := Sum.elim (fun _ => Split.first d I)
    (Sum.elim (fun i => (e.part i).extendLeft d) (fun i => (e.part i).extendRight d))
  card := by
    simp only [Fintype.card_sum, Fintype.card_unit, pow_succ]
    have := e.card
    omega
  mul := by
    intro s f g hf hg q
    let u := fun i => mixed (e.part i).left s f
    let w := fun i => mixed (e.part i).right s g
    have hu (i : e.ι) : ContDiff ℝ ∞ (u i) := mixed_smooth _ s hf
    have hw (i : e.ι) : ContDiff ℝ ∞ (w i) := mixed_smooth _ s hg
    have hsum : ContDiff ℝ ∞ (fun p => ∑ i, u i p * w i p) :=
      ContDiff.sum (fun i _ => (hu i).mul (hw i))
    have h := funext (e.mul s hf hg)
    rw [mixed_cons d I s (hf.mul hg), h,
      directional_add _ (hf.mul (mixed_smooth I s hg)) hsum,
      directional_mul _ hf (mixed_smooth I s hg),
      directional_sum _ _ (fun i p => u i p * w i p) (fun i _ => (hu i).mul (hw i)),
      mixed_cons d I s hg]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      Split.first, Split.extendLeft, Split.extendRight, mixed_single,
      mixed_cons _ _ _ hf, mixed_cons _ _ _ hg, directional_mul _ (hu _) (hw _),
      Finset.sum_add_distrib]
    unfold u w
    abel

/-- Every word has an exact split into the leading term and the indexed corrections. -/
theorem expansion_nonempty (I : Word n) : Nonempty (Expansion I) := by
  induction n with
  | zero =>
    exact ⟨{ ι := Empty
             part := Empty.elim
             card := by simp
             mul := by intros; simp }⟩
  | succ n ih =>
    have he : I = prepend (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
    obtain ⟨e⟩ := ih (Fin.tail I)
    exact ⟨he.symm ▸ Expansion.step e (I 0)⟩

/-- The Leibniz expansion, obtained by adjoining one derivative at a time. -/
def expansion (I : Word n) : Expansion I := Classical.choice (expansion_nonempty I)

/-- An arbitrary phase-space function smooth near q has a smooth representative
coinciding with it near q. A cutoff avoids any regularity assumption elsewhere. -/
theorem smooth_extension {f : Phase → ℝ} {q : Phase}
    (hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ f p) :
    ∃ g : Phase → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 q] f := by
  obtain ⟨u, hs, _, hu, _, hq⟩ := exists_contDiff_tsupport_subset
    (s := {p | ContDiffAt ℝ ∞ f p}) (x := q) (n := ⊤) hf
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb : b 0 = 0 := b.zero_of_le_dist (by norm_num [b, Real.dist_eq])
  refine ⟨fun p => b (u p) * f p, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ tsupport u
    · exact ((b.contDiff.comp hu).contDiffAt).mul (hs hp)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with y hy
      change u y = 0 at hy
      simp [hy, hb]
  · have ht : Tendsto u (𝓝 q) (𝓝 1) := hq ▸ hu.continuous.tendsto q
    filter_upwards [ht.eventually b.eventuallyEq_one] with p hp
    change b (u p) = 1 at hp
    simp [hp]

/-- A word only depends on the germ at the point. -/
theorem mixed_congr (I : Word n) (s : ℝ) {f g : Phase → ℝ} {q : Phase}
    (h : f =ᶠ[𝓝 q] g) : mixed I s f q = mixed I s g q := by
  unfold mixed
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]

/-- Local version of the Leibniz expansion at q. -/
theorem Expansion.mul_local {I : Word n} (e : Expansion I) (s : ℝ) {f g : Phase → ℝ} {q : Phase}
    (hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ f p) (hg : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ g p) :
    mixed I s (fun p => f p * g p) q = f q * mixed I s g q +
      ∑ i, mixed (e.part i).left s f q * mixed (e.part i).right s g q := by
  obtain ⟨f', hf', hff⟩ := smooth_extension hf
  obtain ⟨g', hg', hgg⟩ := smooth_extension hg
  have hprod : (fun p => f' p * g' p) =ᶠ[𝓝 q] fun p => f p * g p := hff.mul hgg
  have he := e.mul s hf' hg' q
  simp_rw [mixed_congr I s hprod, hff.eq_of_nhds, mixed_congr _ s hgg,
    mixed_congr _ s hff] at he
  exact he

/-- A common bound B for every possible split gives the factor 2ⁿ for the
whole product. The hypotheses use smoothness only on a neighbourhood. -/
theorem abs_mixed_mul_le (I : Word n) (s : ℝ) {f g : Phase → ℝ} {q : Phase}
    (hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ f p) (hg : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ g p)
    {B : ℝ} (h : ∀ {l r : ℕ} (J : Word l) (K : Word r), l + r = n →
      wCount J + wCount K = wCount I → |mixed J s f q * mixed K s g q| ≤ B) :
    |mixed I s (fun p => f p * g p) q| ≤ (2 : ℝ) ^ n * B := by
  let e := expansion I
  rw [e.mul_local s hf hg]
  refine (abs_add_le _ _).trans ?_
  have h0 : |f q * mixed I s g q| ≤ B :=
    h ![] I (zero_add n) (by simp)
  have he (i : e.ι) := h (e.part i).left (e.part i).right (e.part i).lengths (e.part i).counts
  have hcard : (Fintype.card e.ι : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast e.card
  refine (add_le_add h0 ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => he i)))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard]
  exact le_of_eq (by ring)

end Landau.Bernstein
