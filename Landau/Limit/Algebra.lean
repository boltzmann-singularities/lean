module

public import Landau.Bernstein.Operator
public import Landau.Limit.Estimates

/-!
# Passing nonlinear expressions to the limit

For §3.3 we use a calculus of convergence at a point in all mixed
derivatives. The finite Leibniz rule from §3.2 treats products, and
the replacement Y = Z + W treats the velocity Hessian. No continuity
of multiplication on a function space is assumed.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau.Limit
open Bernstein

/-- Convergence at q of all mixed derivatives, for smooth functions on
a tail of the sequence and a smooth limiting function. -/
structure MixedLimit (s : ℝ) (q : Phase) (F : ℕ → Phase → ℝ) (f : Phase → ℝ) : Prop where
  /-- Smooth limiting slice. -/
  smooth : ContDiff ℝ ∞ f
  /-- Smoothness holds once the horizons reach the time of interest. -/
  regular : ∀ᶠ r in atTop, ContDiff ℝ ∞ (F r)
  /-- Convergence tested by every word at scale s. -/
  tends : ∀ {n : ℕ} (I : Word n),
    Tendsto (fun r => mixed I s (F r) q) atTop (𝓝 (mixed I s f q))

namespace MixedLimit

variable {s : ℝ} {q : Phase} {F G : ℕ → Phase → ℝ} {f g : Phase → ℝ}

/-- Zeroth order convergence. -/
theorem value (hf : MixedLimit s q F f) :
    Tendsto (fun r => F r q) atTop (𝓝 (f q)) :=
  hf.tends (n := 0) Fin.elim0

/-- Constant functions are unchanged. -/
theorem const (s : ℝ) (q : Phase) (c : ℝ) :
    MixedLimit s q (fun _ _ => c) (fun _ => c) :=
  ⟨contDiff_const, .of_forall fun _ => contDiff_const, fun _ => tendsto_const_nhds⟩

/-- Addition preserves convergence in every word. -/
theorem add (hf : MixedLimit s q F f) (hg : MixedLimit s q G g) :
    MixedLimit s q (fun r p => F r p + G r p) (fun p => f p + g p) := by
  refine ⟨hf.smooth.add hg.smooth, ?_, ?_⟩
  · filter_upwards [hf.regular, hg.regular] with r hr hr'
    exact hr.add hr'
  intro n I
  rw [mixed_add I _ hf.smooth hg.smooth]
  apply ((hf.tends I).add (hg.tends I)).congr'
  filter_upwards [hf.regular, hg.regular] with r hr hr'
  exact (mixed_add I s hr hr' q).symm

/-- Passage to the limit in a product by the finite word expansion. -/
theorem mul (hf : MixedLimit s q F f) (hg : MixedLimit s q G g) :
    MixedLimit s q (fun r p => F r p * G r p) (fun p => f p * g p) := by
  refine ⟨hf.smooth.mul hg.smooth, ?_, ?_⟩
  · filter_upwards [hf.regular, hg.regular] with r hr hr'
    exact hr.mul hr'
  intro n I
  let e := expansion I
  rw [e.mul _ hf.smooth hg.smooth]
  have h := (hf.value.mul (hg.tends I)).add (tendsto_finsetSum (s := Finset.univ) fun i _ =>
    (hf.tends (e.part i).left).mul (hg.tends (e.part i).right))
  apply h.congr'
  filter_upwards [hf.regular, hg.regular] with r hr hr'
  exact (e.mul s hr hr' q).symm

/-- Squaring the delayed input. -/
theorem sq (hf : MixedLimit s q F f) :
    MixedLimit s q (fun r p => F r p ^ 2) (fun p => f p ^ 2) := by
  simpa only [pow_two] using hf.mul hf

/-- Finite summation, used for the two matrix indices. -/
theorem sum {ι : Type} [Fintype ι] {F : ι → ℕ → Phase → ℝ} {f : ι → Phase → ℝ}
    (hf : ∀ i, MixedLimit s q (F i) (f i)) :
    MixedLimit s q (fun r p => ∑ i, F i r p) (fun p => ∑ i, f i p) := by
  have hr := eventually_all.mpr fun i => (hf i).regular
  refine ⟨ContDiff.sum (fun i _ => (hf i).smooth), ?_, ?_⟩
  · filter_upwards [hr] with r h
    exact ContDiff.sum fun i _ => h i
  intro n I
  rw [mixed_sum I s _ f (fun i _ => (hf i).smooth)]
  apply (tendsto_finsetSum _ (fun i _ => (hf i).tends I)).congr'
  filter_upwards [hr] with r h
  exact (mixed_sum I s _ (fun i => F i r) (fun i _ => h i) q).symm

/-- Expressing a differentiated Y-Hessian as a sum of four longer words. -/
theorem hessian (hf : MixedLimit s q F f) (i j : Fin 3) :
    MixedLimit s q (fun r p => fderiv ℝ (fderiv ℝ (F r)) p (yDir s i) (yDir s j))
      (fun p => fderiv ℝ (fderiv ℝ f) p (yDir s i) (yDir s j)) := by
  refine ⟨hessian_smooth _ _ hf.smooth, hf.regular.mono (fun _ h => hessian_smooth _ _ h), ?_⟩
  intro n I
  have h (b : Bool) := (hf.tends (prepend (false, i) (prepend (b, j) I))).add
    (hf.tends (prepend (true, i) (prepend (b, j) I)))
  simp only [mixed_hessian I s _ _ hf.smooth, hessian_mixed I s hf.smooth,
    yGrad_mixed _ s hf.smooth]
  apply ((h false).add (h true)).congr'
  filter_upwards [hf.regular] with r hr
  simp only [mixed_hessian I s _ _ hr, hessian_mixed I s hr, yGrad_mixed _ s hr]

end MixedLimit
end Landau.Limit
