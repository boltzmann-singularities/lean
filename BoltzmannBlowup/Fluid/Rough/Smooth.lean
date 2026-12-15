module

public import BoltzmannBlowup.Fluid.Rough.Convolution

/-!
# Joint continuity of regularisation in the X distance

A common averaging kernel regularises the value and each gradient
column. We combine Lᵖ contraction and translation continuity to obtain
the joint limit used for `eq:profile`, including vanishing scale.

Remark 2 after Theorem 1. Main declarations
`classical_moll`, `average_contract`, `joint`, `two_centres`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

/-- Apply the same mollification to the four spatial fields. -/
def average (a : ℝ) (A : Data) : Data :=
  (moll a A.1, fun i => moll a (A.2 i))

variable {A B : Data} {a b : ℝ}

/-- Zero translation leaves every representative unchanged. -/
theorem average_zero (A : Data) : average 0 A = A := by
  simp only [average, moll_zero]

/-- Integrability of the averaged data at arbitrary translation scales. -/
theorem FiniteX.average_mem (hm : FiniteX A) (a : ℝ) : FiniteX (average a A) :=
  ⟨(moll_bound (by norm_num) (by norm_num) hm.value a).2.1,
    fun i => (moll_bound (by norm_num) (by norm_num) (hm.column i) a).2.1⟩

/-- Positive averaging produces precisely the graph of the classical
derivative. -/
theorem classical_moll (ha : 0 < a) (hm : FiniteX A) (hw : Weak A) :
    classical (moll a A.1) = average a A :=
  Prod.ext rfl (funext (moll_deriv ha hm hw))

/-- Nonexpansion of the full sum norm in the data variable. -/
theorem average_contract (hm : FiniteX A) (hn : FiniteX B) (a : ℝ) :
    size (average a A - average a B) ≤ size (A - B) :=
  add_le_add (moll_contract (by norm_num) (by norm_num) hm.value hn.value a)
    (Finset.sum_le_sum fun i _ =>
      moll_contract (by norm_num) (by norm_num) (hm.column i) (hn.column i) a)

/-- Strong continuity in the averaging scale. -/
theorem average_cont (hm : FiniteX A) (b : ℝ) :
    Tendsto (fun a => size (average a A - average b A)) (𝓝 b) (𝓝 0) := by
  have hv := moll_cont (by norm_num) (by norm_num) hm.value b
  have hc : Tendsto (fun a => grad (average a A - average b A)) (𝓝 b) (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset Idx)) (M := ℝ)]
    exact tendsto_finsetSum _ fun i _ =>
      moll_cont (by norm_num) (by norm_num) (hm.column i) b
  have h := hv.add hc
  rw [zero_add] at h
  exact h

/-- Smoothing at a scale tending to zero approximates any fixed pair. -/
theorem average_limit (hm : FiniteX A) :
    Tendsto (fun a => size (average a A - A)) (𝓝 0) (𝓝 0) := by
  simpa only [average_zero] using average_cont hm 0

variable {α : Type*} {l : Filter α} {F G : α → Data}

/-- Simultaneous continuity in the field and scale. -/
theorem joint {r : α → ℝ} (hm : FiniteX A) (hf : ∀ᶠ x in l, FiniteX (F x))
    (hd : Tendsto (fun x => size (F x - A)) l (𝓝 0)) (hr : Tendsto r l (𝓝 b)) :
    Tendsto (fun x => size (average (r x) (F x) - average b A)) l (𝓝 0) := by
  have h := hd.add ((average_cont hm b).comp hr)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => size_nonneg _) ?_
  filter_upwards [hf] with x hx
  exact (triangle (hx.average_mem (r x)) (hm.average_mem (r x)) (hm.average_mem b)).trans
    (add_le_add_left (average_contract hx hm (r x)) _)

/-- Two sets of representatives converging to the same pair have
vanishing distance. -/
theorem dist_limit (ha : FiniteX A) (hf : ∀ᶠ x in l, FiniteX (F x))
    (hg : ∀ᶠ x in l, FiniteX (G x))
    (h₁ : Tendsto (fun x => size (F x - A)) l (𝓝 0))
    (h₂ : Tendsto (fun x => size (G x - A)) l (𝓝 0)) :
    Tendsto (fun x => size (F x - G x)) l (𝓝 0) := by
  have h := h₁.add h₂
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => size_nonneg _) ?_
  filter_upwards [hf,hg] with x hx hy
  rw [symm (G x) A]
  exact triangle hx ha hy

/-- Mollification error relative to an approximate centre. -/
theorem average_error (ha : FiniteX A) (hb : FiniteX B) (r : ℝ) :
    size (average r A - A) ≤ 2 * size (A - B) + size (average r B - B) := by
  have h := triangle (ha.average_mem r) (hb.average_mem r) ha
  have h' := triangle (hb.average_mem r) hb ha
  rw [symm B A] at h'
  linarith only [h, h', average_contract ha hb r]

/-- Compare two averages through common rough centres, allowing a
different translation scale on each side. -/
theorem two_centres {C : Data} (ha : FiniteX A) (hb : FiniteX B)
    (hc : FiniteX C) (r s : ℝ) :
    size (average r A - average s B) ≤
      size (A - C) + size (average r C - average s C) + size (B - C) := by
  have h := triangle (ha.average_mem r) (hc.average_mem r) (hb.average_mem s)
  have h' := triangle (hc.average_mem r) (hc.average_mem s) (hb.average_mem s)
  have h'' := average_contract hc hb s
  rw [symm C B] at h''
  linarith only [h, h', average_contract ha hc r, h'']

end BoltzmannBlowup.Fluid.Rough
