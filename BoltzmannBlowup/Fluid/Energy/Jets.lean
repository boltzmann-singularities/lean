module

public import BoltzmannBlowup.Fluid.Energy.Embedding
public import BoltzmannBlowup.Fluid.Energy.Microscopic

/-!
# Energy of the spatial derivatives

In §2, `sec:regular`, write spatial derivatives as phase functions via
`jet`. `Controlled.sub` applies the regularity bounds to a difference
and `jet_product` treats a collision with any distribution of up to six
spatial derivatives between the two factors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

/-- A spatial derivative as a function of time and the phase point. -/
def jet (l : List (Fin 3)) (f : Gas) (t : ℝ) (z : Phase) := xJet l (f t) z.1 z.2

variable {f g : Gas} {S A B t : ℝ} {l : List (Fin 3)}

/-- Each jet has its own squared L² bound on phase space. -/
theorem Controlled.square (hf : Controlled S f A) (hl : l.length ≤ 6) (ht : t ∈ Icc 0 S) :
    SquareBound phaseVolume (jet l f t) A :=
  ⟨((hf.regularSlice ht).cont l hl).measurable, (hf.phase l hl t ht).1,
    (hf.phase l hl t ht).2⟩

/-- The squared norm is bounded by the *current* energy. -/
theorem Controlled.energy_square (hf : Controlled S f A) (hl : l.length ≤ 6)
    (ht : t ∈ Icc 0 S) : SquareBound phaseVolume (jet l f t) (energy (f t)) :=
  ⟨(hf.square hl ht).meas, (hf.square hl ht).int, jet_le_energy (f t) hl⟩

/-- Existence of each squared velocity integral. -/
theorem Controlled.square_slice (hf : Controlled S f A) (hl : l.length ≤ 6)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    SquareBound volume (atX (jet l f t) x) (sliceEnergy (jet l f t) x) :=
  ⟨(hf.square hl ht).meas.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop),
    hf.slice l hl t ht x, le_rfl⟩

/-- Uniform velocity bound when the jet carries at most three derivatives. -/
theorem Controlled.uniform_slice (hf : Controlled S f A) (hl : l.length ≤ 3)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    SquareBound volume (atX (jet l f t) x) (embedding * energy (f t)) :=
  (hf.square_slice (hl.trans (by decide)) ht x).widen ((hf.regularSlice ht).embed hl x)

private theorem xDeriv_sub {u v : Vel → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (l : List (Fin 3)) :
    xDeriv l (u - v) = xDeriv l u - xDeriv l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [xDeriv, ih, Pi.sub_apply]
    rw [fderiv_sub ((smooth_xDeriv hu l).differentiable (by simp) x)
      ((smooth_xDeriv hv l).differentiable (by simp) x), sub_apply]

/-- Coordinate derivatives commute with subtraction. -/
theorem jet_sub (hf : Controlled S f A) (hg : Controlled S g B)
    (l : List (Fin 3)) (ht : t ∈ Icc 0 S) :
    jet l (f - g) t = fun z => jet l f t z - jet l g t z := by
  funext z
  exact congrFun (xDeriv_sub (hf.smooth t ht z.2) (hg.smooth t ht z.2) l) z.1

/-- Spatial control for the difference of two profiles. -/
theorem Controlled.sub (hf : Controlled S f A) (hg : Controlled S g B) :
    Controlled S (f - g) (2 * (A + B)) where
  smooth t ht v := (hf.smooth t ht v).sub (hg.smooth t ht v)
  xcont l hl := ((hf.xcont l hl).sub (hg.xcont l hl)).congr
    (fun z hz => congrFun (jet_sub hf hg l hz.1) z.2)
  bound l hl := by
    obtain ⟨C, hC, hc⟩ := hf.bound l hl
    obtain ⟨D, hD, hd⟩ := hg.bound l hl
    refine ⟨C + D, add_nonneg hC hD, fun t ht x v => ?_⟩
    change |jet l (f - g) t (x, v)| ≤ _
    rw [jet_sub hf hg l ht]
    exact (abs_sub _ _).trans (add_le_add (hc t ht x v) (hd t ht x v))
  slice l hl t ht x := by
    change Integrable (fun v => jet l (f - g) t (x, v) ^ 2)
    rw [jet_sub hf hg l ht]
    exact ((hf.square_slice hl ht x).sub (hg.square_slice hl ht x)).int
  phase l hl t ht := by
    have h : SquareBound phaseVolume (jet l (f - g) t) (2 * (A + B)) := by
      rw [jet_sub hf hg l ht]
      exact (hf.square hl ht).sub (hg.square hl ht)
    exact ⟨h.int, h.le⟩

/-- A product rule term has at least one factor with at most three
derivatives. Take that factor uniformly in position. -/
theorem jet_product {i j : List (Fin 3)} (hf : Controlled S f A) (hg : Controlled S g B)
    (hij : i.length + j.length ≤ 6) (ht : t ∈ Icc 0 S) :
    Microscopic (collision (jet i f t) (jet j g t))
      (embedding * energy (f t) * energy (g t)) := by
  have hi : i.length ≤ 6 := by omega
  have hj : j.length ≤ 6 := by omega
  have hfi := hf.energy_square hi ht
  have hgj := hg.energy_square hj ht
  by_cases h : i.length ≤ 3
  · refine microscopic_collision (a := fun _ => embedding * energy (f t))
      hfi.meas hgj.meas (ae_of_all _ (hf.uniform_slice h ht)) hgj.atX_ae
      (hgj.slice_int.const_mul _) ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgj.slice_le (mul_nonneg embedding_pos.le (energy_nonneg _))
  · have h' : j.length ≤ 3 := by omega
    refine microscopic_collision (b := fun _ => embedding * energy (g t))
      hfi.meas hgj.meas hfi.atX_ae (ae_of_all _ (hg.uniform_slice h' ht))
      (hfi.slice_int.mul_const _) ?_
    rw [integral_mul_const, mul_assoc embedding, mul_left_comm embedding]
    exact mul_le_mul_of_nonneg_right hfi.slice_le (mul_nonneg embedding_pos.le (energy_nonneg _))

end BoltzmannBlowup.Fluid.Energy
