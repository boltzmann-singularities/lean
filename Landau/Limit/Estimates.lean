module

public import Landau.Limit.Spatial

/-!
# Passing the pointwise estimates to the limit

The initial value, lower estimate and both parts of (3.1) are closed
under the convergence established for §3.3. In particular the limiting
function has absolutely convergent Coulomb potentials at every point
before time one.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau.Limit.Convergent

variable {ε t : ℝ} {C : ℕ → ℝ} {n : ℕ} (X : Convergent ε C)

/-- Convergence of a fixed spatial word, in arbitrary frozen directions. -/
theorem tendsto_mixed (ht : t ∈ Ico (0 : ℝ) 1) (I : Word n) (s : ℝ) (q : Phase) :
    Tendsto (fun r => mixed I s (X.f r t) q) atTop
      (𝓝 (mixed I s (X.solution t) q)) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ (dir s ∘ I)).continuous
    |>.continuousAt.tendsto.comp (X.tendsto_jet ht n q)

/-- Convergence of the undifferentiated approximation. -/
theorem tendsto_value (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    Tendsto (fun r => X.f r t q) atTop (𝓝 (X.solution t q)) :=
  X.tendsto_mixed ht (n := 0) Fin.elim0 1 q

/-- The approximations all have precisely the prescribed initial value. -/
theorem initial_eq : X.solution 0 = initial := by
  ext q
  exact tendsto_nhds_unique (X.tendsto_value ⟨le_rfl, zero_lt_one⟩ q)
    (tendsto_const_nhds.congr' (.of_forall fun r => congrFun (X.valid r).initial_eq.symm q))

/-- The lower bound survives at all points. -/
theorem lower (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) : P q.1 q.2 / 2 ≤ X.solution t q := by
  apply ge_of_tendsto (X.tendsto_value ht q)
  filter_upwards [X.covers ht.2] with r hr
  exact (X.valid r).lower _ ⟨ht.1, hr⟩ q

/-- The full family of bounds (3.1), with no enlargement of constants. -/
theorem norm (k : ℕ) (ht : t ∈ Ico (0 : ℝ) 1) :
    NormBound k (1 - t) (C k) (X.solution t) := by
  intro n hn I q
  apply le_of_tendsto (X.tendsto_mixed ht I (1 - t) q).abs
  filter_upwards [X.covers ht.2] with r hr
  exact (X.valid r).norm _ _ ⟨ht.1, hr⟩ hn I q

/-- The order-two estimate for the difference from P in (3.1). -/
theorem close (ht : t ∈ Ico (0 : ℝ) 1) :
    NormBound 2 (1 - t) (C 2 * ε) (X.solution t - initial) := by
  intro n hn I q
  have hi : ContDiff ℝ ∞ initial := by
    rw [← X.initial_eq]
    exact X.smooth ⟨le_rfl, zero_lt_one⟩
  change |mixed I _ (fun p => X.solution t p - initial p) q| ≤ _
  rw [Bernstein.mixed_sub I _ (X.smooth ht) hi]
  apply le_of_tendsto ((X.tendsto_mixed ht I (1 - t) q).sub_const _).abs
  filter_upwards [X.covers ht.2] with r hr
  rw [← Bernstein.mixed_sub I _ ((X.valid r).smooth.smooth _ ⟨ht.1, hr⟩) hi]
  exact (X.valid r).close _ ⟨ht.1, hr⟩ hn I q

/-- Absolute convergence of the integral for the limiting matrix. -/
theorem potential (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    HasPotential (X.solution t ∘ shift (1 - t) q) :=
  (X.norm 0 ht).hasPotential (sub_pos.mpr ht.2) (X.smooth ht).continuous.measurable q

end Landau.Limit.Convergent
