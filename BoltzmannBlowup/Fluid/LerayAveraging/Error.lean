module

public import BoltzmannBlowup.Fluid.LerayAveraging.Selection
public import BoltzmannBlowup.Fluid.LerayAveraging.Localization

/-!
# A uniform sampling error bound

To pass from the averaged pairing to the velocity moment in
Remark 4 (`sec:conclude`), the forward flight is removed by
Cauchy–Schwarz on an enlarged box. This estimate is independent of the
pointwise size of the test function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {w : ST → ℝ} {f : ST × Vel → ℝ} {M δ U V C D E s : ℝ}
  {e : ℕ → ℝ} {H : ℕ → Gas} {ψ : Vel → ℝ}

/-- A bound for the squared norm of the test on a product with the velocity ball. -/
def testMass (M V : ℝ) := M * ((BV V).real univ + 1)

/-- The sampling error for tests supported in the prescribed space-time box. -/
theorem sample_error {ε : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hw : SquareBound volume w M) (hk : ∀ z ∉ region U V, w z = 0)
    (hf : SquareBound (volume.prod (BV V)) f C)
    (hb : SquareBound (phaseBox U V) (fun p => f (move ε s p) - f p) (δ ^ 2 / testMass M V)) :
    sample ε V w f 0 ≤ sample ε V w f s + δ := by
  have hp : phaseBox U V ≤ volume.prod (BV V) := by
    rw [phaseBox, box_eq]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hw' := reduce (lift hw (BV V)) hp
  have hw'' := hw'.widen (show M * (BV V).real univ ≤ testMass M V from
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hM.le)
  have hm : 0 < testMass M V := by unfold testMass; positivity
  have hd : sample ε V w f 0 - sample ε V w f s =
      ∫ p : ST × Vel, w p.1 * (f p - f (move ε s p)) ∂phaseBox U V := by
    rw [phaseBox, box_eq, Measure.restrict_prod_eq_prod_univ,
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro p hp
        rw [hk p.1 (fun hz => hp ⟨hz, trivial⟩), zero_mul])]
    rw [sample, sample, ← integral_sub (sample_integrable hw hf ε 0)
      (sample_integrable hw hf ε s)]
    simp only [travel, mul_zero, zero_smul, Prod.mk_zero_zero, add_zero, mul_sub]
    rfl
  rw [← sub_le_iff_le_add', hd]
  exact small_pair hm hδ hw'' (by simpa using hb.scale (-1))

/-- One interval of short flights works for every index and every test
with the same prescribed squared norm. -/
theorem Family.interval (h : Family e H) (hU : 0 < U) (hV : 0 < V) (hM : 0 < M)
    (hψ : Window ψ V D) (hδ : 0 < δ) (he : ∀ n, e n ∈ Icc 0 E)
    (hb : ∀ n, SquareBound volume (restrictTime (U + E) (H n)) C) :
    ∃ r > (0 : ℝ), ∀ s ∈ Icc 0 r, ∀ n, ∀ w : ST → ℝ, SquareBound volume w M →
      (∀ z ∉ region U V, w z = 0) →
      let f := cap (U + E) ψ (H n)
      sample (e n) V w f 0 ≤ sample (e n) V w f s + δ := by
  have hm : 0 < testMass M V := by unfold testMass; positivity
  have hd := hψ.positive
  let κ := δ ^ 2 / testMass M V
  have hκ : 0 < κ := by unfold κ; positivity
  have hh := h.short U V (κ / D ^ 2) hU hV (by positivity)
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem hh (Icc_mem_nhdsGE zero_lt_one))
  refine ⟨r, hr, fun s hs n w hw hk => ?_⟩
  have hsmall := cap_error (he n) (hr' hs).2 hψ (hb n) ((hr' hs).1 n)
  rw [mul_div_cancel₀ _ (by positivity : D ^ 2 ≠ 0)] at hsmall
  exact sample_error hM hδ hw hk (cap_bound hψ (hb n)) hsmall

end BoltzmannBlowup.Fluid.LerayAveraging
