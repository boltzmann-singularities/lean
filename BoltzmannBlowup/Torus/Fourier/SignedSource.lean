module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Regularity.Signed

/-!
# The signed source of a gas in a signed class (`eq:signed`)

Lemmas for `source_class` (`Torus/Fourier/SignedClass.lean`) and `signed_iteration`
(`Torus/Fourier/SignedInput.lean`): the source `source g` of a gas bounded by `C W` on
the slab is periodic, Borel and bounded by `2C²(Cg₀ + Cρ₀) W` on the slab.
The bound comes from the line estimates of the weight (`SBall.integral_le`)
applied to the truncation of `g` to the slab. The signed map `signedMap d`
of `Torus/Fourier/Variables.lean` is definitionally the map `signedSlabMap d` of
`Torus/Regularity/Signed.lean`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The two presentations of the signed map (2.9) agree. -/
theorem fourierSigned_signedMap_eq (d : ℝ) : signedMap d = signedSlabMap d := rfl

/-- The two presentations of the signed iterates (2.9) agree. -/
private theorem fourierSigned_fSignedIter_eq (d : ℝ) (n : ℕ) : fSignedIter d n = signedIter d n := rfl

private theorem fourierSigned_flight_lat (t s : ℝ) (x v : Vel) (k : Lattice) :
    flight t s (x + lat k) v = flight t s x v + lat k := by
  unfold flight; abel

/-- The collision term of a periodic gas is periodic. -/
private theorem fourierSigned_collisionRhs_periodic {g : Gas} (hg : Periodic g) (s : ℝ) (y v : Vel)
    (k : Lattice) : collisionRhs κ g s (y + lat k) v = collisionRhs κ g s y v := by
  have hg' : ∀ t x v (k : Lattice), g t (x + lat k) v = g t x v := hg
  simp only [collisionRhs, gain, gainTerm, loss, hg']

/-- The source of a periodic gas is periodic. -/
private theorem fourierSigned_source_periodic {g : Gas} (hg : Periodic g) : Periodic (source g) := by
  intro t x v k
  simp only [source, fourierSigned_flight_lat, fourierSigned_collisionRhs_periodic hg]

/-- The source of a Borel gas is Borel. -/
private theorem fourierSigned_source_borel {g : Gas} (hg : BorelGas g) : BorelGas (source g) := by
  have hm := (collisionRhs_measurable hg).comp
    (show Measurable (fun z : (ℝ × Vel × Vel) × ℝ =>
      (z.2, flight z.1.1 z.2 z.1.2.1 z.1.2.2, z.1.2.2)) by unfold flight; fun_prop)
  exact measurable_interval_integral hm
    (show Measurable (fun _ : ℝ × Vel × Vel => (0 : ℝ)) from measurable_const) measurable_fst

/-- The collision term at time `s` depends only on the slice at time `s`. -/
private theorem fourierSigned_collisionRhs_congr {f g : Gas} {s : ℝ} (h : f s = g s) (y v : Vel) :
    collisionRhs κ f s y v = collisionRhs κ g s y v := by
  simp only [collisionRhs, gain, loss, h]

/-- The truncation of a gas to the slab `[0,2]`. -/
private def fourierSignedTrunc (g : Gas) : Gas := fun t x v => if t ∈ Icc (0 : ℝ) 2 then g t x v else 0

/-- The source of a gas in a signed class is in a signed class, with an
explicit constant. -/
theorem fourierSigned_source_class {C : ℝ} {g : Gas} (hg : SignedClass C g) :
    SignedClass (2 * C * C * (Cg₀ + Cρ₀)) (source g) := by
  have hC : 0 ≤ C := by
    have h1 := hg.bound 0 (by norm_num) 0 0
    have h2 := W_pos 0 0 0
    by_contra hneg
    have hneg' := lt_of_not_ge hneg
    nlinarith [abs_nonneg (g 0 0 0)]
  have hT : SBall W C (fourierSignedTrunc g) := by
    refine ⟨Measurable.ite (measurableSet_Icc.preimage measurable_fst) hg.borel
      measurable_const, fun t x v => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 2
    · simp only [fourierSignedTrunc, ht, ↓reduceIte]; exact hg.bound t ht x v
    · simp only [fourierSignedTrunc, ht, ↓reduceIte, abs_zero]
      exact mul_nonneg hC (W_pos t x v).le
  refine ⟨fourierSigned_source_borel hg.borel, fourierSigned_source_periodic hg.periodic, fun t ht x v => ?_⟩
  have he : source g t x v = ∫ s in Icc 0 t, collisionRhs κ (fourierSignedTrunc g) s (flight t s x v) v := by
    unfold source
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
    refine fourierSigned_collisionRhs_congr ?_ _ _
    funext y w
    simp only [fourierSignedTrunc, hs2, ↓reduceIte]
  rw [he]
  have h2 := hT.integral_le W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg hC ht x v
  have hP := (W_lineWeight₀.majorant t x v).2
  have := Cρ₀_nonneg; have := Cg₀_nonneg
  refine h2.trans ?_
  calc 2 * C * C * (Cg₀ * P v + Cρ₀ * W t x v)
      ≤ 2 * C * C * (Cg₀ * W t x v + Cρ₀ * W t x v) := by gcongr
    _ = 2 * C * C * (Cg₀ + Cρ₀) * W t x v := by ring

/-- Free transport of the datum is periodic. -/
private theorem fourierSigned_free_periodic (d : ℝ) : Periodic (free d) := by
  intro t x v k
  simp only [free]
  rw [show x + lat k - t • v = (x - t • v) + lat k by abel, datum_periodic]

/-- The signed map preserves periodicity. -/
private theorem fourierSigned_signedMap_periodic (d : ℝ) {g : Gas} (hg : Periodic g) :
    Periodic (signedMap d g) := by
  intro t x v k
  simp only [signedMap, fourierSigned_free_periodic d t x v k, fourierSigned_source_periodic hg t x v k]

/-- The signed iterates are periodic. -/
theorem fourierSigned_fSignedIter_periodic (d : ℝ) (n : ℕ) : Periodic (fSignedIter d n) := by
  induction n with
  | zero => intro t x v k; rfl
  | succ n ih => exact fourierSigned_signedMap_periodic d ih

end BoltzmannBlowup.Torus
