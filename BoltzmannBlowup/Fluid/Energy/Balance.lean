module

public import BoltzmannBlowup.Fluid.Energy.Rate

/-!
# Energy balance in free transport coordinates

This proves the scalar product step of `sec:regular` without requiring a
time derivative at a fixed position. The pointwise identity is integrated
over the initial phase points, and measure preservation of the free shear
returns the balance in the original variables. The main result is
`Evolves.balance`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

variable {ε S A B c t : ℝ} {f q : Series}

/-- Differentiation of the discounted square along a free line. -/
theorem Evolves.discounted (h : Evolves ε S f q) (c : ℝ)
    (ht : t ∈ Icc 0 S) (z : Phase) :
    HasDerivWithinAt (fun s => Real.exp (-c * s) * follow ε f s z ^ 2)
      (squareRate c (follow ε f) (follow ε q) t z) (Icc 0 S) t := by
  have hd : HasDerivWithinAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c))
      (Icc 0 S) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (-c)).hasDerivWithinAt (s := Icc 0 S)).exp
  refine (hd.mul ((h t ht z).fun_pow 2)).congr_deriv ?_
  unfold squareRate
  norm_num
  ring

/-- Pointwise identity before integration in phase space. -/
theorem Evolves.balance_point (h : Evolves ε S f q) (c : ℝ) (hf : Strip S f) (hq : Strip S q)
    (ht : t ∈ Icc 0 S) (z : Phase) :
    Real.exp (-c * t) * follow ε f t z ^ 2 =
      f 0 z ^ 2 + ∫ s in Icc 0 t, squareRate c (follow ε f) (follow ε q) s z := by
  have hc : ContinuousOn (fun s => squareRate c (follow ε f) (follow ε q) s z) (Icc 0 S) :=
    (continuousOn_squareRate c (hf.following ε) (hq.following ε)).comp
      (s := Icc 0 S) (f := fun s => (s, z)) (by fun_prop) (fun _ hs => ⟨hs, mem_univ _⟩)
  have hp := timeIntegral_of_derivWithin
    (f := fun s => Real.exp (-c * s) * follow ε f s z ^ 2)
    hc (fun _ hs => h.discounted c hs z) ht
  simpa only [mul_zero, Real.exp_zero, one_mul, follow, freeX, zero_div, zero_smul,
    add_zero, Prod.mk.eta] using hp

/-- The integrated rate is unchanged by pulling back both fields. -/
theorem rate_follow (ε c t : ℝ) (f q : Series) :
    rate c (follow ε f) (follow ε q) t = rate c f q t :=
  integral_flight_shear (t / ε) (squareRate c f q t)

/-- Transport is isometric for every squared norm. -/
theorem square_follow (ε t : ℝ) (f : Series) :
    (∫ z, follow ε f t z ^ 2 ∂phaseVolume) = ∫ z, f t z ^ 2 ∂phaseVolume :=
  integral_flight_shear (t / ε) (fun z => f t z ^ 2)

/-- Discounted energy balance on a closed interval, with no spatial
boundary terms. -/
theorem Evolves.balance (h : Evolves ε S f q) (hc : 0 ≤ c) (hf : Strip S f) (hq : Strip S q)
    (hA : ∀ u ∈ Icc 0 S, SquareBound phaseVolume (f u) A)
    (hB : ∀ u ∈ Icc 0 S, SquareBound phaseVolume (q u) B)
    (ht : t ∈ Icc 0 S) :
    Real.exp (-c * t) * (∫ z, f t z ^ 2 ∂phaseVolume) =
      (∫ z, f 0 z ^ 2 ∂phaseVolume) + ∫ s in Icc 0 t, rate c f q s := by
  have hi := squareRate_integrable hc (hf.following ε) (hq.following ε)
    (fun u hu => (hA u hu).comp (measurePreserving_flight_shear (u / ε)))
    (fun u hu => (hB u hu).comp (measurePreserving_flight_shear (u / ε)))
  have hj : Integrable (Function.uncurry (squareRate c (follow ε f) (follow ε q)))
      ((volume.restrict (Icc 0 t)).prod phaseVolume) :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono
      (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  have hz : 0 ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  calc
    _ = ∫ z, Real.exp (-c * t) * follow ε f t z ^ 2 ∂phaseVolume := by
      rw [integral_const_mul, square_follow]
    _ = ∫ z, f 0 z ^ 2 + (∫ s in Icc 0 t, squareRate c (follow ε f) (follow ε q) s z)
        ∂phaseVolume := integral_congr_ae (ae_of_all _ (h.balance_point c hf hq ht))
    _ = _ := by
      have hi' : Integrable
          (fun z => ∫ s in Icc 0 t, squareRate c (follow ε f) (follow ε q) s z) phaseVolume :=
        hj.integral_prod_right
      rw [integral_add (hA 0 hz).int hi', ← integral_integral_swap hj]
      exact congrArg ((∫ z, f 0 z ^ 2 ∂phaseVolume) + ·)
        (integral_congr_ae (ae_of_all _ fun s => rate_follow ε c s f q))

end BoltzmannBlowup.Fluid.Energy
