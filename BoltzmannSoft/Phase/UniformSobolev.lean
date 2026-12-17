module

public import BoltzmannSoft.Phase.UniformDerivative
public import BoltzmannSoft.Phase.ShellSeries

/-!
# Uniformity of the Sobolev constants

Under the constant convention of §1.2, the displayed integer
Sobolev inequality of Theorem 1 (`theo:main`, §2.4) is uniform in
the initial amplitude and angular density. `field_integer_uniform`
and `field_fractional_uniform` give the bounds for each order,
using `field_derivatives_uniform` from the signed iteration.
`field_critical_uniform` and `partial_bound_uniform` retain the
same uniformity at the endpoint, including arbitrary partial sums.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannSoft.Regular BoltzmannSoft.LineEstimate
open BoltzmannSoft.Helmholtz BoltzmannSoft.PhaseDifference

namespace BoltzmannSoft.VelocityPartition

variable {S : ℝ}

/-- Both inequalities of the displayed integer estimate of §2.4, with
the actual spatial supremum of the differential iterate. A common
constant bounds the product uniformly over all angular laws. -/
theorem field_integer_pairing_uniform (k₀ : Kernel) (hS : 0 ≤ S) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ n : ℕ, ∀ t ∈ Icc 0 S,
      let G := power (stdOrthonormalBasis ℝ EuclideanPhase) j (field f n t)
      BddAbove (range fun z => ‖G z‖) ∧ Integrable (energy j (field f n t)) ∧
      (∫ ξ, energy j (field f n t) ξ) ≤ (∫ z, ‖field f n t z‖) * (⨆ z, ‖G z‖) ∧
      (∫ z, ‖field f n t z‖) * (⨆ z, ‖G z‖) ≤
        C * (mass f S n / R n ^ 2 * scalarProfile k (R n)) * radialWidth k (R n) ^ (2*j) := by
  obtain ⟨A,hA,ha⟩ := field_derivatives_uniform k₀ hT (2*j)
  let B := (1 + Helmholtz.factor * (Module.finrank ℝ EuclideanPhase : ℝ)) ^ j
  have hB : 0 < B := by
    have h := Helmholtz.factor_pos
    unfold B
    positivity
  refine ⟨4*B*A,by positivity,fun k hg hL d hd hs f hf n t ht => ?_⟩
  have hp := preFocus hf hd hs
  let b := stdOrthonormalBasis ℝ EuclideanPhase
  have hb (z : EuclideanPhase) := power_bound b (field_smooth hp hT ht n) j z
    (ha k hg hL d hd hs f hf n t ht z)
  let G := power b j (field f n t)
  let M := B * (A * (scalarProfile k (R n) * radialWidth k (R n) ^ (2*j)))
  have hdG : BddAbove (range fun z => ‖G z‖) := ⟨M,forall_mem_range.mpr hb⟩
  have hl (z) : ‖G z‖ ≤ ⨆ y, ‖G y‖ := le_ciSup hdG z
  have hu : (⨆ y, ‖G y‖) ≤ M := ciSup_le hb
  obtain ⟨hi,h⟩ := integer_bound b (field_regular hp hT ht n) j
    (field_memLp hp hT ht n) hl
  have hw := radial_pos k (R_pos n)
  have hv := scalarProfile_pos k (R_pos n)
  have hr := R_pos n
  have hm := mass_nonneg hf hS n
  dsimp only
  rw [energy_nat]
  refine ⟨hdG,hi,h,?_⟩
  exact (mul_le_mul (field_mass hf hd hs hS hT ht n) hu
    ((norm_nonneg _).trans (hl 0)) (by positivity)).trans_eq (by unfold M B; ring)

/-- The integer estimate with a common constant for every amplitude
and angular kernel at fixed γ,T,S,j. -/
theorem field_integer_uniform (k₀ : Kernel) (hS : 0 ≤ S) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ n : ℕ, ∀ t ∈ Icc 0 S, Integrable (energy j (field f n t)) ∧
      (∫ ξ, energy j (field f n t) ξ) ≤
        C * (mass f S n / R n ^ 2 * scalarProfile k (R n)) * radialWidth k (R n) ^ (2*j) := by
  obtain ⟨C,hC,h⟩ := field_integer_pairing_uniform k₀ hS hT j
  refine ⟨C,hC,fun k hg hL d hd hs f hf n t ht => ?_⟩
  obtain ⟨_,hi,h₁,h₂⟩ := h k hg hL d hd hs f hf n t ht
  exact ⟨hi,h₁.trans h₂⟩

/-- Real orders use two consecutive integer constants. -/
theorem field_fractional_uniform (k₀ : Kernel) (hS : 0 ≤ S) (hT : S < 1) {s : ℝ}
    (hs₀ : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ n : ℕ, ∀ t ∈ Icc 0 S, Integrable (energy s (field f n t)) ∧
      (∫ ξ, energy s (field f n t) ξ) ≤
        C * (mass f S n / R n ^ 2 * scalarProfile k (R n)) * radialWidth k (R n) ^ (2*s) := by
  let j := ⌊s⌋₊
  have hu : s ≤ (j+1 : ℕ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one s).le
  obtain ⟨A,hA,ha⟩ := field_integer_uniform k₀ hS hT j
  obtain ⟨B,hB,hb⟩ := field_integer_uniform k₀ hS hT (j+1)
  refine ⟨A+B,by positivity,fun k hg hL d hd hs f hf n t ht => ?_⟩
  exact adjacent_bound (Nat.floor_le hs₀) hu (radial_pos k (R_pos n))
    (field_regular (preFocus hf hd hs) hT ht n).integrable
    (ha k hg hL d hd hs f hf n t ht) (hb k hg hL d hd hs f hf n t ht)

private theorem index_eq {k k₀ : Kernel} (h : k.γ = k₀.γ) :
    sobolevIndex k = sobolevIndex k₀ := by simp only [sobolevIndex,degree,widthExponent,h]

/-- At the endpoint the shell coefficient is at most a common
constant times A_R. -/
theorem field_critical_uniform (k₀ : Kernel) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ n : ℕ, ∀ t ∈ Icc 0 S, Integrable (energy (sobolevIndex k) (field f n t)) ∧
      (∫ ξ, energy (sobolevIndex k) (field f n t) ξ) ≤ C * mass f S n := by
  have hw : 0 ≤ sobolevIndex k₀ := by linarith only [(sobolev_index_bounds k₀).1]
  obtain ⟨C,hC,h⟩ := field_fractional_uniform k₀ hS hT hw
  refine ⟨C,hC,fun k hg hL d hd hs f hf n t ht => ?_⟩
  have hh := h k hg hL d hd hs f hf n t ht
  rw [← index_eq hg] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hr := R_pos n
  have ha := mass_nonneg hf hS n
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact (mul_le_mul_of_nonneg_left (critical_factor k hr) (div_nonneg ha (sq_nonneg _))).trans_eq
    (div_mul_cancel₀ _ (by positivity))

/-- Every finite sum in the orthogonal Fourier coordinates of the
physical solution has the same uniform bound, with a factor for overlap. -/
theorem partial_bound_uniform (k₀ : Kernel) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ I : Finset ℕ, ∀ t ∈ Icc 0 S,
      IntegrablePhaseSobolev (sobolevIndex k) (partialSum f I t) ∧
      (∫ p, phaseWeight (sobolevIndex k) p * ‖realPhaseFourier (partialSum f I t) p‖ ^ 2
        ∂volume.prod volume) ≤ C * ∑ i ∈ I, mass f S i := by
  obtain ⟨C,hC,h⟩ := field_critical_uniform k₀ hS hT
  let B := overlapConstant (sobolevIndex k₀) (Module.finrank ℝ EuclideanPhase) 3
  have hB : 0 < B := by unfold B overlapConstant; positivity
  refine ⟨B*C,by positivity,fun k hg hL d hd hs f hf I t ht =>
    ⟨partial_sobolev hf hd hs hS hT I ht,?_⟩⟩
  have hp := preFocus hf hd hs
  have he := h k hg hL d hd hs f hf
  have h₂ (i : ℕ) : Integrable (fun z => ‖field f i t z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (field_regular hp hT ht i).integrable.aestronglyMeasurable).mp
      (field_memLp hp hT ht i)
  have hl : 1 ≤ 2 * sobolevIndex k := by linarith only [(sobolev_index_bounds k).1]
  have hu : 2 * sobolevIndex k ≤ 9 := by linarith only [(sobolev_index_bounds k).2]
  have hb := (sobolev_overlap hl hu (field_overlap f t I)
    (fun i _ => (field_regular hp hT ht i).integrable) (fun i _ => h₂ i)
    (fun i _ => (he i t ht).1)).2
  have hm := (partial_measurable hp hT ht I).complex_ofReal
  have hi := partial_integrable hf hd hs hS hT ht I
  unfold realPhaseFourier
  rw [phase_energy_eq hm hi.ofReal,partial_euclidean]
  refine hb.trans ?_
  rw [mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  have e : overlapConstant (sobolevIndex k) (Module.finrank ℝ EuclideanPhase) 3 = B :=
    congrArg (fun s => overlapConstant s (Module.finrank ℝ EuclideanPhase) 3) (index_eq hg)
  rw [e]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (he i t ht).2) hB.le

end BoltzmannSoft.VelocityPartition
