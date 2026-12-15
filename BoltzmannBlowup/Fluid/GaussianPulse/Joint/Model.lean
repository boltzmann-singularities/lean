module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Bound
public import BoltzmannBlowup.Fluid.Classical.Initial
public import BoltzmannBlowup.Fluid.Pulse.Pullback

/-!
# Composition with the initial moving frame

The commuting derivatives of §5 (`eq:control`) act through similarities
and velocity translations. Bounded smooth models of these actions give
uniform derivative estimates at the identity. The change of scale in
the model parameters costs its norm to at most the derivative order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

/-- The parameter of a moving frame in normalised packet coordinates. -/
def parameter (ε D : ℝ) (a : Motion) (q : Phase) : Param :=
  D • jointPull ε (a.coordinates q)

/-- The parameter vanishes at the identity motion. -/
theorem parameter_zero (ε D : ℝ) (a : Motion) : parameter ε D a 0 = 0 := by
  rw [parameter, a.coordinates_zero, map_zero]
  exact smul_zero (A := Param) D

/-- Dependence of the parameter on the motion variables. -/
theorem parameter_smooth (ε D : ℝ) (a : Motion) : ContDiff ℝ ∞ (parameter ε D a) :=
  ((jointPull ε).contDiff.comp a.smooth_coordinates).const_smul D

variable {M : ℝ}

/-- Composition with normalised simultaneous increments. The cost of the
normalisation is isolated in the factor $D^m$. -/
theorem compose_bound (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ {D : ℝ}, 1 ≤ D →
      ∀ {g : Param → ℝ}, ContDiff ℝ ∞ g → ∀ {B : ℝ},
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i g 0‖ ≤ B) →
      Jets.Bound m (g ∘ parameter ε D a) (C * D^m * B) := by
  let R := 1 + ‖jointPull ε‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg (jointPull ε))
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hM' : 0 < M := zero_lt_one.trans_le hM
  refine ⟨m.factorial * R^m * M^m, by positivity, fun {a} ha {D} hD {g} hg {B} hb => ?_⟩
  let L := D • jointPull ε
  have hD' := zero_lt_one.trans_le hD
  have hL : ‖L‖ ≤ D * R := by
    unfold L
    exact (norm_smul_of_nonneg hD'.le (jointPull ε)).le.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD'.le)
  have hB := (norm_nonneg (iteratedFDeriv ℝ m g 0)).trans (hb m le_rfl)
  have hh := hg.comp L.contDiff
  have hl (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (g ∘ L) (a.coordinates 0)‖ ≤ B * (D * R)^m := by
    rw [a.coordinates_zero]
    refine (jet_linear hg L 0 i).trans ?_
    rw [map_zero]
    exact mul_le_mul (hb i hi)
      ((pow_le_pow_left₀ (norm_nonneg L) hL _).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hD hR) hi))
      (by positivity) hB
  refine ⟨_, EventuallyEq.rfl, hg.comp (parameter_smooth ε D a), fun i hi => ?_⟩
  refine (Classical.chain_bound hh a.smooth_coordinates i 0 hM
    (fun j hj => hl j (hj.trans hi)) (fun j hj hj' => ha.parameters j hj (hj'.trans hi))).trans ?_
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi :
      (i.factorial:ℝ) ≤ m.factorial) (by positivity))
    (pow_le_pow_right₀ hM hi) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

/-- A compact family of smooth models controls the derivatives of every
function that agrees with a model in a neighbourhood of the identity. -/
theorem model_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E × Param → ℝ} (hG : ContDiff ℝ ∞ G) (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ {D : ℝ}, 1 ≤ D →
      ∀ p : E, ‖p‖ ≤ 4 → ∀ {f : Phase → ℝ} {B : ℝ}, 0 ≤ B →
      (f =ᶠ[𝓝 0] fun q => B * G (p,parameter ε D a q)) →
      Jets.Bound m f (C * D^m * B) := by
  obtain ⟨C,hC,hc⟩ := jet_ball hG m 4
  obtain ⟨A,hA,ha⟩ := compose_bound ε m hM
  let L := ContinuousLinearMap.inr ℝ E Param
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
    change ‖((0:E),q)‖ ≤ _
    rw [Prod.norm_def,norm_zero,one_mul]
    exact max_le (norm_nonneg _) le_rfl
  refine ⟨A*C, by positivity, fun {a} ht {D} hD p hp {f B} hB he => ?_⟩
  have hh : ContDiff ℝ ∞ (fun q : Param => G (p,q)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hb (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i (fun q => G (p,q)) 0‖ ≤ C := by
    have hu : ‖(p,(0:Param))‖ ≤ 4 := by
      rw [Prod.norm_def, norm_zero]
      exact max_le hp (by norm_num)
    have hl := jet_affine hG L (p,0) i
    have hv : (fun q : Param => G ((p,0)+L q)) = fun q => G (p,q) := by
      funext q
      congr 1
      apply Prod.ext <;> simp [L]
    rw [hv] at hl
    exact hl.trans ((mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ i G (p,0)))
      (pow_le_one₀ (norm_nonneg L) hL)).trans (hc _ hu i hi))
  obtain ⟨u,hu,hs,hd⟩ := (ha ht hD hh hb).scale hB
  exact ⟨u, he.trans hu, hs, fun i hi => (hd i hi).trans_eq (by ring)⟩

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
