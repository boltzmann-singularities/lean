module

public import BoltzmannBlowup.Fluid.TruncatedJets.Interpolation
public import BoltzmannBlowup.Fluid.Regular.TimeRegularity

/-!
# From phase jets to regularity along the physical flow

§5.2, `eq:control`. Mixed position and velocity derivatives are evaluations of the
phase jets. Uniform rapid velocity bounds therefore allow the full
closed-interval time regularity theorem to be applied to each exact cut.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)
open BoltzmannBlowup.Fluid.Classical (jet)
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {U : ℝ} {F G : Gas}

/-- All polynomial phase weights of all phase derivatives, uniform on a closed slab. -/
def RapidPhase (U : ℝ) (F : Gas) : Prop :=
  ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
    (1 + ‖z‖)^k * ‖jet m F t z‖ ≤ C

/-- The rapid phase estimates are stable under superposition. -/
theorem RapidPhase.add (hf : RapidPhase U F) (hg : RapidPhase U G)
    (hs : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (F t)))
    (ht : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (G t))) : RapidPhase U (F+G) := by
  intro m k
  obtain ⟨A,hA,ha⟩ := hf m k
  obtain ⟨B,hB,hb⟩ := hg m k
  refine ⟨A+B,add_nonneg hA hB,fun t h z => ?_⟩
  change (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ m
    (Function.uncurry (F t) + Function.uncurry (G t)) z‖ ≤ A+B
  rw [iteratedFDeriv_add_apply ((hs t h).of_le (by simp)).contDiffAt
    ((ht t h).of_le (by simp)).contDiffAt]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (ha t h z) (hb t h z)

/-- Independent polynomial powers of position and velocity. -/
theorem RapidPhase.separated (hf : RapidPhase U F) (m j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      bracket x ^ j * bracket v ^ k * ‖jet m F t (x,v)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf m (j+k)
  refine ⟨C,hC,fun t ht x v => le_trans ?_ (h t ht (x,v))⟩
  rw [pow_add]
  have hx := (bracket_le_norm x).trans (add_le_add le_rfl (norm_fst_le (x,v)))
  have hv := (bracket_le_norm v).trans (add_le_add le_rfl (norm_snd_le (x,v)))
  have := bracket_pos x
  have := bracket_pos v
  gcongr

/-- Recover a rapid velocity slab from the full estimates and joint continuity. -/
theorem RapidPhase.slab (hf : RapidPhase U F)
    (hs : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hc : Mild.Joint (Icc 0 U) F) : Classical.Slab U F := by
  refine ⟨hs,fun m k => ?_,hc⟩
  obtain ⟨C,hC,h⟩ := hf.separated m 0 k
  refine ⟨C,hC,fun t ht z => ?_⟩
  simpa only [pow_zero,one_mul,jet] using h t ht z.1 z.2

/-- Evaluation of a phase jet representing an arbitrary prescribed list of line
derivatives. This includes ordinary partial derivatives in any order. -/
theorem mixed_jet (l : List Phase) : ∃ n : ℕ, ∃ u : Fin n → Phase,
    ∀ f : Phase → ℝ, ContDiff ℝ ∞ f →
      InitialChain.mixed f l = (fun z => iteratedFDeriv ℝ n f z u) := by
  induction l with
  | nil => exact ⟨0,Fin.elim0,fun _ _ => rfl⟩
  | cons h l ih =>
    obtain ⟨n,u,he⟩ := ih
    refine ⟨n+1,Fin.cons h u,fun f hf => ?_⟩
    funext z
    have hd := hf.differentiable_iteratedFDeriv (m := n)
      (by exact_mod_cast WithTop.coe_lt_top n) z
    rw [InitialChain.mixed,he f hf,hd.iteratedFDeriv_succ_apply_left',Fin.cons_zero,Fin.tail_cons]
    exact (hd.continuousMultilinear_apply_const u).lineDeriv_eq_fderiv

/-- Arbitrary ordinary derivatives, multiplied by arbitrary position and velocity powers. -/
theorem RapidPhase.mixed (hf : RapidPhase U F)
    (hs : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (F t)))
    (l : List Phase) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      bracket x ^ j * bracket v ^ k *
        |InitialChain.mixed (Function.uncurry (F t)) l (x,v)| ≤ C := by
  obtain ⟨n,u,he⟩ := mixed_jet l
  obtain ⟨C,hC,h⟩ := hf.separated n j k
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ u
  refine ⟨‖L‖ * C,by positivity,fun t ht x v => ?_⟩
  rw [he _ (hs t ht),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (L.le_opNorm (jet n F t (x,v)))
    (mul_nonneg (pow_nonneg (bracket_pos _).le _) (pow_nonneg (bracket_pos _).le _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h t ht x v) (norm_nonneg _)

private theorem velocity_linear (hf : Classical.Slab U F) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      (1+‖z.2‖)^k * ‖jet m F t z‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := hf.bound m k
  refine ⟨2^k*A,by positivity,fun t ht z => ?_⟩
  have h : 1 + ‖z.2‖ ≤ 2 * bracket z.2 := by
    rw [two_mul]
    exact add_le_add (bracket_one _) (norm_le_bracket _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha t ht z) (by positivity)

/-- Joint continuity of the multilinear jets gives the physical mixed derivative fields. -/
theorem physical_jets (hf : Classical.Slab U F)
    (hc : ∀ m, ContinuousOn (Function.uncurry (jet m F)) (Icc 0 U ×ˢ univ)) :
    Regular.PhysicalJets U (fun t => Function.uncurry (F t)) := by
  refine ⟨fun l => ?_,fun l h t ht z => ?_⟩
  · obtain ⟨n,u,he⟩ := mixed_jet l
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ u
    refine ⟨(L.continuous.comp_continuousOn (hc n)).congr ?_,fun k => ?_⟩
    · intro p hp
      exact congrFun (he _ (hf.smooth p.1 hp.1)) p.2
    · obtain ⟨A,hA,ha⟩ := velocity_linear hf n k
      refine ⟨‖L‖ * A,by positivity,fun t ht z => ?_⟩
      rw [Regular.phaseJet,he _ (hf.smooth t ht),← Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (L.le_opNorm (jet n F t z)) (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ha t ht z) (norm_nonneg _)
  · obtain ⟨n,u,he⟩ := mixed_jet l
    have hd : DifferentiableAt ℝ (InitialChain.mixed (Function.uncurry (F t)) l) z := by
      rw [he _ (hf.smooth t ht)]
      exact ((hf.smooth t ht).differentiable_iteratedFDeriv (m := n)
        (by exact_mod_cast WithTop.coe_lt_top n) z).continuousMultilinear_apply_const u
    exact (hd.lineDifferentiableAt (v := h)).hasLineDerivAt

end BoltzmannBlowup.Fluid.TruncatedJets
