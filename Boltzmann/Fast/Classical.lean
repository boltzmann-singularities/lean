module

public import Boltzmann.Fast.JointOn
public import Boltzmann.Uniqueness.Original
public import Boltzmann.Data.SchwartzJets

/-!
# The classical scattering equation for the Schwartz approximants

The smooth, rapidly decaying solutions of the corollary in §6 satisfy
the original equation also at the focusing time, even when k = 0 for
the untruncated data. To verify angular convergence at a fixed x we use
the profile bound at time one with exponent seven. This is permissible
because the solution has rapid velocity decay, and this exponent puts
all the allowed kernels strictly inside the range k ≥ 1.

Section 6 (`sec:consequences`). See `Fast.classical_of_localRapid` and `Fast.classical_slab`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool} {f : Gas} {g : Vel → Vel → ℝ}
    (hp : Parameters p γ s N) (L : AngularLaw s N)
include hp

/-- The seventh velocity power suffices to obtain the scattering limit
on the focusing slice without any spatial decay assumption. -/
theorem hasCollision_at_one (h : JetDecay (Icc 0 2) 7 f) (x v : Vel) :
    HasCollision γ L.μ (f 1 x) v (collision γ L.μ (f 1 x) (f 1 x) v) := by
  have ht : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  have hp' : Parameters 7 γ s N :=
    ⟨by norm_num, hp.γ_gt, hp.γ_le, hp.s_nonneg, hp.s_lt, hp.cutoff⟩
  have hk : k 7 γ s ≠ 0 := fun h => by linarith [(hp'.k_eq_zero_iff.mp h).2, hp'.d_lt]
  obtain ⟨C, hC, hb⟩ := h.bound [] 1 ht x
  have hs : ContDiff ℝ 2 (f 1 x) :=
    ((h.smooth 1 ht).comp (show ContDiff ℝ ∞ (fun w : Vel => (x,w)) by
      fun_prop)).of_le (by simp)
  have hx := Real.rpow_pos_of_pos (bracket_pos x) (-m 7)
  have hv : Uniqueness.Profile 7 1 x (C / bracket x ^ (-m 7)) (f 1 x) := by
    refine ⟨div_nonneg hC hx.le, hs.continuous, fun w => ?_⟩
    have hb' := hb.self_of_nhdsWithin ⟨ht, mem_univ x⟩ w
    simp only [chain_nil, Real.norm_eq_abs] at hb'
    rw [W, H, Y, sub_self, zero_smul, add_zero, mul_comm (bracket w ^ _), ← mul_assoc,
      div_mul_cancel₀ _ hx.ne']
    exact hb'
  exact hasCollision_of_integrable hp' L hv.continuous.measurable hv.nonneg
    (hv.tail (by norm_num)) (hv.integrable_at hp' L ht (fun h => (hk h).elim) (fun _ => hs) v)

/-- A locally uniform rapid velocity bound extends the equation through
the exceptional time along every characteristic. -/
theorem classical_of_localRapid (hs : Solves γ L.μ g f) (h : LocalRapid (Icc 0 2) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) : ClassicalAt γ L.μ f 2 t x v := by
  by_cases ho : t = 1
  · subst t
    refine ⟨hasCollision_at_one hp L (h 7 (by norm_num)) x v, ?_⟩
    have hj := h _ (residue_pos hp).le
    have hq := joint_pair L hp hj hj
    have hd := (along_solves hs le_rfl le_rfl).time hj.toJets hq
    have hu : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
    have he := (hd.interior hu x v).add (hj.toJets.slide hu x v)
    simpa only [Pi.sub_apply, Pi.add_apply, Pi.add_def, sub_add_cancel, add_sub_cancel,
      add_sub_cancel_right, add_sub_cancel_left, pair] using he.hasDerivWithinAt (s := Icc 0 2)
  exact hs.classical t ht ho x v

/-- In particular, every smooth approximation from §6 satisfies the
classical Boltzmann equation on the entire closed slab. -/
theorem classical_slab (hs : Solves γ L.μ g f)
    (hf : ContDiffOn ℝ ∞ (jointGas f) (Icc 0 2 ×ˢ univ))
    (h : Rapid f (fun _ x v => phaseRadius (x,v)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) : ClassicalAt γ L.μ f 2 t x v :=
  classical_of_localRapid hp L hs
    (SchwartzJets.of_rapid (jets_of_smoothOn (by norm_num) hf) h).localRapid ht x v

end Boltzmann.Fast
