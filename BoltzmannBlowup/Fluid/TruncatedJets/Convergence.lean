module

public import BoltzmannBlowup.Fluid.TruncatedJets.ShortStep

/-!
# Weighted convergence of every derivative of the true solutions

§5.2, `eq:control`. Taylor interpolation gives convergence in the global norm
with weight Xᵐ W∗ on every shorter interval. This implies locally
uniform convergence of the phase derivatives of every order and
local weighted convergence with two integrable velocity moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one bracket_le_norm)
open BoltzmannBlowup.Fluid.Classical (jet Ordinary)
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- Convergence at every order in the stronger short-time envelope. -/
def JetLimit (ε T S : ℝ) (P : ℕ → Gas) (F : Gas) : Prop :=
  ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 S, ∀ x v,
    ‖jet m (P j) t (x,v) - jet m F t (x,v)‖ ≤ η * bracket x ^ m * Classical.weight ε T t x v

variable {ε T S B t : ℝ} {F G : Gas} {P : ℕ → Gas}

/-- Phase derivatives commute with subtraction on a smooth slice. -/
theorem jet_sub (hf : ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hg : ContDiff ℝ ∞ (Function.uncurry (G t))) (m : ℕ) (z : Phase) :
    jet m (F-G) t z = jet m F t z - jet m G t z := by
  change iteratedFDeriv ℝ m (Function.uncurry (F t) - Function.uncurry (G t)) z = _
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt]
  rfl

private theorem diff_bound (h : Uniform ε T S P) (hS : S ∈ Ico 0 T)
    (hr : Classical.Regularity ε T F)
    (hp : ∀ j t, t ∈ Icc 0 S → ContDiff ℝ ∞ (Function.uncurry (P j t))) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ t ∈ Icc 0 S, Ordinary ε T t (P j-F) m B := by
  obtain ⟨A,hA,ha⟩ := h.ordinary m
  obtain ⟨C,hC,hc⟩ := hr.bound m S hS
  refine ⟨A+C,by positivity,fun j t ht x v => ?_⟩
  rw [jet_sub (hp j t ht) (hr.phase t ⟨ht.1,ht.2.trans_lt hS.2⟩)]
  exact (norm_sub_le _ _).trans ((add_le_add (ha j t ht x v) (hc t ht x v)).trans_eq
    (by ring))

private theorem ordinary_converges (h : Uniform ε T S P) (hε : 0 < ε) (hS : S ∈ Ico 0 T)
    (hr : Classical.Regularity ε T F)
    (hp : ∀ j t, t ∈ Icc 0 S → ContDiff ℝ ∞ (Function.uncurry (P j t)))
    (hv : Mild.Converges atTop S (Classical.weight ε T) P F) (m : ℕ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 S, Ordinary ε T t (P j-F) m η := by
  induction m with
  | zero =>
    intro η hη
    filter_upwards [hv η hη] with j hj
    intro t ht x v
    rw [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
    exact hj t ht x v
  | succ m ih =>
    obtain ⟨C,hC,hc⟩ := short_compare hε hS.1 hS.2
    obtain ⟨D,hD,hd⟩ := diff_bound h hS hr hp (m+2)
    let K : ℝ := 2*2^m*C + D*2^(m+2)*C
    have hK : 0 < K := by unfold K; positivity
    intro η hη
    let δ := min 1 (η/K)
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hK)
    have he : K*δ ≤ η := by rw [mul_comm, ← le_div_iff₀ hK]; exact min_le_right _ _
    filter_upwards [ih _ (pow_pos hδ 2)] with j hj
    intro t ht
    have hs := (hp j t ht).sub (hr.phase t ⟨ht.1,ht.2.trans_lt hS.2⟩)
    exact (short_step (F := P j-F) hs hC (hc t ht) hδ (min_le_left _ _)
      hD (hj t ht) (hd j t ht)).enlarge he

/-- Weighted convergence of the exact jets from strong zeroth-order convergence. -/
theorem Uniform.jet_limit (h : Uniform ε T S P) (hε : 0 < ε) (hS : S ∈ Ico 0 T)
    (hr : Classical.Regularity ε T F)
    (hp : ∀ j t, t ∈ Icc 0 S → ContDiff ℝ ∞ (Function.uncurry (P j t)))
    (hv : Mild.Converges atTop S (Classical.weight ε T) P F) : JetLimit ε T S P F := by
  intro m η hη
  filter_upwards [ordinary_converges h hε hS hr hp hv m η hη] with j hj
  intro t ht x v
  rw [← jet_sub (hp j t ht) (hr.phase t ⟨ht.1,ht.2.trans_lt hS.2⟩)]
  exact hj t ht x v

/-- Uniform convergence of phase derivatives up to both time endpoints on spatial balls.
There is no restriction on velocity. -/
theorem JetLimit.local_uniform (h : JetLimit ε T S P F) (m : ℕ) (R : ℝ) (η : ℝ)
    (hη : 0 < η) : ∀ᶠ j in atTop, ∀ t ∈ Icc 0 S, ∀ x v : Vel, ‖x‖ ≤ R →
      ‖jet m (P j) t (x,v) - jet m F t (x,v)‖ ≤ η := by
  let K : ℝ := (1+|R|)^m * 2
  have hK : 0 < K := by unfold K; positivity
  have hd := div_pos hη hK
  filter_upwards [h m _ hd] with j hj
  intro t ht x v hx
  have hx' := (bracket_le_norm x).trans (add_le_add le_rfl (hx.trans (le_abs_self _)))
  have hw := (Classical.weight_le ε T t x v).trans (Gain.envelope_le_two ..)
  refine (hj t ht x v).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (bracket_pos _).le hx' m) hw (Classical.weight_pos ..).le
    (by positivity)) hd.le).trans_eq (div_mul_cancel₀ η hK.ne')

/-- Uniform convergence with a common, integrable velocity majorant after multiplication
by two velocity powers. -/
theorem JetLimit.moments (h : JetLimit ε T S P F) (hε : 0 < ε) (hST : S < T)
    (m : ℕ) (R : ℝ) :
    ∃ b : Vel → ℝ, Integrable b ∧ ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 S,
      ∀ x v : Vel, ‖x‖ ≤ R →
        bracket v ^ 2 * ‖jet m (P j) t (x,v) - jet m F t (x,v)‖ ≤ η * b v := by
  obtain ⟨C,hC,hc⟩ := Classical.local_weight hε hST R
  refine ⟨_,(Gain.integrable_bracket (by norm_num : 3 < (7:ℝ)/2)).const_mul
    ((1+|R|)^m * C),fun η hη => ?_⟩
  filter_upwards [h m η hη] with j hj
  intro t ht x v hx
  have hb := (bracket_le_norm x).trans (add_le_add (le_refl (1 : ℝ)) (hx.trans (le_abs_self _)))
  have hb' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos x).le hb m) hη.le
  have he := (hj t ht x v).trans (mul_le_mul hb' (hc t ht x v hx)
    (Classical.weight_pos ..).le (by positivity))
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  have hw : bracket v ^ 2 * bracket v ^ (-(11:ℝ)/2) = bracket v ^ (-((7:ℝ)/2)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add (bracket_pos v)]
    norm_num
  rw [← hw]
  ring

end BoltzmannBlowup.Fluid.TruncatedJets
