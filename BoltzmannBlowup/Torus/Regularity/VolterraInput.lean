module

public import BoltzmannBlowup.Torus.Regularity.JetNorm
public import BoltzmannBlowup.Torus.Regularity.OrderZero
public import BoltzmannBlowup.Torus.Regularity.FreeDatum
public import BoltzmannBlowup.Torus.Regularity.BilinearLoss
public import BoltzmannBlowup.Torus.Regularity.BilinearGain
public import BoltzmannBlowup.Torus.Regularity.Collision

/-!
# The analytic estimates of §3.1–§3.2 in the per-order norms

Three slice estimates feed the Volterra inequalities of §3.3:

* `volterra_free_jet`: the datum in the moving frame costs `C d H`;
* `volterra_collision_zero`: at order zero, with the slower input bounded by
  the slab weight `W` and the faster by `N_0`, the collision term costs
  `C_S R N_0` (first paragraph of §3.1);
* `volterra_collision_bilinear`: the bilinear estimate `eq:dergain` (3.2) for the gain and,
  through `eq:density` (3.1), for the loss.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The datum differentiated in the moving frame costs `C d H` (§3.1);
proved in `Torus/Regularity/FreeDatum.lean`.
In the moving frame the free part `signedSlabMap d 0` is the time-independent
function `d B(v) ∑ₖ exp(-A(v)|y-k|²)`, and `W_*` is
`B(v) ∑ₖ exp(-D(v)²|y-k|²/4) + P_*(v)`.
Proof idea: each `y`-derivative costs `A^{1/2} ≲ D` (absorbed by the
rescaling `D⁻¹`) times a polynomial in `A^{1/2}|y-k|`; each `v`-derivative
hits the symbols `B`, `A` (`‖∇ⁿB‖ ≲ B`, `‖∇ⁿA‖ ≲ A`, `Datum.Symbol`)
and costs `A|y-k|²`; the polynomial factors are absorbed by
`exp(-A|y-k|²/2) ≤ exp(-D²|y-k|²/4)`, and the lattice sums of the
derivatives converge locally uniformly. -/
theorem volterra_free_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 ≤ d → ∀ t ∈ Ico (0 : ℝ) 1,
    jetNorm (signedSlabMap d 0) t ≤ ENNReal.ofReal (C * d) :=
  jetEst_free_jet

/-- The collision term at order zero with mixed weights (§3.1, first
paragraph); proved in `Torus/Regularity/OrderZero.lean` from the plane
estimate for `W_*` (`jetEst_plane_star`). If `|f| ≤ R W` then `|Q(f,f)| ≤ C_S R N_0(f) W_*` on `[0,S]`.
Proof idea: in the gain bound the faster input by `N_0(f) W_*` and the slower
by `R W`; the plane estimate for `W_*` (volume fraction `O_S(D_R^{-3})` for
`τ ≥ 1-S`, i.e. (2.4) with `δ = 4/3`, `K = C_S`) and the potential estimate
for `W` give `C_S R N_0(f) P_*`. The loss is `|f(v)| ρ_{|f|} ≤ N_0(f) W_* R ρ_W`,
and `ρ_W ≤ C_S` by the density estimate. -/
theorem volterra_collision_zero : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Gas,
    SBall W R f → ∀ s ∈ Icc 0 S,
      volterraNorm 0 (collisionGas f) s ≤ ENNReal.ofReal (C * R) * volterraNorm 0 f s :=
  jetEst_collision_zero

/-! ### Combinations of regular densities -/

/-- Locally bounded jets before the focus. -/
private def BilinEstLoc (g : Gas) : Prop :=
  ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M

private theorem bilinEst_pr_neg {g : Gas} (hg : PhaseRegular g) : PhaseRegular (-g) :=
  (collReg_family_sub (FamilyRegular.const (N := 8) (f := fun _ : Vel × Vel => (0 : ℝ))
    contDiff_const) hg).congr fun _ _ => funext fun z => by simp

private theorem bilinEst_pr_sub {f g : Gas} (hf : PhaseRegular f) (hg : PhaseRegular g) :
    PhaseRegular (f - g) :=
  (collReg_family_sub hf hg).congr fun _ _ => rfl

private theorem bilinEst_pr_add {f g : Gas} (hf : PhaseRegular f) (hg : PhaseRegular g) :
    PhaseRegular (f + g) :=
  (collReg_family_sub hf (bilinEst_pr_neg hg)).congr fun _ _ => funext fun z => by
    simp [sub_eq_add_neg]

private theorem bilinEst_loc_neg {g : Gas} (hg : BilinEstLoc g) : BilinEstLoc (-g) := fun S hS => by
  obtain ⟨M, hM⟩ := hg S hS
  refine ⟨M, fun t ht => ?_⟩
  rw [← volterra_norm_eight, bilinEst_volterra_norm_neg, volterra_norm_eight]
  exact hM t ht

private theorem bilinEst_loc_add {f g h : Gas} (hf : PhaseRegular f) (hg : PhaseRegular g)
    (hrep : ∀ t x v, h t x v = f t x v + g t x v) (jf : BilinEstLoc f) (jg : BilinEstLoc g) :
    BilinEstLoc h := fun S hS => by
  obtain ⟨Mf, hMf⟩ := jf S hS
  obtain ⟨Mg, hMg⟩ := jg S hS
  refine ⟨max Mf 0 + max Mg 0, fun t ht => ?_⟩
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [← volterra_norm_eight]
  refine (volterra_norm_add_le (h := h) (h₁ := f) (h₂ := g) (fun w => hrep _ _ _)
    (volterra_movingFrame_contDiff hf htI) (volterra_movingFrame_contDiff hg htI)).trans ?_
  rw [volterra_norm_eight, volterra_norm_eight,
    ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  exact add_le_add ((hMf t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    ((hMg t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- The bilinear estimate (3.2) for `Q = Q⁺ - Q⁻` in the per-order norms:
by bilinearity and the symmetry of the constant-kernel gain,
`Q(f,f) - Q(g,g) = Q⁺(f-g, f+g) - (f-g) ρ_f - g ρ_{f-g}` (`bilinEst_gain_sub`),
and `N_k(Q⁺(h,l)), N_k(h ρ_l) ≲_S ∑_{i+j≤k} N_i(h) N_j(l)`.
The gain is `eq:dergain` (`bilinEst_gain_bound`, §3.2: Carleman's representation
and the dyadic plane/potential sums with weight `W_*`); the loss follows from
Leibniz' rule and (3.1), `(-τ)^{|λ|} ∂_x^λ ρ_l = ∫ Z^λ l`, with `τ ≥ 1-S`
and `∫ W_* dv ≤ C_S` (`bilinEst_loss_bound`). -/
theorem volterra_collision_bilinear : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Gas,
    PhaseRegular f → PhaseRegular g →
    (∀ S' < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S', jetNorm f t ≤ ENNReal.ofReal M) →
    (∀ S' < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S', jetNorm g t ≤ ENNReal.ofReal M) →
    ∀ s ∈ Icc 0 S, ∀ k ≤ 8,
      volterraNorm k (collisionGas f - collisionGas g) s ≤ ENNReal.ofReal C *
        volterraBil k (fun i => volterraNorm i (f - g) s)
          (fun j => volterraNorm j f s + volterraNorm j g s) := by
  intro S hS
  obtain ⟨Cg, hCg, hgain⟩ := bilinEst_gain_bound S hS
  obtain ⟨Cl, hCl, hloss⟩ := bilinEst_loss_bound S hS
  refine ⟨Cg + 2 * Cl, by positivity, ?_⟩
  intro f g hf hg hjf hjg s hs k hk
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
  have hs1 : s ≠ 1 := by linarith [hs.2]
  have hfg := bilinEst_pr_sub hf hg
  have hfpg := bilinEst_pr_add hf hg
  have jfg : BilinEstLoc (f - g) := bilinEst_loc_add hf (bilinEst_pr_neg hg)
    (fun t x v => by simp [sub_eq_add_neg]) hjf (bilinEst_loc_neg hjg)
  have jfpg : BilinEstLoc (f + g) := bilinEst_loc_add hf hg (fun _ _ _ => rfl) hjf hjg
  have hfin : ∀ h : Gas, BilinEstLoc h → ∀ i, volterraNorm i h s ≠ ⊤ := by
    intro h hj i
    obtain ⟨M, hM⟩ := hj S hS
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((volterra_norm_le_jetNorm i h s).trans (hM s hs))
  have hcont : ∀ h : Gas, PhaseRegular h → ∀ x, Continuous (h s x) := fun h hh x =>
    (hh.1 s hsI).continuous.comp (continuous_const.prodMk continuous_id)
  have habs : ∀ h : Gas, BilinEstLoc h → ∀ x u,
      |h s x u| ≤ (volterraNorm 0 h s).toReal * W s x u := by
    intro h hj x u
    have h1 := bilinEst_volterra_term_le (j := 0) (k := 0) le_rfl (by norm_num) (hfin h hj 0)
      (x + τ s • u, u)
    rw [jetEst_volterra_term_zero] at h1
    simp only [add_sub_cancel_right] at h1
    rw [div_le_iff₀ (Wstar_pos _ _ _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (collReg_Wstar_le_W _ _ _) ENNReal.toReal_nonneg)
  set M := (volterraNorm 0 f s).toReal + (volterraNorm 0 g s).toReal
  have hM : 0 ≤ M := by positivity
  have hfW : ∀ x u, |f s x u| ≤ M * W s x u := fun x u =>
    (habs f hjf x u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ENNReal.toReal_nonneg) (W_pos _ _ _).le)
  have hgW : ∀ x u, |g s x u| ≤ M * W s x u := fun x u =>
    (habs g hjg x u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left ENNReal.toReal_nonneg) (W_pos _ _ _).le)
  -- the pointwise decomposition at time `s`
  have hgainId : ∀ x v, gain κ f f s x v - gain κ g g s x v = gain κ (f - g) (f + g) s x v :=
    fun x v => bilinEst_gain_sub hM hs2 hs1 (hcont f hf x) (hcont g hg x) (hfW x) (hgW x) v
  have hint : ∀ h : Gas, PhaseRegular h → (∀ x u, |h s x u| ≤ M * W s x u) → ∀ x,
      Integrable (h s x) := fun h hh hW x =>
    Integrable.mono' ((W_slice_integrable hs2 hs1 x).const_mul M)
      (hcont h hh x).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hW x u)
  have hlossId : ∀ x v, loss κ (f - g) s x v = loss κ f s x v - loss κ g s x v := by
    intro x v
    rw [loss_kappa, loss_kappa, loss_kappa]
    exact integral_sub (hint f hf hfW x) (hint g hg hgW x)
  set G1 : Gas := gain κ (f - g) (f + g)
  set L1 : Gas := fun t x v => (f - g) t x v * loss κ f t x v
  set L2 : Gas := fun t x v => g t x v * loss κ (f - g) t x v
  set NL : Gas := fun t x v => -(L1 t x v) + -(L2 t x v)
  have hrep : ∀ w, movingFrame (collisionGas f - collisionGas g) s w =
      movingFrame G1 s w + movingFrame NL s w := by
    intro w
    show collisionRhs κ f s (w.1 - τ s • w.2) w.2 - collisionRhs κ g s (w.1 - τ s • w.2) w.2 =
      G1 s (w.1 - τ s • w.2) w.2 +
        (-((f s (w.1 - τ s • w.2) w.2 - g s (w.1 - τ s • w.2) w.2) *
            loss κ f s (w.1 - τ s • w.2) w.2) +
          -(g s (w.1 - τ s • w.2) w.2 * loss κ (f - g) s (w.1 - τ s • w.2) w.2))
    rw [← hgainId, hlossId]
    unfold collisionRhs
    ring
  have hL1 : PhaseRegular L1 := collReg_family_mul hfg (collReg_loss_regular hf hjf)
  have hL2 : PhaseRegular L2 := collReg_family_mul hg (collReg_loss_regular hfg jfg)
  have hcL1 := volterra_movingFrame_contDiff hL1 hsI
  have hcL2 := volterra_movingFrame_contDiff hL2 hsI
  have hcN1 : ContDiff ℝ 8 (movingFrame (-L1) s) := hcL1.neg
  have hcN2 : ContDiff ℝ 8 (movingFrame (-L2) s) := hcL2.neg
  have hcNL : ContDiff ℝ 8 (movingFrame NL s) := hcL1.neg.add hcL2.neg
  have hcQ := volterra_movingFrame_contDiff
    (bilinEst_pr_sub (collision_regular hf hjf) (collision_regular hg hjg)) hsI
  have hcG1 : ContDiff ℝ 8 (movingFrame G1 s) := by
    have e : movingFrame G1 s =
        fun w => movingFrame (collisionGas f - collisionGas g) s w - movingFrame NL s w :=
      funext fun w => by rw [hrep w]; ring
    rw [e]
    exact hcQ.sub hcNL
  -- the norms
  set X := fun i => volterraNorm i (f - g) s
  set Y := fun j => volterraNorm j f s + volterraNorm j g s
  have hcf := volterra_movingFrame_contDiff hf hsI
  have hcg := volterra_movingFrame_contDiff hg hsI
  have hGb : volterraNorm k G1 s ≤ ENNReal.ofReal Cg * volterraBil k X Y := by
    refine (hgain (f - g) (f + g) hfg hfpg jfg jfpg s hs k hk).trans (mul_le_mul' le_rfl ?_)
    exact bilinEst_bil_mono (fun _ _ => le_rfl) fun j _ =>
      volterra_norm_add_le (h := f + g) (h₁ := f) (h₂ := g) (fun _ => rfl) hcf hcg
  have hNLb : volterraNorm k NL s ≤ ENNReal.ofReal Cl * volterraBil k X Y +
      ENNReal.ofReal Cl * volterraBil k X Y := by
    refine (volterra_norm_add_le (h := NL) (h₁ := -L1) (h₂ := -L2) (fun _ => rfl) hcN1 hcN2).trans ?_
    rw [bilinEst_volterra_norm_neg, bilinEst_volterra_norm_neg]
    refine add_le_add ((hloss (f - g) f hfg hf jfg hjf s hs k hk).trans (mul_le_mul' le_rfl ?_))
      ((hloss g (f - g) hg hfg hjg jfg s hs k hk).trans (mul_le_mul' le_rfl ?_))
    · exact bilinEst_bil_mono (fun _ _ => le_rfl) fun _ _ => le_self_add
    · rw [bilinEst_bil_comm]
      exact bilinEst_bil_mono (fun _ _ => le_rfl) fun _ _ => le_add_self
  calc volterraNorm k (collisionGas f - collisionGas g) s
      ≤ volterraNorm k G1 s + volterraNorm k NL s := volterra_norm_add_le hrep hcG1 hcNL
    _ ≤ ENNReal.ofReal Cg * volterraBil k X Y +
          (ENNReal.ofReal Cl * volterraBil k X Y + ENNReal.ofReal Cl * volterraBil k X Y) :=
        add_le_add hGb hNLb
    _ = ENNReal.ofReal (Cg + 2 * Cl) * volterraBil k X Y := by
        rw [ENNReal.ofReal_add hCg (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ring

end BoltzmannBlowup.Torus
