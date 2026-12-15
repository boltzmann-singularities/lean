module

public import BoltzmannBlowup.Fluid.ExactData.Transform
public import BoltzmannBlowup.Fluid.ExactData.Derivative

/-!
# A single Schwartz function for the Maxwellian increments

For §2 (`sec:regular`, `eq:approx`) one joint Schwartz extension
controls the family of initial fluctuations, including derivatives
in the expansion parameter. Its restriction to the physical data
is exact over a fixed interval of that parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open scoped SchwartzMap

/-- Coordinates in the enlarged Schwartz space. -/
def point (s a : ℝ) (x v : Vel) : Domain := ((s,a,x),v)

/-- A joint Schwartz representation on the relevant parameter range. -/
structure Extension (u : Vel → Vel) (ψ : Vel → ℝ) (r : ℝ) (F : 𝓢(Domain,ℝ)) : Prop where
  /-- Size of the expansion interval. -/
  pos : 0 < r
  /-- Agreement with the exact density increment. -/
  eq : ∀ s a, |s| ≤ r → |a| ≤ 1 → ∀ x v, F (point s a x v) = variation u ψ s a x v

variable {r ε s a : ℝ} {u : Vel → Vel} {ψ : Vel → ℝ}
  {χ : Base → ℝ} {F : 𝓢(Domain,ℝ)}

/-- The cutoff is one where the fluctuation may be nonzero. Consequently
it can be removed after subtracting the equilibrium. -/
theorem Window.extension (h : Window u ψ r χ) (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ ψ) :
    ∃ F, Extension u ψ r F := by
  obtain ⟨A,hA⟩ := (h.frame hu hp).gaussian h.smooth h.compact
  obtain ⟨B,hB⟩ := product h.smooth h.compact
  refine ⟨A-B,h.pos,fun s a hs ha x v => ?_⟩
  obtain ⟨hq,hw⟩ := h.exact hs ha x
  change A ((s,a,x),v) - B ((s,a,x),v) = _
  rw [hA,hB,hq,hw,variation,initial]
  rcases h.covers s a hs ha x with hc | ⟨h₁,h₂⟩
  · rw [hc,one_mul,one_mul,sub_div,← sqrtM_sq v,sq (sqrtM v),
      mul_div_cancel_right₀ _ (sqrtM_pos v).ne']
  simp only [h₁,h₂,mul_zero,sub_zero,add_zero,smul_zero,equilibrium,sub_self,zero_div]
  rw [← sqrtM_sq v,sq (sqrtM v),mul_div_cancel_right₀ _ (sqrtM_pos v).ne',sub_self]

/-- The linear inclusion of the two phase variables in the enlarged domain. -/
def inclusion : Phase →L[ℝ] Domain where
  toFun z := point 0 0 z.1 z.2
  map_add' x y := by simp [point,Prod.mk_add_mk]
  map_smul' c x := by simp [point,Prod.smul_mk]
  cont := by unfold point; fun_prop

/-- Restriction to the phase variables is affine. -/
theorem point_eq (s a : ℝ) (z : Phase) :
    point s a z.1 z.2 = point s a 0 0 + inclusion z := by
  change _ = point s a 0 0 + point 0 0 z.1 z.2
  simp [point,Prod.mk_add_mk]

/-- The phase norm is bounded by the joint norm, with no parameter dependence. -/
theorem phase_le (s a : ℝ) (z : Phase) : ‖z‖ ≤ ‖point s a z.1 z.2‖ := by
  rw [point,Prod.norm_def,Prod.norm_def]
  refine max_le ((le_trans ?_ (le_max_left _ _))) (le_max_right _ _)
  simp only [Prod.norm_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- All phase derivatives retain rapid decrease uniformly after the two
parameters are fixed arbitrarily. -/
theorem uniform_decay (F : 𝓢(Domain,ℝ)) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s a (z : Phase), (1+‖z‖)^k *
      ‖iteratedFDeriv ℝ n (fun y : Phase => F (point s a y.1 y.2)) z‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := Lift.rapid F k n
  refine ⟨C * ‖inclusion‖^n,by positivity,fun s a z => ?_⟩
  have hf : (fun y : Phase => F (point s a y.1 y.2)) =
      (fun y => F (point s a 0 0 + inclusion y)) :=
    funext fun y => congrArg F (point_eq s a y)
  have hd := Lift.norm_affine F inclusion (point s a 0 0) z n
  rw [← hf,← point_eq] at hd
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖)
    (add_le_add_right (phase_le s a z) 1) k
  refine (mul_le_mul hl hd (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc _) (by positivity)

/-- Agreement with the datum after rescaling the joint extension. -/
theorem Extension.datum_eq (h : Extension u ψ r F) (hε : |ε| ≤ r) (ha : |a| ≤ 1) :
    Function.uncurry (datum ε u ψ a) =
      fun z : Phase => (ε⁻¹ • F : 𝓢(Domain,ℝ)) (point ε a z.1 z.2) := by
  funext z
  change datum ε u ψ a z.1 z.2 = ε⁻¹ * F (point ε a z.1 z.2)
  rw [h.eq _ _ hε ha,ExactData.datum_eq]


end BoltzmannBlowup.Fluid.Thermal.ExactData
