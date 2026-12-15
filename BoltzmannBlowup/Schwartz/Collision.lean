module

public import BoltzmannBlowup.Schwartz.Jets
public import BoltzmannBlowup.Characteristics.InstantGain

/-!
# Collision integrals of rapidly decreasing fields

For Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`), rapid decay in
phase supplies an integrable partner majorant at all times including
the focus. This permits differentiation even with arbitrary polynomial
multipliers in relative velocity. The results `Rapid.product`,
`Rapid.dominated` and `Rapid.bilinear` replace the pre-focus product
estimates of §2.5.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Schwartz

open Regular

variable {T t : ℝ} {F G : Field} {a : CollisionSpace → ℝ}

/-- The zero field decreases rapidly. -/
theorem rapid_zero (T : ℝ) : Rapid T (fun _ _ => 0) :=
  ⟨continuousOn_const,fun _ => ⟨0,le_rfl,fun _ _ _ => by simp⟩⟩

/-- Rapid decay is preserved by addition. -/
theorem Rapid.add (hF : Rapid T F) (hG : Rapid T G) : Rapid T (fun t z => F t z + G t z) := by
  refine ⟨hF.cont.add hG.cont,fun m => ?_⟩
  obtain ⟨A,hA,ha⟩ := hF.bound m
  obtain ⟨B,hB,hb⟩ := hG.bound m
  refine ⟨A+B,by positivity,fun t ht z => ?_⟩
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg (radius_pos _).le m)).trans ?_
  rw [add_mul]
  exact add_le_add (ha t ht z) (hb t ht z)

/-- Rapid decay is preserved by multiplication by a scalar. -/
theorem Rapid.scale (hF : Rapid T F) (b : ℝ) : Rapid T (fun t z => b * F t z) := by
  refine ⟨continuousOn_const.mul hF.cont,fun m => ?_⟩
  obtain ⟨A,hA,ha⟩ := hF.bound m
  refine ⟨|b| * A,by positivity,fun t ht z => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha t ht z) (abs_nonneg _)

private theorem phase_product (S : Split) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    radius z ≤ 4 * radius (shift t z (S.left p)) * radius (shift t z (S.right p)) ∧
    1 + ‖p.1‖ ≤ 4 * radius (shift t z (S.left p)) * radius (shift t z (S.right p)) := by
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  have hx := radius_one x
  have hy := radius_one y
  have hxy : radius x + radius y ≤ 2 * radius x * radius y := by
    linarith only [le_mul_of_one_le_right (radius_pos x).le hy,
      le_mul_of_one_le_left (radius_pos y).le hx]
  have hv := S.energy z.2 1 p
  simp only [one_smul] at hv
  change ‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 = _ at hv
  have hw : ‖z.2+p.1‖ ≤ ‖x.2‖ + ‖y.2‖ := by
    nlinarith only [hv,sq_nonneg ‖z.2‖,norm_nonneg x.2,norm_nonneg y.2,
      mul_nonneg (norm_nonneg x.2) (norm_nonneg y.2)]
  have hv' : ‖z.2‖ ≤ ‖x.2‖ + ‖y.2‖ := by
    nlinarith only [hv,sq_nonneg ‖z.2+p.1‖,norm_nonneg x.2,norm_nonneg y.2,
      mul_nonneg (norm_nonneg x.2) (norm_nonneg y.2)]
  have hp := norm_sub_le (z.2 + p.1) z.2
  rw [add_sub_cancel_left] at hp
  have hsum : radius z ≤ radius x + radius y := S.radius_sum t z p
  have hp' : 1 + ‖p.1‖ ≤ 2 * (radius x + radius y) := by
    unfold radius
    linarith only [hp,hw,hv',norm_nonneg (Y x),norm_nonneg (Y y)]
  change radius z ≤ 4 * radius x * radius y ∧ 1 + ‖p.1‖ ≤ 4 * radius x * radius y
  constructor <;> linarith only [hxy,hsum,hp',hx,hy]

/-- Polynomial factors from differentiation are absorbed by the two
rapidly decreasing inputs. Four powers are reserved for integration
in the relative velocity. -/
theorem Rapid.product (hF : Rapid T F) (hG : Rapid T G) (S : Split) (ha : Poly a) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase, ∀ p : CollisionSpace,
      |a p * pair S F G t z p| * radius z ^ j ≤ C * (1 / bracket p.1 ^ 4) := by
  obtain ⟨M,hM,m,hm⟩ := ha.bound
  obtain ⟨A,hA,hu⟩ := hF.bound (m+j+4)
  obtain ⟨B,hB,hv⟩ := hG.bound (m+j+4)
  refine ⟨M * (A*B) * 4^(m+j+4),by positivity,fun t ht z p => ?_⟩
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  let R := 4 * radius x * radius y
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (radius_pos _).le) (radius_pos _).le
  obtain ⟨hr,hp⟩ := phase_product S t z p
  have h₁ : |a p| ≤ M * R^m :=
    (hm p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp m) hM)
  have h₂ : radius z^j ≤ R^j := pow_le_pow_left₀ (radius_pos z).le hr j
  have h₃ : bracket p.1^4 ≤ R^4 :=
    pow_le_pow_left₀ (bracket_pos p.1).le ((bracket_le_norm p.1).trans hp) _
  have h₄ := mul_le_mul (hu t ht x) (hv t ht y)
    (mul_nonneg (abs_nonneg _) (pow_nonneg (radius_pos _).le _)) hA
  have h₅ := bracket_pos p.1
  have hz := radius_pos z
  change |a p * (F t x * G t y)| * radius z^j ≤ _ * (1 / bracket p.1 ^ 4)
  rw [mul_one_div, le_div_iff₀ (by positivity), abs_mul,abs_mul]
  calc
    _ ≤ M * R^m * (|F t x| * |G t y|) * R^j * R^4 := by gcongr
    _ = M * (|F t x| * radius x ^ (m+j+4) * (|G t y| * radius y ^ (m+j+4))) * 4^(m+j+4) := by
      unfold R
      simp only [pow_add,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hM) (by positivity)

/-- The integrable majorant is uniform in the entire phase space. -/
theorem Rapid.dominated (hF : Rapid T F) (hG : Rapid T G) (S : Split) (ha : Poly a) :
    ∃ W : CollisionSpace → ℝ, Integrable W collisionMeasure ∧
      ∀ t ∈ Icc 0 T, ∀ z p, |a p * pair S F G t z p| ≤ W p := by
  obtain ⟨C,_,h⟩ := hF.product hG S ha 0
  refine ⟨_,(fourth_tail_integrable.comp_fst scattering).const_mul C,fun t ht z p => ?_⟩
  simpa only [pow_zero,mul_one] using h t ht z p

/-- The integrands are absolutely integrable on every slice. -/
theorem Rapid.integrable (hF : Rapid T F) (hG : Rapid T G) (S : Split) (ha : Poly a)
    (ht : t ∈ Icc 0 T) (z : Phase) :
    Integrable (fun p => a p * pair S F G t z p) collisionMeasure := by
  obtain ⟨W,hW,hw⟩ := hF.dominated hG S ha
  have hc (b : CollisionSpace → Vel) (hb : Continuous b) :
      Continuous (fun p => (t, shift t z (b p))) := by unfold shift; fun_prop
  have hm : Continuous (fun p => a p * pair S F G t z p) :=
    ha.cont.mul ((hF.cont.comp_continuous (hc _ S.left_cont) (fun _ => ⟨ht,mem_univ _⟩)).mul
      (hG.cont.comp_continuous (hc _ S.right_cont) (fun _ => ⟨ht,mem_univ _⟩)))
  exact hW.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw t ht z p)

/-- Closure of the rapid decay class under collisions with polynomial
multipliers, with continuity up to both endpoints. -/
theorem Rapid.bilinear (hF : Rapid T F) (hG : Rapid T G) (S : Split) (ha : Poly a) :
    Rapid T (bilinear S a F G) := by
  constructor
  · intro q hq
    let D := Icc (0 : ℝ) T ×ˢ (univ : Set Phase)
    obtain ⟨W,hW,hw⟩ := hF.dominated hG S ha
    refine tendsto_integral_filter_of_dominated_convergence (μ := collisionMeasure)
      (F := fun (r : ℝ × Phase) p => a p * pair S F G r.1 r.2 p)
      (f := fun p => a p * pair S F G q.1 q.2 p) W ?_ ?_ hW ?_
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact (hF.integrable hG S ha hr.1 r.2).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw _ hr.1 _ p
    · refine Eventually.of_forall fun p => ?_
      have hc (b : Vel) : ContinuousOn (fun r : ℝ × Phase => (r.1, shift r.1 r.2 b)) D := by
        unfold shift
        fun_prop
      exact (continuousOn_const (c := a p) |>.mul
        ((hF.cont.comp (hc (S.left p)) (fun _ h => ⟨h.1,mem_univ _⟩)).mul
          (hG.cont.comp (hc (S.right p)) (fun _ h => ⟨h.1,mem_univ _⟩))) q hq)
  · intro j
    obtain ⟨C,hC,h⟩ := hF.product hG S ha j
    let W := fun p : CollisionSpace => C * (1 / bracket p.1 ^ 4)
    have hi : Integrable W collisionMeasure :=
      (fourth_tail_integrable.comp_fst scattering).const_mul C
    have hn : 0 ≤ ∫ p, W p ∂collisionMeasure :=
      integral_nonneg (fun p => mul_nonneg hC (div_nonneg zero_le_one (by positivity)))
    refine ⟨_,hn,fun t ht z => ?_⟩
    unfold Regular.bilinear
    rw [← abs_of_nonneg (pow_nonneg (radius_pos z).le j), ← abs_mul,
      ← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (radius_pos z).le _)]
    exact h t ht z p

end BoltzmannBlowup.Schwartz
