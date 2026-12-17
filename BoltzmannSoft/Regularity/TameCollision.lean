module

public import BoltzmannSoft.Regularity.Tame

/-!
# Polynomially weighted collision integrals

In the §2.4 time differentiations after `eq:product` (2.8), displacement
factors add powers of relative velocity. The translated partner Gaussian
absorbs their growth. `Tame.bilinear` proves closure of the growth class
under both collisions, and `Tame.dominated` gives local domination for
differentiating those integrals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannSoft.Regular

variable {T t : ℝ} {F G : Field} {a : CollisionSpace → ℝ}

private theorem weighted_product (S : Split) (hT : T < 1) (ht : t ≤ T)
    (z : Phase) (p : CollisionSpace) (i j m : ℕ) :
    (1 + ‖p.1‖) ^ m *
      (radius (shift t z (S.left p)) ^ i * radius (shift t z (S.right p)) ^ j) ≤
    factor T ^ (m+i+j) * radius z ^ (m+i+j) * (1 + partner t z p) ^ (m+i+j) := by
  have hf := zero_lt_one.trans_le (factor_one hT)
  have hp := partner_nonneg t z p
  have hz := radius_pos z
  have hl := radius_pos (shift t z (S.left p))
  have hr := radius_pos (shift t z (S.right p))
  have h₃ : 1 + ‖p.1‖ ≤ factor T * (1 + partner t z p) * radius z := by
    refine (relative_factor hT ht z p).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (by unfold radius; linarith only [norm_nonneg z.2]) (by positivity)
  obtain ⟨h₁,h₂⟩ := S.radii hT ht z p
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₃ m)
    (mul_le_mul (pow_le_pow_left₀ hl.le h₁ i) (pow_le_pow_left₀ hr.le h₂ j)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  simp only [pow_add,mul_pow]
  ring

private theorem tame_gaussian (S : Split) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    Real.exp (-(‖Y (shift t z (S.left p))‖ ^ 2) / 4) *
      Real.exp (-(‖Y (shift t z (S.right p))‖ ^ 2) / 4) =
    Real.exp (-(‖Y z‖ ^ 2) / 4) * Real.exp (-(partner t z p ^ 2) / 4) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith only [S.focus t z p]

/-- A common pointwise bound in the variables of the differentiated
collision operator, retaining an integrable partner Gaussian. -/
theorem Tame.product (hF : Tame T F) (hG : Tame T G) (hT : T < 1) (S : Split) (ha : Poly a) :
    ∃ k : Kernel, ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : Phase, ∀ p : CollisionSpace,
      |a p * pair S F G t z p| ≤
      C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4) * (multiplier k p * partnerGaussian t z p) := by
  obtain ⟨A,hA,i,ha'⟩ := hF.bound
  obtain ⟨B,hB,j,hb'⟩ := hG.bound
  obtain ⟨k,M,hM,m,hm⟩ := ha.bound
  obtain ⟨L,hL,hℓ⟩ := poly_exp (m+i+j) (by norm_num : (0 : ℝ) < 1/8)
  have hf := zero_lt_one.trans_le (factor_one hT)
  refine ⟨k,M*A*B*factor T ^ (m+i+j)*L,by positivity,m+i+j,fun t ht z p => ?_⟩
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  have hx := radius_pos x
  have hy := radius_pos y
  have hz := radius_pos z
  have hp := partner_nonneg t z p
  have hweight := multiplier_nonneg k p
  have h₁ := mul_le_mul (hm p) (mul_le_mul (ha' t ht x) (hb' t ht y) (abs_nonneg _)
    (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have h₂ := weighted_product S hT ht.2 z p i j m
  have h₃ : (1 + partner t z p) ^ (m+i+j) * Real.exp (-(partner t z p ^ 2) / 4) ≤
      L * partnerGaussian t z p := by
    refine (mul_le_mul_of_nonneg_right (hℓ _ hp) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add,partnerGaussian]
    congr 2
    ring
  rw [pair,abs_mul,abs_mul]
  refine h₁.trans ?_
  calc
    _ = multiplier k p * M*A*B *
      ((1 + ‖p.1‖) ^ m * (radius x ^ i * radius y ^ j)) *
      (Real.exp (-(‖Y x‖ ^ 2) / 4) * Real.exp (-(‖Y y‖ ^ 2) / 4)) := by ring
    _ = multiplier k p * M*A*B *
      ((1 + ‖p.1‖) ^ m * (radius x ^ i * radius y ^ j)) *
      (Real.exp (-(‖Y z‖ ^ 2) / 4) * Real.exp (-(partner t z p ^ 2) / 4)) := by
      rw [tame_gaussian]
    _ ≤ multiplier k p * M*A*B *
      (factor T ^ (m+i+j) * radius z ^ (m+i+j) * (1+partner t z p) ^ (m+i+j)) *
      (Real.exp (-(‖Y z‖ ^ 2) / 4) * Real.exp (-(partner t z p ^ 2) / 4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
    _ = multiplier k p * M*A*B * factor T ^ (m+i+j) * radius z ^ (m+i+j) * Real.exp (-(‖Y z‖ ^ 2) / 4) *
      ((1+partner t z p) ^ (m+i+j) * Real.exp (-(partner t z p ^ 2) / 4)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₃ (by positivity :
      0 ≤ multiplier k p * M*A*B * factor T ^ (m+i+j) * radius z ^ (m+i+j) * Real.exp (-(‖Y z‖ ^ 2) / 4)
      )).trans_eq (by ring)

/-- At a fixed output point and slab time the integrand is measurable. -/
theorem Tame.measurable_pair (hF : Tame T F) (hG : Tame T G) (S : Split) (ha : Poly a)
    (ht : t ∈ Icc 0 T) (z : Phase) :
    Measurable (fun p => a p * pair S F G t z p) := by
  have hc (b : CollisionSpace → Vel) (hb : Continuous b) :
      Continuous (fun p => (t, shift t z (b p))) := by unfold shift; fun_prop
  exact ha.meas.mul ((hF.cont.comp_continuous (hc _ S.left_cont) (fun _ => ⟨ht,mem_univ _⟩)).mul
    (hG.cont.comp_continuous (hc _ S.right_cont) (fun _ => ⟨ht,mem_univ _⟩))).measurable

/-- Absolute convergence of the weighted collision integral. -/
theorem Tame.integrable (hF : Tame T F) (hG : Tame T G) (hT : T < 1) (S : Split) (ha : Poly a)
    (ht : t ∈ Icc 0 T) (z : Phase) :
    Integrable (fun p => a p * pair S F G t z p) collisionMeasure := by
  obtain ⟨k,C,_,n,h⟩ := hF.product hG hT S ha
  obtain ⟨_,_,hd⟩ := partner_integral k hT
  refine ((hd t ht.2 z).1.const_mul
    (C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4))).mono'
    (hF.measurable_pair hG S ha ht z).aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact h t ht z p

private theorem gaussian_partner (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    Real.exp (-(‖Y z‖ ^ 2) / 4) * partnerGaussian t z p ≤
    Real.exp (-((1-T) ^ 2 / 16) * ‖p.1‖ ^ 2) := by
  have hk := sub_pos.mpr hT
  have h := (le_inv_mul_iff₀ hk).mp (relative_bound hT ht z p)
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [partnerGaussian, ← Real.exp_add,Real.exp_le_exp]
  linarith only [h',sq_nonneg (‖Y z‖ - partner t z p),sq_nonneg ‖Y z‖]

/-- Uniform local domination, including any polynomially growing multiplier. -/
theorem Tame.dominated (hF : Tame T F) (hG : Tame T G) (hT : T < 1) (S : Split) (ha : Poly a)
    (R : ℝ) : ∃ W : CollisionSpace → ℝ, Integrable W collisionMeasure ∧
      ∀ t ∈ Icc 0 T, ∀ z, radius z ≤ R → ∀ p, |a p * pair S F G t z p| ≤ W p := by
  obtain ⟨k,C,hC,n,h⟩ := hF.product hG hT S ha
  let g := fun w : Vel => Real.exp (-((1-T) ^ 2 / 16) * ‖w‖ ^ 2)
  have hg : Integrable g := by
    have hk := sub_pos.mpr hT
    have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := (((1-T)^2 / 16 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 (0 : Vel)
    refine hi.norm.congr (Eventually.of_forall fun w => ?_)
    simp only [g, Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hm : Measurable g := by unfold g; fun_prop
  have hb (b : Vel) : 0 ≤ g b ∧ g b ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))⟩
  have hi := (multiplier_bound k hm hg hb).1
  refine ⟨_,hi.const_mul (C * R ^ n),fun t ht z hz p => (h t ht z p).trans ?_⟩
  have hp := radius_pos z
  have hw := multiplier_nonneg k p
  rw [mul_assoc, mul_left_comm (Real.exp _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hz n) hC)
    (mul_le_mul_of_nonneg_left (gaussian_partner hT ht.2 z p) hw)
    (mul_nonneg hw (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    (mul_nonneg hC (pow_nonneg (hp.le.trans hz) n))

/-- Continuity of the phase radius. -/
theorem continuous_radius : Continuous radius := by
  unfold radius Y
  fun_prop

/-- The polynomial Gaussian class is closed under collision integrals
with polynomially growing multipliers. -/
theorem Tame.bilinear (hF : Tame T F) (hG : Tame T G) (hT : T < 1) (S : Split) (ha : Poly a) :
    Tame T (bilinear S a F G) := by
  constructor
  · intro q hq
    let D := Icc (0 : ℝ) T ×ˢ (univ : Set Phase)
    obtain ⟨W,hW,hw⟩ := hF.dominated hG hT S ha (radius q.2 + 1)
    have hr : ∀ᶠ r in 𝓝[D] q, radius r.2 < radius q.2 + 1 :=
      (continuous_radius.comp continuous_snd).continuousWithinAt.tendsto.eventually
        (gt_mem_nhds (lt_add_one _))
    refine tendsto_integral_filter_of_dominated_convergence (μ := collisionMeasure)
      (F := fun (r : ℝ × Phase) p => a p * pair S F G r.1 r.2 p)
      (f := fun p => a p * pair S F G q.1 q.2 p) W ?_ ?_ hW ?_
    · filter_upwards [eventually_mem_nhdsWithin] with r hr'
      exact (hF.integrable hG hT S ha hr'.1 r.2).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin,hr] with r hr' hR
      exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw _ hr'.1 _ hR.le p
    · refine Eventually.of_forall fun p => ?_
      have hc (b : Vel) : ContinuousOn (fun r : ℝ × Phase => (r.1, shift r.1 r.2 b)) D := by
        unfold shift
        fun_prop
      exact (continuousOn_const (c := a p) |>.mul
        ((hF.cont.comp (hc (S.left p)) (fun _ h => ⟨h.1,mem_univ _⟩)).mul
          (hG.cont.comp (hc (S.right p)) (fun _ h => ⟨h.1,mem_univ _⟩))) q hq)
  · obtain ⟨k,C,hC,n,h⟩ := hF.product hG hT S ha
    obtain ⟨A,hA,hb⟩ := partner_integral k hT
    refine ⟨C*A,by positivity,n,fun t ht z => ?_⟩
    obtain ⟨hi,h'⟩ := hb t ht.2 z
    have hz := radius_pos z
    unfold Regular.bilinear
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (hi.const_mul (C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4)))
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact h t ht z p)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h' (by positivity :
      0 ≤ C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4))).trans_eq (by ring)

end BoltzmannSoft.Regular
