module

public import BoltzmannBlowup.Fluid.Perturb.Lipschitz

/-!
# The derivative of the remainder has a pure velocity tail

For the increment equation of `eq:remainder` we use the exact
cancellation of the gain cross terms. The loss involving R is
controlled in the same tail as the inhomogeneous terms. No spatial
weight appears on the right.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U t B c δ D C A K a : ℝ} {F G H : Gas} {d : Bool} {x y v : Vel}

private theorem tail_nine (v : Vel) : bracket v ^ (-(9:ℝ)/2) ≤ tail v := by
  rw [tail, neg_div, neg_div]
  exact decay_mono (by norm_num) _

/-- R also has a weaker, spatially uniform bound all the way to the endpoint. -/
theorem remainder_tail (h : Perturbation ε T U B c δ d G H F) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (ht : t ∈ Icc 0 U) (x v : Vel) :
    |remainder ε T G H F t x v| ≤ B * δ * tail v := by
  refine (h.remainder_bound t ht x v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (broad_le transportB_pos.le _ _ _).trans (by rw [← neg_div]; exact tail_nine _)

private theorem loss_product {f g r s m D a C k w : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hg : |g| ≤ D*w) (hf : |f-g| ≤ a*w) (hr : |r| ≤ C*k)
    (hs : |r-s| ≤ C*k*m) (hd : D*m ≤ a) :
    |f*r-g*s| ≤ 2*C*a*k*w := by
  rw [show f*r-g*s = (f-g)*r + g*(r-s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hf hr (abs_nonneg _) (by positivity))
    (mul_le_mul hg hs (abs_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ C*k*w)]

/-- Pointwise data for the shifted remainder equation. -/
structure RemainderData (ε T U D C K : ℝ) (G H F : Gas) : Prop where
  /-- D absorbs the background, the remainder and the displacement. -/
  one : 1 ≤ D
  /-- The collision estimates for F. -/
  solution : Terms T U C F
  /-- The collision estimates for G. -/
  background : Terms T U K G
  /-- Undifferentiated bound for the pure velocity tail. -/
  value : ∀ t ∈ Icc 0 U, ∀ x v, |remainder ε T G H F t x v| ≤ D * tail v
  /-- Both a value and a first difference bound on the regular part. -/
  regular : ∀ t ∈ Icc 0 U, ∀ x y v, |G t x v| ≤ D * tail v ∧
    |G t x v - G t y v| ≤ D * ‖y-x‖ * tail v
  /-- Expansion of the signed source before comparison. -/
  source : ∀ t ∈ regularTimes T U, ∀ x v,
    remainderSource ε T G H F t x v = (ε^2)⁻¹ *
      (Qplus (F t x) (F t x) v - Qplus (G t x) (G t x) v -
       G t x v * rho F t x + G t x v * rho G t x -
       remainder ε T G H F t x v * rho F t x)

/-- Rate for the characteristic estimate in the B′ weight. -/
def remainderRate (ε C K : ℝ) := (ε^2)⁻¹ * (5*C + 3*K)

private theorem abs_five (a b c d e f g h i j : ℝ) :
    |(a-b-c+d-e) - (f-g-h+i-j)| ≤
      |a-f| + |b-g| + |c-h| + |d-i| + |e-j| := by
  rw [show (a-b-c+d-e) - (f-g-h+i-j) =
    (a-f)-(b-g)-(c-h)+(d-i)-(e-j) by ring]
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)

/-- Estimate the difference of the two sources by the maximum allowed increment. -/
theorem RemainderData.difference (h : RemainderData ε T U D C K G H F)
    (ht : t ∈ regularTimes T U) (ha : D * ‖y-x‖ ≤ a)
    (hdiff : |remainder ε T G H F t x v - remainder ε T G H F t y v| ≤ a * tail v) :
    |remainderSource ε T G H F t x v - remainderSource ε T G H F t y v| ≤
      remainderRate ε C K * a * timeWeight T t * tail v := by
  have hD := zero_le_one.trans h.one
  have hw := (tail_pos v).le
  have hk := timeWeight_nonneg T t
  have hc := h.solution.pos.le
  have hg := h.background.pos.le
  have hm := (le_mul_of_one_le_left (norm_nonneg _) h.one).trans ha
  have ha' := (norm_nonneg _).trans hm
  have hf := (h.solution.gain t ht x y v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (mul_nonneg hc hk)) hw)
  have hq := (h.background.gain t ht x y v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (mul_nonneg hg hk)) hw)
  have hx := (h.regular t ht.1 x y v).2.trans (mul_le_mul_of_nonneg_right ha hw)
  have hy := (h.regular t ht.1 y x v).1
  have hs := loss_product hD ha' hc hk hw hy hx
    (h.solution.value t ht x) (h.solution.density t ht x y) ha
  have hb := loss_product hD ha' hg hk hw hy hx
    (h.background.value t ht x) (h.background.density t ht x y) ha
  have hr := loss_product hD ha' hc hk hw (h.value t ht.1 y v)
    hdiff (h.solution.value t ht x) (h.solution.density t ht x y) ha
  rw [h.source t ht, h.source t ht, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (ε^2)⁻¹), remainderRate]
  simp only [mul_assoc (ε^2)⁻¹]
  exact mul_le_mul_of_nonneg_left ((abs_five _ _ _ _ _ _ _ _ _ _).trans
    (by linarith only [hf,hq,hs,hb,hr])) (by positivity)

/-- Combine the regular and singular estimates to obtain all data in the comparison. -/
theorem remainder_data {G : ℝ → Gas} {b : ℝ}
    (hG : Regular.RegularFamily ε U G) (ha : b ∈ Regular.parameters ε)
    (hF : Perturbation ε T U B c δ d (G b) H F)
    (hδ : 0 ≤ δ) (hk : Kernel ε T U C) (hk' : KernelBounds ε T U K)
    (h : SpatialBound ε T U B A F) :
    ∃ M L J, RemainderData ε T U M L J (G b) H F := by
  obtain ⟨E,hE,he,hw,hb⟩ := background_bound hG ha T
  obtain ⟨L,hL⟩ := h.terms hk
  obtain ⟨J,hJ⟩ := he.terms hk
  let M := 1 + E + B*δ
  have hB := h.pos
  have hm : E ≤ M := le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ⟨M,L,J,le_add_of_le_of_nonneg (le_add_of_nonneg_right hE.le) (by positivity),
    hL,hJ, fun t ht x v => ?_, fun t ht x y v => ?_, fun t ht x v => ?_⟩
  · exact (remainder_tail hF hB.le hδ ht x v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (tail_pos _).le)
  · exact ⟨(hb _ ht x y v).1.trans (mul_le_mul_of_nonneg_right hm (tail_pos _).le),
      (hb _ ht x y v).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (tail_pos _).le)⟩
  · rw [remainderSource, ← hk'.plus_sub hB.le hE.le hF.toSolution.weighted hw ht,
      hk'.rho_sub hB.le hE.le hF.toSolution.weighted hw ht]
    ring

private theorem remainder_zero (h : Perturbation ε T U B c δ d G H F) (hU : 0 ≤ U)
    (x v : Vel) : remainder ε T G H F 0 x v = 0 := by
  simpa [freeX] using h.remainder_eq 0 (left_mem_Icc.mpr hU) x v

private theorem remainder_comparison (h : RemainderData ε T U D C K G H F)
    (hF : Perturbation ε T U B c δ d G H F) (hU : 0 ≤ U) (z : Vel) :
    Comparison ε T U (D*‖z‖) (remainderRate ε C K) (fun _ _ => tail)
      (inc z (remainder ε T G H F)) (inc z (remainderSource ε T G H F)) := by
  have he : Evolution ε U (remainder ε T G H F) (remainderSource ε T G H F) :=
    ⟨hF.remainder_integrable, fun t ht y v => by
      rw [remainder_zero hF hU, zero_add]; exact hF.remainder_eq t ht y v⟩
  refine ⟨(he.shift z).integrable, (he.shift z).mild, fun x v => ?_, ?_⟩
  · rw [inc, remainder_zero hF hU, remainder_zero hF hU, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans h.one) (norm_nonneg _)) (tail_pos _).le
  intro t ht x a ha hv v
  exact h.difference ht (by simpa only [add_sub_cancel_left] using ha) (hv v)

/-- The Lipschitz estimate for R is uniform over positions and times. -/
theorem RemainderData.lipschitz (h : RemainderData ε T U D C K G H F)
    (hF : Perturbation ε T U B c δ d G H F) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    ∃ L > (0:ℝ), ∀ t ∈ Icc 0 U, ∀ x y v,
      |remainder ε T G H F t x v - remainder ε T G H F t y v| ≤ L * tail v * ‖y-x‖ := by
  have hD := zero_lt_one.trans_le h.one
  have hC := h.solution.pos
  have hK := h.background.pos
  let k := remainderRate ε C K
  have hk : 0 ≤ k := by unfold k remainderRate; positivity
  have hw : FlightWeight ε U 1 (fun _ _ => tail) :=
    ⟨zero_lt_one, fun _ _ _ v => (tail_pos v).le, fun _ _ _ _ _ v => by simp⟩
  refine ⟨2*D*clock T (2*k) U, mul_pos (by positivity) (clock_pos _ _ _), fun t ht x y v => ?_⟩
  let z := y-x
  have hb : Control U (fun _ _ => tail) (inc z (remainder ε T G H F)) (D+D) := by
    intro r hr w u
    rw [inc, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.value _ hr _ _) (h.value _ hr _ _))
  have H' := (remainder_comparison h hF hU z).bound hT (by positivity) hk hw
    ⟨_,by positivity,hb⟩ t ht x v
  rw [inc, show x + z = y by unfold z; abel] at H'
  exact H'.trans_eq (by unfold z k; ring)

end BoltzmannBlowup.Fluid.Perturb
