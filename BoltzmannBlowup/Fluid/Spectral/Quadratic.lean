module

public import BoltzmannBlowup.Fluid.Spectral.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Continuous functions with constant second differences

For the collision invariants of Remark 4 after `sec:conclude`,
restriction to any coordinate axis gives a continuous function
whose centred second differences are independent of the base
point. Separating its odd and even parts and polarising the even
part gives a linear plus quadratic expression.
The main declaration is `quadratic_line`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

private theorem jensen_linear {g : ℝ → ℝ} (hc : Continuous g) (hz : g 0 = 0)
    (he : ∀ x y, g (x + y) + g (x - y) = 2 * g x) (t : ℝ) :
    g t = t * g 1 := by
  have ha (x y : ℝ) : g (x + y) = g x + g y := by
    have h₁ := he ((x+y)/2) ((x-y)/2)
    have h₂ := he ((x+y)/2) ((x+y)/2)
    rw [show (x+y)/2 + (x-y)/2 = x by ring, show (x+y)/2 - (x-y)/2 = y by ring] at h₁
    rw [show (x+y)/2 + (x+y)/2 = x+y by ring,sub_self,hz] at h₂
    linarith
  let G : ℝ →+ ℝ := ⟨⟨g,hz⟩,ha⟩
  change G t = t * G 1
  simpa only [smul_eq_mul, mul_one] using (map_real_smul G hc t 1)

private theorem parallelogram_quadratic {g : ℝ → ℝ} (hc : Continuous g)
    (hz : g 0 = 0) (hn : ∀ x, g (-x) = g x)
    (he : ∀ x y, g (x + y) + g (x - y) = 2 * g x + 2 * g y) (t : ℝ) :
    g t = t ^ 2 * g 1 := by
  let B (x y : ℝ) := g (x + y) - g (x - y)
  have hl (x y : ℝ) : B x y = x * B 1 y := by
    apply jensen_linear (g := fun z => B z y)
    · unfold B
      fun_prop
    · simp [B,hn]
    · intro u v
      have h₁ := he (u + y) v
      have h₂ := he (u - y) v
      simp only [B]
      rw [show u + v + y = u + y + v by ring,show u + v - y = u - y + v by ring,
        show u - v + y = u + y - v by ring,show u - v - y = u - y - v by ring]
      linarith only [h₁,h₂]
  have hs (x y : ℝ) : B x y = B y x := by
    unfold B
    rw [add_comm x,← hn (x-y),neg_sub]
  have hd (x : ℝ) : B x x = 4 * g x := by
    have h := he x x
    simp only [B, sub_self, hz] at h ⊢
    linarith
  have h : 4 * g t = t * (t * (4 * g 1)) := by
    rw [← hd,hl,hs 1 t,hl t 1,hd]
  linarith only [h]

/-- Constancy of the centred second differences implies a polynomial
of degree at most two, with explicit coefficients. -/
theorem quadratic_line {g : ℝ → ℝ} (hc : Continuous g)
    (he : ∀ x y, g (x + y) + g (x - y) = 2 * g x + g y + g (-y) - 2 * g 0) (t : ℝ) :
    g t = g 0 + t * ((g 1 - g (-1)) / 2) +
      t ^ 2 * ((g 1 + g (-1)) / 2 - g 0) := by
  let a (x : ℝ) := (g x - g (-x)) / 2
  let b (x : ℝ) := (g x + g (-x)) / 2 - g 0
  have hn (x y : ℝ) :
      g (-(x-y)) + g (-(x+y)) = 2 * g (-x) + g y + g (-y) - 2 * g 0 := by
    rw [show -(x-y) = -x + y by ring,show -(x+y) = -x-y by ring]
    exact he _ _
  have ha : a t = t * a 1 := by
    refine jensen_linear (g := a) (by unfold a; fun_prop) (by simp [a]) (fun x y => ?_) t
    unfold a
    linarith only [he x y,hn x y]
  have hb : b t = t ^ 2 * b 1 := by
    refine parallelogram_quadratic (g := b) (by unfold b; fun_prop) ?_ ?_ ?_ t
    · simp only [b, neg_zero]
      ring
    · intro x
      simp only [b, neg_neg]
      ring
    · intro x y
      unfold b
      linarith only [he x y,hn x y]
  unfold a at ha
  unfold b at hb
  linarith only [ha,hb]

end BoltzmannBlowup.Fluid.Spectral
