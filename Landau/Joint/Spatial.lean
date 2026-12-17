module

public import Landau.Joint.Integral
public import Landau.Bernstein.Leibniz
public import Landau.Diffusion.Smooth

/-!
# Finite joint differentiability at every spatial order

The induction for §3 (`sec:construction`) keeps every unscaled spatial
word and increases the joint order by one at a time. In particular the
two additional spatial derivatives in (2.1) (`eq:g`) create no loss of
joint order. The bilinear estimates include the reaction term and the
Hessian contracted against the uncut diffusion matrix.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Joint

open Bernstein

/-- Spatial smoothness together with joint regularity through order m
for every word of fixed spatial directions. -/
structure Spatial (m : ℕ) (w : Phase → ℝ) (h : ℝ → Phase → ℝ) : Prop where
  /-- Each time slice is smooth. -/
  smooth : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (h t)
  /-- Regularity and estimates for every spatial derivative. -/
  word : ∀ {n : ℕ} (I : Word n), Regular m w (fun z => mixed I 1 (h z.1) z.2)

namespace Spatial

variable {m : ℕ} {w : Phase → ℝ} {g h : ℝ → Phase → ℝ}

/-- The empty word recovers the function. -/
theorem regular (hg : Spatial m w g) : Regular m w (fun z => g z.1 z.2) :=
  hg.word ![]

/-- Agreement on time slices suffices. -/
theorem congr (hg : Spatial m w g) (he : ∀ t ∈ Ico (0 : ℝ) 1, h t = g t) :
    Spatial m w h := by
  refine ⟨fun t ht => by rw [he t ht]; exact hg.smooth t ht, fun I => ?_⟩
  exact (hg.word I).congr fun z hz => by rw [he _ hz.1]

/-- Sum of two fields. -/
theorem add (hg : Spatial m w g) (hh : Spatial m w h) :
    Spatial m w (fun t q => g t q + h t q) :=
  ⟨fun t ht => (hg.smooth t ht).add (hh.smooth t ht), fun I =>
    ((hg.word I).add (hh.word I)).congr fun z hz =>
      mixed_add I 1 (hg.smooth _ hz.1) (hh.smooth _ hz.1) z.2⟩

/-- Multiplication by a scalar depending only on time. -/
theorem scale {θ : ℝ → ℝ} (hg : Spatial m w g) (hc : Regular m 1 (fun z => θ z.1)) :
    Spatial m w (fun t q => θ t * g t q) :=
  ⟨fun t ht => contDiff_const.mul (hg.smooth t ht), fun I =>
    (hc.mul (hg.word I)).congr fun z hz => mixed_const_mul I 1 _ (hg.smooth _ hz.1) z.2⟩

/-- Multiplication by a constant. -/
theorem const_mul (hg : Spatial m w g) (c : ℝ) :
    Spatial m w (fun t q => c * g t q) :=
  hg.scale (θ := fun _ => c) (.const c)

/-- Finite sums over the matrix entries. -/
theorem sum {ι : Type} {f : ι → ℝ → Phase → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, Spatial m w (f i)) : Spatial m w (fun t q => ∑ i ∈ s, f i t q) :=
  ⟨fun t ht => ContDiff.sum fun i hi => (hf i hi).smooth t ht, fun I =>
    (Regular.sum s fun i hi => (hf i hi).word I).congr fun z hz =>
      mixed_sum I 1 s (fun i => f i z.1) (fun i hi => (hf i hi).smooth _ hz.1) z.2⟩

/-- Multiplication by a polynomially bounded coefficient. -/
theorem mul (hg : Spatial m 1 g) (hh : Spatial m w h) :
    Spatial m w (fun t q => g t q * h t q) := by
  refine ⟨fun t ht => (hg.smooth t ht).mul (hh.smooth t ht), fun I => ?_⟩
  let e := expansion I
  have hs := Regular.sum Finset.univ fun i _ =>
    (hg.word (e.part i).left).mul (hh.word (e.part i).right)
  exact ((hg.regular.mul (hh.word I)).add hs).congr fun z hz =>
    e.mul 1 (hg.smooth _ hz.1) (hh.smooth _ hz.1) z.2

/-- The profile never exceeds one, so the square retains its weight. -/
theorem square (hg : Spatial m initial g) :
    Spatial m initial (fun t q => g t q ^ 2) := by
  have h₁ : Spatial m 1 g :=
    ⟨hg.smooth, fun I => (hg.word I).mono fun q =>
      (P_le_B q.1 q.2).trans (B_le_one (one_le_bracket _))⟩
  simp_rw [sq]
  exact h₁.mul hg

/-- A further ordinary directional derivative. -/
theorem direction (hg : Spatial m w g) (d : Direction) :
    Spatial m w (fun t => directional (dir 1 d) (g t)) := by
  refine ⟨fun t ht => directional_smooth _ (hg.smooth t ht), fun I => ?_⟩
  exact (hg.word (prepend d I)).congr fun z hz => by
    rw [mixed_directional I 1 _ (hg.smooth _ hz.1), mixed_cons d I 1 (hg.smooth _ hz.1)]

/-- The velocity derivative at fixed physical position. -/
theorem velocity (hg : Spatial m w g) (i : Fin 3) :
    Spatial m w (fun t => directional (yDir (1 - t) i) (g t)) := by
  have hy (s : ℝ) : yDir s i = dir 1 (false, i) + s • dir 1 (true, i) := by
    ext <;> simp [yDir, dir]
  refine ((hg.direction (false, i)).add
    ((hg.direction (true, i)).scale (θ := fun t => 1 - t) .remaining)).congr ?_
  intro t _
  funext q
  simp only [directional, hy, map_add, map_smul, smul_eq_mul]

/-- The two velocity derivatives in the nondivergence operator. -/
theorem hessian (hg : Spatial m w g) (i j : Fin 3) :
    Spatial m w (fun t q => fderiv ℝ (fderiv ℝ (g t)) q (yDir (1 - t) i) (yDir (1 - t) j)) :=
  ((hg.velocity j).velocity i).congr fun t ht =>
    (funext (directional_twice _ _ (hg.smooth t ht))).symm

/-- The uncut matrix has polynomial growth with every derivative
required at this stage of the induction. -/
theorem coefficient (hg : Spatial m initial g)
    (hb : ∀ t ∈ Ico (0 : ℝ) 1, ∀ k : ℕ, ∃ N, NormBound k (1 - t) N (g t)) (i j : Fin 3) :
    Spatial m 1 (fun t q => diffusion (1 - t) (g t) q i j) := by
  have hs (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨fun t ht => diffusion_smooth (hs t ht) (hg.smooth t ht) (hb t ht) i j,
    fun I => ?_⟩
  exact ((hg.word I).diffusion (h := fun t => mixed I 1 (g t)) i j).congr fun z hz =>
    mixed_diffusion_at (hs _ hz.1) (hg.smooth _ hz.1) (hb _ hz.1) I 1 z.2 i j

/-- The right-hand side is jointly regular to the same order as the
density and has the same weight P. -/
theorem rhs (hg : Spatial m initial g)
    (hb : ∀ t ∈ Ico (0 : ℝ) 1, ∀ k : ℕ, ∃ N, NormBound k (1 - t) N (g t)) (ε : ℝ) :
    Spatial m initial (fun t => movingRhs ε (1 - t) (g t)) :=
  ((sum Finset.univ fun i _ => sum Finset.univ fun j _ =>
    (hg.coefficient hb i j).mul (hg.hessian i j)).add
      (hg.square.const_mul (8 * Real.pi))).const_mul ε

end Spatial
end Landau.Joint
