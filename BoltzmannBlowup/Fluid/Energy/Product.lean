module

public import BoltzmannBlowup.Fluid.Energy.ChainCollision

/-!
# The differentiated bilinear estimate

In §2, `sec:regular`, `collision_chain` bounds the differentiated
source by the product of the current energies of the two inputs, in the
sense of `Microscopic`. Induction on words of derivatives handles the
Leibniz sum. The lowest-order estimate is `jet_product`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

/-- A uniform bound for the constants up to derivative order six. -/
def productConstant : ℝ := 4 ^ 6 * embedding

/-- Positivity of the product estimate constant. -/
theorem productConstant_pos : 0 < productConstant :=
  mul_pos (by norm_num) embedding_pos

variable {S A B : ℝ} {f g : Gas} {l : List (Fin 3)}

private theorem product_rule (hf : Controlled S f A) (hg : Controlled S g B)
    (l : List (Fin 3)) {i j : List (Fin 3)}
    (hlen : i.length + j.length + l.length ≤ 6) :
    ∃ q : Series, Chain S l (fun t => collision (jet i f t) (jet j g t)) q ∧
      ∀ t ∈ Icc 0 S, Microscopic (q t)
        (4 ^ l.length * embedding * energy (f t) * energy (g t)) := by
  induction l using List.reverseRecOn generalizing i j with
  | nil =>
    have hi : i.length ≤ 6 := by omega
    have hj : j.length ≤ 6 := by omega
    refine ⟨_, ((hf.strip hi).collide (hg.strip hj)).nil, ?_⟩
    intro t ht
    simp only [List.length_nil, pow_zero, one_mul]
    exact jet_product hf hg (by omega) ht
  | append_singleton l d ih =>
    simp only [List.length_append, List.length_singleton] at hlen
    have hi : i.length < 6 := by omega
    have hj : j.length < 6 := by omega
    obtain ⟨p, hp, hp'⟩ := ih (i := d :: i) (j := j) (by rw [List.length_cons]; omega)
    obtain ⟨q, hq, hq'⟩ := ih (i := i) (j := d :: j) (by rw [List.length_cons]; omega)
    refine ⟨_, (hp.add hq).snoc ((hf.step hi d).collide (hg.step hj d)), ?_⟩
    intro t ht
    refine ((hp' t ht).add (hq' t ht)).widen ?_
    rw [List.length_append, List.length_singleton, pow_succ]
    exact le_of_eq (by ring)

/-- The collision product rule in the energy norm. The estimate remains
valid for every time, so no exceptional parameter values are needed. -/
theorem collision_chain (hf : Controlled S f A) (hg : Controlled S g B) (hl : l.length ≤ 6) :
    ∃ q : Series, Chain S l (fun t => collision (jet [] f t) (jet [] g t)) q ∧
      ∀ t ∈ Icc 0 S, Microscopic (q t) (productConstant * energy (f t) * energy (g t)) := by
  obtain ⟨q, hc, hq⟩ := product_rule hf hg l (i := []) (j := []) (by simpa using hl)
  refine ⟨q, hc, fun t ht => (hq t ht).widen ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hl)
      embedding_pos.le) (energy_nonneg _)) (energy_nonneg _)

/-- The same estimate with uniform bounds on both factors. -/
theorem uniform_collision_chain (hf : Controlled S f A) (hg : Controlled S g B)
    (hl : l.length ≤ 6) :
    ∃ q : Series, Chain S l (fun t => collision (jet [] f t) (jet [] g t)) q ∧
      ∀ t ∈ Icc 0 S, Microscopic (q t) (productConstant * (count * A) * (count * B)) := by
  obtain ⟨q, hc, hq⟩ := collision_chain hf hg hl
  refine ⟨q, hc, fun t ht => (hq t ht).widen ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.energy_le ht) productConstant_pos.le)
    (hg.energy_le ht) (energy_nonneg _)
    (mul_nonneg productConstant_pos.le ((energy_nonneg _).trans (hf.energy_le ht)))

end BoltzmannBlowup.Fluid.Energy
