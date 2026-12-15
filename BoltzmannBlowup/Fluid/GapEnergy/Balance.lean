module

public import BoltzmannBlowup.Fluid.GapEnergy.Equation

/-!
# Coercive H² energy inequality with the spectral gap

In `sec:regular` §2.2, the scalar product of the differentiated source
with the error uses Z on the two collision terms and the leading defect,
and E only on the next defect. The bound below is independent of the
higher derivatives used to justify the energy identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

private theorem combine {u v w : Family} (hu : Valid u) (hv : Valid v) (hw : Valid w)
    (a b : ℝ) :
    Valid (fun i z => a * v i z + b * w i z) ∧
      pair u (fun i z => a * v i z + b * w i z) = a * pair u v + b * pair u w := by
  refine ⟨Valid.of_square (fun i => ((hv i).scale a).add ((hw i).scale b)),?_⟩
  unfold pair
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_add,mul_left_comm (u i _) a,mul_left_comm (u i _) b]
  rw [integral_add (((hu i).mul (hv i)).const_mul _) (((hu i).mul (hw i)).const_mul _),
    integral_const_mul,integral_const_mul]

/-- Exact splitting of the differentiated scalar product into its five terms. -/
theorem drive_pair {u q p w r : Family} (ε : ℝ) (hu : Valid u) (hq : Valid q)
    (hp : Valid p) (hw : Valid w) (hr : Valid r) :
    pair u (fun i => drive ε (u i) (q i) (p i) (w i) (r i)) =
      2 * ε⁻¹ ^ 2 * pair u (fun i => linear (u i)) +
      ε⁻¹ * (pair u q + 2 * pair u p) - (pair u w + ε * pair u r) := by
  obtain ⟨hc,h₁⟩ := combine hu hq hp 1 2
  obtain ⟨hd,h₂⟩ := combine hu hw hr 1 ε
  obtain ⟨hf,h₃⟩ := combine hu hu.linear hc (2 * ε⁻¹ ^ 2) ε⁻¹
  have he := (combine hu hf hd 1 (-1)).2
  rw [h₃,h₁,h₂] at he
  unfold drive
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using he

/-- Constant in the differentiated inequality for a profile with
squared coefficient and residual bounds B. -/
def energyCoefficient (B : ℝ) : ℝ :=
  let K := Real.sqrt (Fintype.card H2.Index * B)
  let b := Real.sqrt H2.collisionConstant
  1 + b + 2 * b * K + K

/-- The differentiated inequality has a strictly positive constant. -/
theorem energyCoefficient_pos (B : ℝ) : 0 < energyCoefficient B := by
  unfold energyCoefficient
  dsimp
  positivity

private theorem arithmetic {ε c B E Z L Q P W R : ℝ} (hε : 0 < ε) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hc : c * Z ^ 2 ≤ -2 * L)
    (hq : |Q| ≤ Z * (Real.sqrt H2.collisionConstant * E * E))
    (hp : |P| ≤ Z * (Real.sqrt H2.collisionConstant * Real.sqrt (Fintype.card H2.Index * B) * E))
    (hw : |W| ≤ Z * Real.sqrt (Fintype.card H2.Index * B))
    (hr : |R| ≤ E * Real.sqrt (Fintype.card H2.Index * B)) :
    2 * ε⁻¹ ^ 2 * L + ε⁻¹ * (Q + 2 * P) - (W + ε * R) + c * ε⁻¹ ^ 2 * Z ^ 2 ≤
      energyCoefficient B * (ε⁻¹ * (E + E ^ 2) * Z + Z + ε * E) := by
  let b := Real.sqrt H2.collisionConstant
  let K := Real.sqrt (Fintype.card H2.Index * B)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left hc (sq_nonneg ε⁻¹)
  have h₂ := mul_le_mul_of_nonneg_left
    (add_le_add (abs_le.mp hq).2 (mul_le_mul_of_nonneg_left (abs_le.mp hp).2
      (show (0:ℝ) ≤ 2 by norm_num))) (inv_nonneg.mpr hε.le)
  have h₃ := add_le_add (abs_le.mp hw).1 (mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hε.le)
  have hA : b ≤ energyCoefficient B := by
    change b ≤ 1 + b + 2 * b * K + K
    linarith [mul_nonneg hb hK]
  have hB : 2 * b * K ≤ energyCoefficient B := by
    change 2 * b * K ≤ 1 + b + 2 * b * K + K
    linarith
  have hC : K ≤ energyCoefficient B := by
    change K ≤ 1 + b + 2 * b * K + K
    linarith [mul_nonneg hb hK]
  calc
    _ ≤ ε⁻¹ * (2 * b * K * E + b * E ^ 2) * Z + K * Z + ε * (K * E) := by
      unfold b K
      linarith only [h₁,h₂,h₃]
    _ ≤ ε⁻¹ * (energyCoefficient B * E + energyCoefficient B * E ^ 2) * Z +
        energyCoefficient B * Z + ε * (energyCoefficient B * E) := by gcongr
    _ = _ := by ring

variable {ε S B D t c C : ℝ} {a w r g e : Gas} {q p : H2.Index → Series}

/-- The full differentiated source satisfies the coercive estimate at
every time, with no assumption on the size of the error. -/
theorem Profile.coercive (h : Profile ε S B a w r) (he : Controlled S e D)
    (hc : Gap c) (hε : 0 < ε) (hq : CollisionJets S e e q)
    (hp : CollisionJets S a e p) (ht : t ∈ Icc 0 S) :
    pair (derivatives e t) (snapshot (terms ε e w r q p) t) + c * ε⁻¹ ^ 2 * Z e t ^ 2 ≤
      energyCoefficient B * (ε⁻¹ * (E e t + E e t ^ 2) * Z e t + Z e t + ε * E e t) := by
  obtain ⟨_,hq'⟩ := hq.square
  obtain ⟨_,hp'⟩ := hp.square
  have hvq : Valid (snapshot q t) := Valid.of_square fun i => hq' i t ht
  have hvp : Valid (snapshot p t) := Valid.of_square fun i => hp' i t ht
  have hu := derivatives_valid he ht
  have hw := derivatives_valid h.leading ht
  have hr := derivatives_valid h.next ht
  have hz : 0 ≤ Z e t := length_nonneg _
  have hE : 0 ≤ E e t := length_nonneg _
  have heq : pair (derivatives e t) (snapshot (terms ε e w r q p) t) = _ :=
    drive_pair ε hu hvq hvp hw hr
  rw [heq]
  refine arithmetic hε hE hz (hc.spatial hu) (hq.pair_bound he ht)
    ((hp.pair_bound he ht).trans ?_) ((hu.abs_pair_micro hw (h.zero t ht)).trans ?_)
    ((hu.abs_pair hr).trans ?_)
  · have ha := E_bound h.coeff ht
    gcongr
  · exact mul_le_mul_of_nonneg_left (E_bound h.leading ht) hz
  · exact mul_le_mul_of_nonneg_left (E_bound h.next ht) hE

/-- The differential inequality of §2.2, with one-sided endpoint derivatives. -/
def Differential (ε S c C : ℝ) (e : Gas) : Prop :=
  ∀ t ∈ Icc 0 S, ∃ d : ℝ,
    HasDerivWithinAt (fun s => E e s ^ 2) d (Icc 0 S) t ∧
      d / 2 + c * ε⁻¹ ^ 2 * Z e t ^ 2 ≤
        C * (ε⁻¹ * (E e t + E e t ^ 2) * Z e t + Z e t + ε * E e t)

/-- The displayed differential inequality holds for any smooth solution of
the fluctuation equation and the specified comparison profile. -/
theorem Profile.differential (h : Profile ε S B a w r) (hc : Gap c) (hε : 0 < ε)
    (hg : Fluctuation ε S g) : Differential ε S c (energyCoefficient B) (g - a) := by
  obtain ⟨_,he,hd⟩ := h.difference hg
  obtain ⟨q,hq⟩ := collision_jets he he
  obtain ⟨p,hp⟩ := collision_jets h.coeff he
  intro t ht
  refine ⟨_,h.derivative he hd hq hp ht,?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h.coercive he hc hε hq hp ht

/-- On the open interval the derivative is the ordinary time derivative. -/
theorem Differential.interior (h : Differential ε S c C e) (ht : t ∈ Ioo 0 S) :
    deriv (fun s => E e s ^ 2) t / 2 + c * ε⁻¹ ^ 2 * Z e t ^ 2 ≤
      C * (ε⁻¹ * (E e t + E e t ^ 2) * Z e t + Z e t + ε * E e t) := by
  obtain ⟨_,hd,hb⟩ := h t (Ioo_subset_Icc_self ht)
  rwa [(hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]

end BoltzmannBlowup.Fluid.GapEnergy
