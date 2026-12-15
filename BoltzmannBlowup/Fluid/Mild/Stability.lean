module

public import BoltzmannBlowup.Fluid.Mild.Source

/-!
# Stability and uniqueness in the transported envelope

Section 5, `eq:control`. The difference equation on any closed slab
up to T+1 has an integrable Lipschitz bound including the focusing
slice as a removable exception. This gives stability with a single
constant valid for the entire slab.
The main declarations are `stability` and `uniqueness`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U S A B : ℝ} {F G : Gas}

/-- A solution also satisfies any weaker upper bound. -/
theorem Solution.enlarge (hf : Solution ε T U A F) (h : A ≤ B) :
    Solution ε T U B F :=
  ⟨hf.continuous, (hf.weighted.enlarge h).bound, hf.integrable, hf.mild, hf.flow⟩

/-- Restriction of a solution to a shorter closed time slab. -/
theorem Solution.restrict (hf : Solution ε T U A F) (h : S ≤ U) :
    Solution ε T S A F := by
  have hs : Icc (0 : ℝ) S ⊆ Icc 0 U := Icc_subset_Icc le_rfl h
  exact ⟨hf.weighted.joint.mono hs, fun t ht => hf.bound t (hs ht),
    fun y v => (hf.integrable y v).mono_set hs,
    fun t ht => hf.mild t (hs ht),
    fun t ht hn y v => (hf.flow t (hs ht) hn y v).mono hs⟩

/-- Integrability of the signed source difference along a trajectory. -/
theorem Solution.sub_integrable (hf : Solution ε T U A F) (hg : Solution ε T U B G)
    (y v : Vel) : IntegrableOn (fun s =>
      (signed ε F - signed ε G) s (freeX ε s y v) v) (Icc 0 U) :=
  (hf.integrable y v).sub (hg.integrable y v)

/-- The Volterra equation for the difference with arbitrary initial
data and a slice estimate for the chosen weight. -/
theorem Solution.volterra_sub {D K : ℝ} {W : Gas} (hf : Solution ε T U A F)
    (hg : Solution ε T U B G) (hi : ∀ x v, |F 0 x v - G 0 x v| ≤ D * W 0 x v)
    (hs : ∀ t ∈ regularTimes T U, ∀ x, ∀ a : ℝ, 0 ≤ a →
      (∀ z, |F t x z - G t x z| ≤ a * W t x z) → ∀ v,
      |signed ε F t x v - signed ε G t x v| ≤ K * a * timeWeight T t * W t x v) :
    Volterra ε T U D K W (F - G) (signed ε F - signed ε G) := by
  refine ⟨hf.sub_integrable hg, ?_,hi,hs⟩
  intro t ht y v
  have he := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  simp only [Pi.sub_apply, hf.mild t ht, hg.mild t ht, signed]
  rw [integral_sub ((hf.integrable y v).mono_set he) ((hg.integrable y v).mono_set he)]
  ring

/-- Weighted Lipschitz stability on a closed slab. The constant depends
only on the common weight bound, the times and the scaling parameter. -/
theorem stability (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T + 1) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F G : Gas}, Solution ε T U B F → Solution ε T U B G →
      ∀ {η : ℝ}, 0 ≤ η → (∀ x v, |F 0 x v - G 0 x v| ≤ η * envelope ε T 0 x v) →
      ∀ t ∈ Icc 0 U, ∀ x v, |F t x v - G t x v| ≤ C * η * envelope ε T t x v := by
  obtain ⟨D,hd⟩ := kernel_bounds hε hT.le hU
  have hD := hd.pos
  let K := (ε ^ 2)⁻¹ * (4 * B * D)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2 * clock T (2 * (K * 1)) U, mul_pos zero_lt_two (clock_pos _ _ _), ?_⟩
  intro F G hf hg η hη hi
  have ht := hf.volterra_sub (K := K) hg hi (fun _ hr _ _ ha he =>
    hd.signed_lipschitz hB.le hf.weighted hg.weighted hr ha he)
  have hu := volterra_bound hT.le hK hη (envelope_flightWeight ε T U) ht
    ⟨B + B, by positivity, (hf.weighted.sub hg.weighted).bound⟩
  intro t hr x v
  exact (hu t hr x v).trans_eq (by ring)

/-- Equal initial data give identical solutions throughout the slab,
even if the two upper bounds differ. -/
theorem uniqueness (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T + 1)
    (hf : Solution ε T U A F) (hg : Solution ε T U B G)
    (hi : ∀ x v, F 0 x v = G 0 x v) :
    ∀ t ∈ Icc 0 U, ∀ x v, F t x v = G t x v := by
  let R := max 1 (max A B)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,_,hc⟩ := stability hε hT hU hR
  have hs := hc (hf.enlarge ((le_max_left A B).trans (le_max_right _ _)))
    (hg.enlarge ((le_max_right A B).trans (le_max_right _ _))) (le_refl 0)
    (fun x v => by rw [hi, sub_self, abs_zero, zero_mul])
  intro t ht x v
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [mul_zero, zero_mul] using hs t ht x v))

end BoltzmannBlowup.Fluid.Mild
