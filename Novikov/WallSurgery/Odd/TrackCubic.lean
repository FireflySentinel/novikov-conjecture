module

public import Novikov.WallSurgery.Odd.TrackPatch

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

abbrev CubicParameter (ι : Type) (k N : ℕ) :=
  ι → Fin (k + 2) × Fin (k + 2) × Fin (k + 2) → EuclideanSpace ℝ (Fin N)

def cubicCoordinate {k : ℕ} (a : HandleSphere (k + 1)) : Fin (k + 2) → ℝ :=
  Fin.cons 1 fun l => a.1 l

def cubicMonomial {k : ℕ} (a : HandleSphere (k + 1))
    (j : Fin (k + 2) × Fin (k + 2) × Fin (k + 2)) : ℝ :=
  cubicCoordinate a j.1 * cubicCoordinate a j.2.1 * cubicCoordinate a j.2.2

theorem exists_cubic_peak {k : ℕ} {ι : Type*} [DecidableEq ι] {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] (F₀ : Finset (ι × HandleSphere (k + 1))) (hF : F₀.card ≤ 4)
    {x₀ : ι × HandleSphere (k + 1)} (hx : x₀ ∈ F₀) (v : R) :
    ∃ s : ι → Fin (k + 2) × Fin (k + 2) × Fin (k + 2) → R,
      (∑ j, cubicMonomial x₀.2 j • s x₀.1 j = v) ∧
        ∀ x ∈ F₀, x ≠ x₀ → ∑ j, cubicMonomial x.2 j • s x.1 j = 0 := by
  classical
  set L := (F₀.erase x₀).toList with hL
  have hlen : L.length ≤ 3 := by
    rw [hL, Finset.length_toList, Finset.card_erase_of_mem hx]
    omega
  let y (t : Fin 3) : ι × HandleSphere (k + 1) := L.getD t x₀
  have form (t : Fin 3) : ∃ c : Fin (k + 2) → ℝ,
      (∑ i, c i * cubicCoordinate x₀.2 i) ≠ 0 ∧
        ((y t).1 = x₀.1 → (y t).2 ≠ x₀.2 → ∑ i, c i * cubicCoordinate (y t).2 i = 0) := by
    by_cases h : (y t).2 = x₀.2
    · refine ⟨Pi.single 0 1, ?_, fun _ h' => absurd h h'⟩
      simp [Pi.single_apply, cubicCoordinate]
    obtain ⟨d, hd⟩ : ∃ d, (y t).2.1 d ≠ x₀.2.1 d := by
      by_contra hc
      push Not at hc
      exact h (Subtype.ext (PiLp.ext hc))
    have key (a : HandleSphere (k + 1)) :
        ∑ i, (Pi.single d.succ 1 - (y t).2.1 d • Pi.single 0 1 : Fin (k + 2) → ℝ) i *
          cubicCoordinate a i = a.1 d - (y t).2.1 d := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_mul, Finset.sum_sub_distrib, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [cubicCoordinate]
    refine ⟨Pi.single d.succ 1 - (y t).2.1 d • Pi.single 0 1, ?_, fun _ _ => ?_⟩
    · rw [key]
      exact sub_ne_zero.2 hd.symm
    · rw [key, sub_self]
  choose c hc0 hc using form
  let Q (a : HandleSphere (k + 1)) : ℝ := ∏ t, ∑ i, c t i * cubicCoordinate a i
  have hQ0 : Q x₀.2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hc0 t
  have expand (a : HandleSphere (k + 1)) :
      ∑ j : Fin (k + 2) × Fin (k + 2) × Fin (k + 2),
        cubicMonomial a j * (c 0 j.1 * c 1 j.2.1 * c 2 j.2.2) = Q a := by
    change _ = ∏ t : Fin 3, ∑ i, c t i * cubicCoordinate a i
    rw [Fin.prod_univ_three, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold cubicMonomial
    ring
  let s : ι → Fin (k + 2) × Fin (k + 2) × Fin (k + 2) → R := fun i j =>
    if i = x₀.1 then ((Q x₀.2)⁻¹ * (c 0 j.1 * c 1 j.2.1 * c 2 j.2.2)) • v else 0
  have value (x : ι × HandleSphere (k + 1)) (h : x.1 = x₀.1) :
      ∑ j, cubicMonomial x.2 j • s x.1 j = ((Q x₀.2)⁻¹ * Q x.2) • v := by
    simp only [s, ite_eq_left h, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [← expand x.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨s, ?_, fun x hxF hne => ?_⟩
  · rw [value x₀ rfl, inv_mul_cancel₀ hQ0, one_smul]
  by_cases h : x.1 = x₀.1
  · have h2 : x.2 ≠ x₀.2 := fun e => hne (Prod.ext h e)
    have hxL : x ∈ L := Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hne, hxF⟩)
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem hxL
    have ey : y ⟨n, hn.trans_le hlen⟩ = x := by
      change L.getD n x₀ = x
      rw [List.getD_eq_getElem _ _ hn, e]
    have hz : Q x.2 = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨n, hn.trans_le hlen⟩ : Fin 3)) ?_
      have := hc ⟨n, hn.trans_le hlen⟩ (ey ▸ h) (ey ▸ h2)
      rwa [ey] at this
    rw [value x h, hz, mul_zero, zero_smul]
  · simp only [s, ite_eq_right h, smul_zero, Finset.sum_const_zero]

theorem exists_cubic_interpolation {k m : ℕ} {ι : Type*} [DecidableEq ι] {R : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R] (hm : m ≤ 4)
    (x : Fin m → ι × HandleSphere (k + 1)) (hx : Injective x) (v : Fin m → R) :
    ∃ s : ι → Fin (k + 2) × Fin (k + 2) × Fin (k + 2) → R,
      ∀ l, ∑ j, cubicMonomial (x l).2 j • s (x l).1 j = v l := by
  classical
  have hcard : (Finset.univ.image x).card ≤ 4 :=
    Finset.card_image_le.trans (by rwa [Finset.card_univ, Fintype.card_fin])
  choose s hs h0 using fun l => exists_cubic_peak (Finset.univ.image x) hcard
    (Finset.mem_image_of_mem x (Finset.mem_univ l)) (v l)
  refine ⟨∑ l, s l, fun l => ?_⟩
  simp only [Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single l (fun l' _ h => ?_)
    (fun h => absurd (Finset.mem_univ l) h)]
  · exact hs l
  · exact h0 l' _ (Finset.mem_image_of_mem x (Finset.mem_univ l)) fun e => h (hx e).symm

def cubicEval {k N : ℕ} {ι : Type} [Fintype ι] (i : ι) (a : HandleSphere (k + 1)) :
    CubicParameter ι k N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∑ j, cubicMonomial a j • (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (k + 2) × Fin (k + 2) × Fin (k + 2) => EuclideanSpace ℝ (Fin N)) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι =>
        Fin (k + 2) × Fin (k + 2) × Fin (k + 2) → EuclideanSpace ℝ (Fin N)) i)

theorem cubicEval_apply {k N : ℕ} {ι : Type} [Fintype ι] (i : ι) (a : HandleSphere (k + 1))
    (θ : CubicParameter ι k N) : cubicEval i a θ = ∑ j, cubicMonomial a j • θ i j := by
  simp [cubicEval]

theorem contMDiff_cubicMonomial {k : ℕ} (j : Fin (k + 2) × Fin (k + 2) × Fin (k + 2)) :
    ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, ℝ) ∞ fun a : HandleSphere (k + 1) => cubicMonomial a j := by
  have hcoord (c : Fin (k + 2)) : ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, ℝ) ∞
      fun a : HandleSphere (k + 1) => cubicCoordinate a c := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 - 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    induction c using Fin.cases with
    | zero => exact contMDiff_const
    | succ d =>
      have h₁ : ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
          fun a : HandleSphere (k + 1) => a.1 := contMDiff_coe_sphere
      exact (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.contMDiff.comp h₁
  exact ((hcoord j.1).mul (hcoord j.2.1)).mul (hcoord j.2.2)

end Novikov.WallSurgery.Odd
