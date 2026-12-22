module

public import Novikov.WallSurgery.Tori.Signature.Invariant
public import Novikov.WallSurgery.Tori.Signature.ProductSpace
public import Novikov.WallSurgery.Tori.Signature.ProductPairing
public import Novikov.WallSurgery.Tori.Signature.ProductTorusClass
public import Novikov.WallSurgery.Tori.Signature.ProductPontryagin

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts ClosedOrientedManifold.hausdorff
attribute [local instance 2000] torusChartedSpace
  ClosedOrientedManifold.compact ClosedOrientedManifold.secondCountable

variable {k n : ℕ}

def subTorus (l : List (Fin n)) : C(Torus l.length, Torus n) :=
  ⟨fun t i => if h : i ∈ l then t ⟨l.idxOf i, List.idxOf_lt_length_of_mem h⟩ else 0,
    continuous_pi fun i => by
      by_cases h : i ∈ l
      · simp only [h, dite_true]
        exact continuous_apply _
      · simp only [h, dite_false]
        exact continuous_const⟩

theorem exists_torusProduct_number (s : SignatureIndex k n)
    (N : ClosedOrientedManifold.{0} (4 * s.degree)) (hN : IsSmoothAtlas N) [ConnectedSpace N.space]
    (hsig : ordinarySignature N ≠ 0) :
    ∃ (P : ClosedOrientedManifold.{0} (k + n + 1))
      (Φ : P.space ≃ₜ N.space × Torus s.complement.length),
      IsSmoothAtlas P ∧
      ContMDiff 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        (𝓘(ℝ, Fin (4 * s.degree) → ℝ).prod 𝓘(ℝ, Fin s.complement.length → ℝ)) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, Fin (4 * s.degree) → ℝ).prod 𝓘(ℝ, Fin s.complement.length → ℝ))
        𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Φ.symm ∧
      ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (s' : SignatureIndex k n)
        (L : rationalCohomology P.space (4 * s'.degree)), IsSmoothHirzebruchLClass P s'.degree L →
        rationalCupProduct P.space s'.complement.length (4 * s'.degree) (k + n + 1) s'.length_add
            (rationalCohomologyMap (TopCat.ofHom ((subTorus s.complement).comp
              ⟨fun x => (Φ x).2, continuous_snd.comp Φ.continuous⟩)) _ (torusClass s'.complement))
            L P.rationalFundamentalClass = if s' = s then κ else 0 := by
  let l := s.complement
  have hd : 4 * s.degree + l.length = k + n + 1 := by
    rw [Nat.add_comm]
    exact s.length_add
  have hdeg : 0 < s.degree := by
    have := s.2
    unfold SignatureIndex.degree
    omega
  obtain ⟨P, Φ, hP, contΦ, contSymm, hΦ⟩ := exists_torusProductSpace hd (by omega) N hN
  let T := torusManifold l.length
  have : Nonempty N.space := inferInstance
  have : LocallyPathConnectedSpace N.space :=
    ChartedSpace.locallyPathConnectedSpace (Fin (4 * s.degree) → ℝ) N.space
  have : PathConnectedSpace N.space := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have : PathConnectedSpace T.space := inferInstanceAs (PathConnectedSpace (Torus l.length))
  have : PathConnectedSpace P.space := Φ.symm.surjective.pathConnectedSpace Φ.symm.continuous
  obtain ⟨LN, hLN, -⟩ := isSmoothHirzebruchLClass_existsUnique N hN s.degree
  let pN : P.space ⟶ N.space := TopCat.ofHom ⟨fun x => (Φ x).1, continuous_fst.comp Φ.continuous⟩
  let pT : P.space ⟶ TopCat.of (Torus l.length) :=
    TopCat.ofHom ⟨fun x => (Φ x).2, continuous_snd.comp Φ.continuous⟩
  let X := circleProduct (TopCat.of (Torus l.length)) l.length
    (fun j => (torusCoordinate l.length j).hom)
  let κ := rationalCupProduct P.space l.length (4 * s.degree) (k + n + 1) s.length_add
    (rationalCohomologyMap pT l.length X) (rationalCohomologyMap pN (4 * s.degree) LN)
    P.rationalFundamentalClass
  have hκ : κ ≠ 0 := by
    have value := smoothLClass_top_eq_signature hdeg N hN LN hLN
    refine cup_productFundamentalClass_ne_zero hd s.length_add N T P Φ LN ?_ X
      (circleProduct_coordinates_ne_zero l.length)
    rw [value]
    exact_mod_cast hsig
  have pull (s' : SignatureIndex k n) :
      rationalCohomologyMap (TopCat.ofHom ((subTorus l).comp
          ⟨fun x => (Φ x).2, continuous_snd.comp Φ.continuous⟩)) _ (torusClass s'.complement) =
        rationalCohomologyMap pT _ (circleProduct (TopCat.of (Torus l.length))
          s'.complement.length
          (fun j => ((torusCoordinate n (s'.complement.get j)).hom).comp (subTorus l))) := by
    rw [torusClass_eq_circleProduct, circleProduct_pullback, circleProduct_pullback]
    rfl
  refine ⟨P, Φ, hP, contΦ, contSymm, κ, hκ, fun s' L hL => ?_⟩
  obtain ⟨LN', hLN', -⟩ := isSmoothHirzebruchLClass_existsUnique N hN s'.degree
  have hLP : L = rationalCohomologyMap pN (4 * s'.degree) LN' :=
    (isSmoothHirzebruchLClass_existsUnique P hP s'.degree).unique hL
      (isSmoothHirzebruchLClass_productFst hd N P Φ hΦ s'.degree LN' hLN')
  rw [pull, hLP]
  by_cases hs : s' = s
  · subst hs
    rw [ite_eq_left rfl]
    have e : LN' = LN := (isSmoothHirzebruchLClass_existsUnique N hN s'.degree).unique hLN' hLN
    have c : (fun j => ((torusCoordinate n (s'.complement.get j)).hom).comp (subTorus l)) =
        fun j : Fin l.length => (torusCoordinate l.length j).hom := by
      funext j
      refine ContinuousMap.ext fun t => ?_
      change (if h : l.get j ∈ l then t ⟨l.idxOf (l.get j), _⟩ else 0) = t j
      rw [dite_eq_left (List.get_mem l j)]
      refine congrArg t (Fin.ext ?_)
      exact (s'.1ᶜ.sort_nodup (· ≤ ·)).idxOf_getElem j.1 j.2
    rw [e, c]
  · rw [ite_eq_right hs]
    have hsum := s'.length_add
    rcases lt_trichotomy s'.degree s.degree with h | h | h
    · have big : l.length < s'.complement.length := by omega
      have z : circleProduct (TopCat.of (Torus l.length)) s'.complement.length
          (fun j => ((torusCoordinate n (s'.complement.get j)).hom).comp (subTorus l)) = 0 :=
        cohomology_eq_zero_above T big _
      rw [z, map_zero]
      exact LinearMap.congr_fun (LinearMap.congr_fun (map_zero
        (rationalCupBilinear P.space _ _ _ s'.length_add)) _) _
    · have len : s'.complement.length = l.length := by omega
      have miss : ∃ i ∈ s'.complement, i ∉ l := by
        by_contra hc
        push Not at hc
        refine hs (Subtype.ext (compl_injective (Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_)))
        · exact (Finset.mem_sort (· ≤ ·)).mp (hc i ((Finset.mem_sort (· ≤ ·)).mpr hi))
        · have h₁ := s.1ᶜ.length_sort (· ≤ ·)
          have h₂ := s'.1ᶜ.length_sort (· ≤ ·)
          change s'.complement.length = _ at h₂
          change l.length = _ at h₁
          omega
      obtain ⟨i, hi, hil⟩ := miss
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi
      rw [circleProduct_eq_zero_of_const (TopCat.of (Torus l.length)) s'.complement.length _ j 0
        (ContinuousMap.ext fun t => by
          change (if h : s'.complement.get j ∈ l then t ⟨l.idxOf (s'.complement.get j), _⟩
            else 0) = 0
          rw [dite_eq_right (by
            rw [hj]
            exact hil)]), map_zero]
      exact LinearMap.congr_fun (LinearMap.congr_fun (map_zero
        (rationalCupBilinear P.space _ _ _ s'.length_add)) _) _
    · have zero : LN' = 0 := cohomology_eq_zero_above N (by omega) LN'
      rw [zero, map_zero]
      exact LinearMap.congr_fun (map_zero
        (rationalCupBilinear P.space _ _ _ s'.length_add _)) _

end Novikov.WallSurgery.Tori
