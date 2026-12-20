module

public import Novikov.StageKan
public import Novikov.KanStableHurewicz
public import Novikov.StableExactness

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)

def stagePointedKan (k : ℤ) (hK : StageKan d k) :
    PointedKan ((canonicalProjectiveStableData d).level k) where
  pt n := stageZero d k n
  sface_pt _ _ f := Subtype.ext (zeroProjectiveAdDataAt_restrict d.matrixAdjointData
    (canonicalZeroProjectiveChain C) k (SemiSimplexCategory.homEquiv.symm f))
  kan n i y hy := hK n i y (fun j j' hj hj' S f g h => by
    have h' := hy j j' hj hj' S.len (SemiSimplexCategory.homEquiv f)
      (SemiSimplexCategory.homEquiv g) (by
        have e := congrArg SemiSimplexCategory.homEquiv h
        rw [SemiSimplexCategory.homEquiv_comp,SemiSimplexCategory.homEquiv_comp] at e
        unfold semiSimplexFace at e
        rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e)
    unfold sface at h'
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h'
    exact h')

theorem adVanishingBelow_iff_vanishes (k : ℤ) (hK : StageKan d k) (n r : ℕ)
    (A : stageAd d k n) :
    adVanishingBelow d r A ↔ Vanishes (stagePointedKan d k hK) r n A := by
  constructor
  · intro h m hm f
    exact h ⦋m⦌ₛ (SemiSimplexCategory.homEquiv.symm f) hm
  · intro h T f hT
    have h' := h T.len hT (SemiSimplexCategory.homEquiv f)
    unfold sface at h'
    rw [Equiv.symm_apply_apply] at h'
    exact h'

def stageAugment (k : ℤ) (n : ℕ) : (stageAd d k n →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1:ℚ))

theorem stageAugment_single (k : ℤ) (n : ℕ) (A : stageAd d k n) (c : ℚ) :
    stageAugment d k n (Finsupp.single A c) = c := by
  rw [stageAugment,Finsupp.linearCombination_single,smul_eq_mul,mul_one]

theorem stageAugment_boundary (k : ℤ) (n : ℕ) (z : stageAd d k (n+1) →₀ ℚ) :
    stageAugment d k n (stageBoundary d k n z) =
      (∑ i : Fin (n+2), (-1:ℚ)^i.val) * stageAugment d k (n+1) z := by
  have h : (stageAugment d k n).comp (stageBoundary d k n) =
      (∑ i : Fin (n+2), (-1:ℚ)^i.val) • stageAugment d k (n+1) := by
    refine Finsupp.lhom_ext' (fun A => LinearMap.ext_ring ?_)
    change stageAugment d k n (stageBoundary d k n (Finsupp.single A 1)) =
      (∑ i : Fin (n+2), (-1:ℚ)^i.val) • stageAugment d k (n+1) (Finsupp.single A 1)
    rw [stageBoundary_single,map_sum,stageAugment_single,smul_eq_mul,mul_one]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul,stageAugment_single,← Int.cast_smul_eq_zsmul ℚ,smul_eq_mul,mul_one,
      Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact LinearMap.congr_fun h z

theorem stageSkeletonChains_iff (k : ℤ) (hK : StageKan d k) (n r : ℕ) (y : stageAd d k n →₀ ℚ) :
    y ∈ stageSkeletonChains d k n r ↔
      y ∈ Finsupp.supported ℚ ℚ {A | Vanishes (stagePointedKan d k hK) r n A} ∧
        stageAugment d k n y = 0 := by
  have hz : Vanishes (stagePointedKan d k hK) r n (stageZero d k n) :=
    vanishes_pt (stagePointedKan d k hK) r n
  constructor
  · intro h
    unfold stageSkeletonChains at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A,hA,rfl⟩ := hx
      unfold stageAtom
      refine ⟨Submodule.sub_mem _ (supported_single _ _
        ((adVanishingBelow_iff_vanishes d k hK n r A).mp hA) _) (supported_single _ _ hz _),?_⟩
      rw [map_sub,stageAugment_single,stageAugment_single,sub_self]
    | zero => exact ⟨Submodule.zero_mem _,map_zero _⟩
    | add _ _ _ _ hx hy =>
      exact ⟨Submodule.add_mem _ hx.1 hy.1,by rw [map_add,hx.2,hy.2,add_zero]⟩
    | smul a _ _ hx =>
      exact ⟨Submodule.smul_mem _ a hx.1,by rw [map_smul,hx.2,smul_zero]⟩
  · rintro ⟨hs,ha⟩
    have h : ∀ z : stageAd d k n →₀ ℚ,
        z ∈ Finsupp.supported ℚ ℚ ({A | Vanishes (stagePointedKan d k hK) r n A} : Set (stageAd d k n)) →
        z - stageAugment d k n z • Finsupp.single (stageZero d k n) 1 ∈
          stageSkeletonChains d k n r := by
      intro z hz'
      refine supported_linear (LinearMap.id - (stageAugment d k n).smulRight
        (Finsupp.single (stageZero d k n) 1))
        ({A | Vanishes (stagePointedKan d k hK) r n A} : Set (stageAd d k n))
        (stageSkeletonChains d k n r) (fun A hA => ?_) z hz'
      change Finsupp.single A 1 - stageAugment d k n (Finsupp.single A 1) •
        Finsupp.single (stageZero d k n) 1 ∈ stageSkeletonChains d k n r
      rw [stageAugment_single,one_smul]
      exact Submodule.subset_span ⟨A,(adVanishingBelow_iff_vanishes d k hK n r A).mpr hA,rfl⟩
    have e : y - stageAugment d k n y • Finsupp.single (stageZero d k n) (1:ℚ) = y := by
      rw [ha]
      simp
    exact e ▸ h y hs

theorem stageSkeleton_normalize (k : ℤ) (hK : StageKan d k) (n r : ℕ)
    (y y' : stageAd d k (n+1) →₀ ℚ) (w : stageAd d k (n+2) →₀ ℚ)
    (hy : stageAugment d k (n+1) y = 0)
    (hy' : y' ∈ Finsupp.supported ℚ ℚ {A | Vanishes (stagePointedKan d k hK) r (n+1) A})
    (hw : y - y' = stageBoundary d k (n+1) w) :
    ∃ a ∈ stageSkeletonChains d k (n+1) r, ∃ b ∈ stageReduced d k (n+2),
      stageBoundary d k (n+1) b = y-a := by
  let q : ∀ m, stageAd d k m →₀ ℚ := fun m => Finsupp.single (stageZero d k m) 1
  let ε := stageAugment d k (n+2) w
  let b := w - ε • q (n+2)
  let c : ℚ := ∑ i : Fin (n+3), (-1:ℚ)^i.val
  have hq : stageBoundary d k (n+1) (q (n+2)) = c • q (n+1) := by
    rw [show c • q (n+1) = ∑ i : Fin (n+3), (-1:ℚ)^i.val • q (n+1) from Finset.sum_smul,
      stageBoundary_single]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace i)
        (stageZero d k (n+2)) = stageZero d k (n+1) :=
      Subtype.ext (zeroProjectiveAdDataAt_restrict d.matrixAdjointData
        (canonicalZeroProjectiveChain C) k (semiSimplexFace i))
    rw [e,← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]
  have hb : stageAugment d k (n+2) b = 0 := by
    simp only [b,q,map_sub,map_smul,stageAugment_single,smul_eq_mul,mul_one,ε,sub_self]
  have hbd : stageBoundary d k (n+1) b = y - (y' + (ε*c) • q (n+1)) := by
    simp only [b,map_sub,map_smul,hq,← hw,smul_smul]
    abel
  refine ⟨y' + (ε*c) • q (n+1),?_,b,?_,hbd⟩
  · refine (stageSkeletonChains_iff d k hK (n+1) r _).mpr ⟨?_,?_⟩
    · exact Submodule.add_mem _ hy' (Submodule.smul_mem _ _ (supported_single _ _
        (vanishes_pt (stagePointedKan d k hK) r (n+1)) _))
    · have e : y' + (ε*c) • q (n+1) = y - stageBoundary d k (n+1) b := by
        rw [hbd]
        abel
      rw [e,map_sub,hy,stageAugment_boundary,hb,mul_zero,sub_zero]
  · have h0 : ∀ m (A : stageAd d k m), adVanishingBelow d 0 A :=
      fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim
    have h : b ∈ stageSkeletonChains d k (n+2) 0 :=
      (stageSkeletonChains_iff d k hK (n+2) 0 b).mpr
        ⟨fun A _ => (adVanishingBelow_iff_vanishes d k hK (n+2) 0 A).mp (h0 _ A),hb⟩
    exact stageSkeletonChains_le d k (n+2) 0 h

theorem stageSkeleton_cycle_reduce_of (hE : StableExactness.{1}) (k : ℤ) (hK : StageKan d k)
    (n r : ℕ) (hr : n+3 < 2*r) (y : stageAd d k (n+1) →₀ ℚ)
    (hy : y ∈ stageSkeletonChains d k (n+1) r) (hdy : stageBoundary d k n y = 0) :
    ∃ a ∈ stageSkeletonChains d k (n+1) (n+1), ∃ b ∈ stageReduced d k (n+2),
      stageBoundary d k (n+1) b = y-a := by
  have hy' := (stageSkeletonChains_iff d k hK (n+1) r y).mp hy
  obtain ⟨y',hs,w,hw⟩ := stable_iterate hE (stagePointedKan d k hK) n (n+1) le_rfl r (by omega)
    (by omega) y hy'.1 (by
      change stageBoundary d k n y ∈ _
      rw [hdy]
      exact Submodule.zero_mem _)
  exact stageSkeleton_normalize d k hK n (n+1) y y' w hy'.2 hs hw

theorem stageSkeleton_boundary_reduce_of (hE : StableExactness.{1}) (k : ℤ) (hK : StageKan d k)
    (n r : ℕ) (hr : n+3 < 2*r) (y : stageAd d k (n+1) →₀ ℚ)
    (hy : y ∈ stageSkeletonChains d k (n+1) r)
    (hdy : stageBoundary d k n y ∈ stageSkeletonChains d k n n) :
    ∃ y' ∈ stageSkeletonChains d k (n+1) n, stageBoundary d k n y' = stageBoundary d k n y := by
  have hy' := (stageSkeletonChains_iff d k hK (n+1) r y).mp hy
  obtain ⟨y',hs,w,hw⟩ := stable_iterate hE (stagePointedKan d k hK) n n (by omega) r (by omega)
    (by omega) y hy'.1 ((stageSkeletonChains_iff d k hK n n _).mp hdy).1
  obtain ⟨a,ha,b,_,hb⟩ := stageSkeleton_normalize d k hK n n y y' w hy'.2 hs hw
  refine ⟨a,ha,?_⟩
  have h : stageBoundary d k n (stageBoundary d k (n+1) b) = 0 :=
    chainBd_chainBd ((canonicalProjectiveStableData d).level k) n b
  rw [hb,map_sub,sub_eq_zero] at h
  exact h.symm

theorem stageSkeleton_cycle_reduce (k : ℤ) (hK : StageKan d k) (n r : ℕ) (hr : n+3 < 2*r)
    (y : stageAd d k (n+1) →₀ ℚ) (hy : y ∈ stageSkeletonChains d k (n+1) r)
    (hdy : stageBoundary d k n y = 0) :
    ∃ a ∈ stageSkeletonChains d k (n+1) (n+1), ∃ b ∈ stageReduced d k (n+2),
      stageBoundary d k (n+1) b = y-a :=
  stageSkeleton_cycle_reduce_of d stableExactness k hK n r hr y hy hdy

theorem stageSkeleton_boundary_reduce (k : ℤ) (hK : StageKan d k) (n r : ℕ) (hr : n+3 < 2*r)
    (y : stageAd d k (n+1) →₀ ℚ) (hy : y ∈ stageSkeletonChains d k (n+1) r)
    (hdy : stageBoundary d k n y ∈ stageSkeletonChains d k n n) :
    ∃ y' ∈ stageSkeletonChains d k (n+1) n, stageBoundary d k n y' = stageBoundary d k n y :=
  stageSkeleton_boundary_reduce_of d stableExactness k hK n r hr y hy hdy

end Novikov
