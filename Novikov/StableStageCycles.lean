module

public import Novikov.StableStageDetection
public import Novikov.ProjectiveStableComparison
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)

abbrev stageAd (k : ℤ) (n : ℕ) := ProjectiveAd d.matrixAdjointData k ⦋n⦌ₛ

abbrev stageZero (k : ℤ) (n : ℕ) : stageAd d k n :=
  zeroProjectiveAdAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
    (canonicalZeroProjectiveChain_isZero C) k ⦋n⦌ₛ

def stageAtom (k : ℤ) (n : ℕ) (A : stageAd d k n) : stageAd d k n →₀ ℚ :=
  Finsupp.single A 1 - Finsupp.single (stageZero d k n) 1

def stageRealization (k : ℤ) (n : ℕ) (j : ℤ) (h : (n:ℤ)-k=j) :
    (stageAd d k n →₀ ℚ) →ₗ[ℚ] (canonicalProjectiveStableChains d).X j :=
  Finsupp.lsum (R:=ℚ) ℚ (fun A => LinearMap.toSpanSingleton ℚ _
    ((canonicalProjectiveStableData d).stableGenerator k n j h A))

theorem stageRealization_single (k : ℤ) (n : ℕ) (j : ℤ) (h : (n:ℤ)-k=j)
    (A : stageAd d k n) :
    stageRealization d k n j h (Finsupp.single A 1) =
      (canonicalProjectiveStableData d).stableGenerator k n j h A := by
  simp [stageRealization,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

theorem stageRealization_atom (k : ℤ) (n : ℕ) (j : ℤ) (h : (n:ℤ)-k=j)
    (A : stageAd d k n) :
    stageRealization d k n j h (stageAtom d k n A) =
      (canonicalProjectiveStableData d).stableGenerator k n j h A := by
  rw [stageAtom,map_sub,stageRealization_single,stageRealization_single]
  have hz := (canonicalProjectiveStableData d).stableGenerator_zero k n j h (stageZero d k n) rfl
  exact (congrArg (fun y => (canonicalProjectiveStableData d).stableGenerator k n j h A - y)
    hz).trans (sub_zero _)

def stageReduced (k : ℤ) (n : ℕ) :
    Submodule ℚ (stageAd d k n →₀ ℚ) :=
  Submodule.span ℚ (Set.range (stageAtom d k n))

theorem stageRealization_injective (k : ℤ) (n : ℕ) (j : ℤ) (h : (n:ℤ)-k=j) :
    Set.InjOn (stageRealization d k n j h) (stageReduced d k n) := by
  let M := ModuleCat.of ℚ (stageAd d k n →₀ ℚ)
  have hz : stageAtom d k n (stageZero d k n) = 0 := by unfold stageAtom; exact sub_self _
  obtain ⟨F,hF⟩ := stableStage_extension d.matrixAdjointData (canonicalZeroProjectiveChain C)
    (canonicalZeroProjectiveChain_isZero C) M k n j h (stageAtom d k n) hz
  let L : (canonicalProjectiveStableChains d).X j →ₗ[ℚ] (stageAd d k n →₀ ℚ) := F
  have hs (x : stageAd d k n →₀ ℚ) (hx : x ∈ stageReduced d k n) :
      L (stageRealization d k n j h x) = x := by
    unfold stageReduced at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A,rfl⟩ := hx
      rw [stageRealization_atom]
      exact hF A
    | zero => rw [map_zero,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul a x _ hx => rw [map_smul,map_smul,hx]
  intro x hx y hy hxy
  exact (hs x hx).symm.trans ((congrArg L hxy).trans (hs y hy))

abbrev stageBoundary (k : ℤ) (n : ℕ) :
    (stageAd d k (n+1) →₀ ℚ) →ₗ[ℚ] (stageAd d k n →₀ ℚ) :=
  ((canonicalProjectiveStableData d).levelChains k |>.d (n+1) n).hom

theorem stageBoundary_single (k : ℤ) (n : ℕ) (A : stageAd d k (n+1)) :
    stageBoundary d k n (Finsupp.single A 1) = ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      Finsupp.single (projectiveAdRestriction d.matrixAdjointData (semiSimplexFace i) A) (1:ℚ) :=
  (canonicalProjectiveStableData d).levelBoundary_single k n A

theorem stageBoundary_atom (k : ℤ) (n : ℕ) (A : stageAd d k (n+1)) :
    stageBoundary d k n (stageAtom d k (n+1) A) = ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      stageAtom d k n (projectiveAdRestriction d.matrixAdjointData (semiSimplexFace i) A) := by
  rw [stageAtom,map_sub,stageBoundary_single,stageBoundary_single,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hz : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace i)
      (stageZero d k (n+1)) = stageZero d k n :=
    Subtype.ext (zeroProjectiveAdDataAt_restrict d.matrixAdjointData (canonicalZeroProjectiveChain C)
      k (semiSimplexFace i))
  rw [hz,← smul_sub]
  rfl

theorem stageBoundary_mem (k : ℤ) (n : ℕ) (x : stageAd d k (n+1) →₀ ℚ)
    (hx : x ∈ stageReduced d k (n+1)) :
    stageBoundary d k n x ∈ stageReduced d k n := by
  unfold stageReduced at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,rfl⟩ := hx
    rw [stageBoundary_atom]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem stageRealization_boundary (k : ℤ) (n : ℕ) (j l : ℤ)
    (h : ((n+1:ℕ):ℤ)-k=j) (hl : (n:ℤ)-k=l) (x : stageAd d k (n+1) →₀ ℚ) (hx : x ∈ stageReduced d k (n+1)) :
    stageRealization d k n l hl (stageBoundary d k n x) =
      (canonicalProjectiveStableChains d).d j l (stageRealization d k (n+1) j h x) := by
  unfold stageReduced at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,rfl⟩ := hx
    rw [stageBoundary_atom,stageRealization_atom,map_sum]
    simp only [map_zsmul,stageRealization_atom]
    exact ((canonicalProjectiveStableData d).stableGenerator_boundary_succ k n j l h hl A).symm
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,map_smul,map_smul,map_smul,hx]

theorem stageCycle_iff (k : ℤ) (n : ℕ) (j : ℤ)
    (h : ((n+1:ℕ):ℤ)-k=j) (x : stageAd d k (n+1) →₀ ℚ) (hx : x ∈ stageReduced d k (n+1)) :
    (canonicalProjectiveStableChains d).d j (j-1) (stageRealization d k (n+1) j h x) = 0 ↔
      stageBoundary d k n x = 0 := by
  rw [← stageRealization_boundary d k n j (j-1) h (by omega) x hx]
  constructor
  · intro he
    exact stageRealization_injective d k n (j-1) (by omega) (stageBoundary_mem d k n x hx)
      (Submodule.zero_mem _) (he.trans (map_zero _).symm)
  · intro he
    rw [he,map_zero]

def stageSkeletonChains (k : ℤ) (n r : ℕ) :
    Submodule ℚ (stageAd d k n →₀ ℚ) :=
  Submodule.span ℚ (stageAtom d k n '' {A | adVanishingBelow d r A})

theorem stageSkeletonChains_le (k : ℤ) (n r : ℕ) :
    stageSkeletonChains d k n r ≤ stageReduced d k n :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem stageRealization_lift (k : ℤ) (n r : ℕ) (j : ℤ) (h : (n:ℤ)-k=j)
    (x : (canonicalProjectiveStableChains d).X j) (hx : x ∈ stableChainStageSpan d r j k) :
    ∃ y ∈ stageSkeletonChains d k n r, stageRealization d k n j h y = x := by
  unfold stableChainStageSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,hm,A,hA,rfl⟩ := hx
    have he : m=n := by omega
    subst m
    exact ⟨stageAtom d k n A,Submodule.subset_span ⟨A,hA,rfl⟩,stageRealization_atom d k n j h A⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨a+b,Submodule.add_mem _ ha hb,map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨b,hb,rfl⟩ := hx
    exact ⟨a • b,Submodule.smul_mem _ a hb,map_smul _ _ _⟩

theorem stableCycle_exists_stage (j k₀ : ℤ) (x : (canonicalProjectiveStableChains d).X j)
    (hx : (canonicalProjectiveStableChains d).d j (j-1) x = 0) :
    ∃ k ≥ k₀, ∃ (n r : ℕ) (h : ((n+1:ℕ):ℤ)-k=j), n+3 < 2*r ∧
      ∃ y ∈ stageSkeletonChains d k (n+1) r, stageBoundary d k n y = 0 ∧
        stageRealization d k (n+1) j h y = x := by
  obtain ⟨k,hk,r,hr,hx'⟩ := canonicalStableChain_exists_stage d j (max k₀ (1-j)) x
  let n := (j+k-1).toNat
  have hn : ((n+1:ℕ):ℤ)-k=j := by unfold n; omega
  obtain ⟨y,hy,he⟩ := stageRealization_lift d k (n+1) r j hn x hx'
  refine ⟨k,le_trans (le_max_left _ _) hk,n,r,hn,by omega,y,hy,?_,he⟩
  apply (stageCycle_iff d k n j hn y (stageSkeletonChains_le d k (n+1) r hy)).mp
  rw [he,hx]

end Novikov
