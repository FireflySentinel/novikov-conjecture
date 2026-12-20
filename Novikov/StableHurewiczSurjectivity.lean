module

public import Novikov.StableHurewiczCycles
public import Novikov.ProjectiveAdHornFilling
public import Novikov.ProjectiveAdKanFilling

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex
open scoped Classical Simplicial TensorProduct

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary) (j : ℤ)

def stableCycleClassMap :
    LinearMap.ker ((canonicalProjectiveStableData d).stableVertexShortComplex j).g.hom →ₗ[ℚ]
      (canonicalProjectiveStableChains d).homology (-j) :=
  let P := canonicalProjectiveStableData d
  let S := P.stableVertexShortComplex j
  (P.stableVertexDegreeHomologyIso j).inv.hom.comp (S.homologyπ.hom.comp S.moduleCatCyclesIso.inv.hom)

theorem stageSphereChains_hurewicz_range (k : ℤ) (n : ℕ) (h : (n:ℤ)-k = -j)
    (y : stageAd d k n →₀ ℚ) (hy : y ∈ stageSkeletonChains d k n n) :
    let S := (canonicalProjectiveStableData d).stableVertexShortComplex j
    ∃ x : LinearMap.ker S.g.hom, x.val = stageRealization d k n (-j) h y ∧
      stableCycleClassMap d j x ∈ LinearMap.range (canonicalStableRationalHurewicz d H J j) := by
  let P := canonicalProjectiveStableData d
  let S := P.stableVertexShortComplex j
  let Z := LinearMap.ker S.g.hom
  let R := LinearMap.range (canonicalStableRationalHurewicz d H J j)
  let W := R.comap (stableCycleClassMap d j)
  let f : W →ₗ[ℚ] S.X₂ := Z.subtype.comp W.subtype
  let g := stageRealization d k n (-j) h
  have hsub : stageSkeletonChains d k n n ≤ (LinearMap.range f).comap g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,hA,rfl⟩
    have hB : projectiveSphericalSimplexAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
        (canonicalZeroProjectiveChain_isZero C) k n A := by
      cases n with
      | zero => exact True.intro
      | succ m => exact fun i => hA ⦋m⦌ₛ (semiSimplexFace i) (Nat.lt_succ_self m)
    obtain ⟨hc,hr⟩ := canonicalStableRationalHurewicz_spherical d H J n k j h A hB
    let z : Z := ⟨P.stableGenerator k n (-j) h A, hc⟩
    have hz : z ∈ W := hr
    change g (stageAtom d k n A) ∈ LinearMap.range f
    refine ⟨⟨z,hz⟩,?_⟩
    exact (stageRealization_atom d k n (-j) h A).symm
  obtain ⟨x,hx⟩ := hsub hy
  exact ⟨x.val,hx,x.property⟩

theorem stableHurewicz_surjective_of_stageSphere_reduction
    (hspheres : ∀ (k : ℤ) (n r : ℕ), ((n+1:ℕ):ℤ)-k = -j → n+3 < 2*r →
      ∀ y ∈ stageSkeletonChains d k (n+1) r, stageBoundary d k n y = 0 →
        ∃ a ∈ stageSkeletonChains d k (n+1) (n+1),
          ∃ b ∈ stageReduced d k (n+2), stageBoundary d k (n+1) b = y-a) :
    Function.Surjective (canonicalStableRationalHurewicz d H J j) := by
  let P := canonicalProjectiveStableData d
  let S := P.stableVertexShortComplex j
  let e := P.stableVertexDegreeHomologyIso j
  intro u
  obtain ⟨x,hx,hux⟩ := ShortComplex.cycleClass_surjective S (e.hom u)
  obtain ⟨k,_,n,r,hn,hr,y,hy,hdy,hey⟩ := stableCycle_exists_stage d (-j) 0 x hx
  obtain ⟨a,ha,b,hb,hd⟩ := hspheres k n r hn hr y hy hdy
  obtain ⟨z,hz,hm⟩ := stageSphereChains_hurewicz_range d H J j k (n+1) hn a ha
  obtain ⟨v,hv⟩ := hm
  refine ⟨v,hv.trans ?_⟩
  have heq : ShortComplex.cycleClass S z.val z.property = ShortComplex.cycleClass S x hx := by
    apply (ShortComplex.cycleClass_eq_iff S _ _ _ _).mpr
    let b' := stageRealization d k (n+2) (1-j) (by omega) b
    refine ⟨-b',?_⟩
    have hbound := stageRealization_boundary d k (n+1) (1-j) (-j) (by omega) hn b hb
    change stageRealization d k (n+1) (-j) hn (stageBoundary d k (n+1) b) = S.f b' at hbound
    rw [hd,map_sub,hey,← hz] at hbound
    change S.f (-b') = z.val - x
    rw [map_neg,← hbound,neg_sub]
  change e.inv (ShortComplex.cycleClass S z.val z.property) = u
  rw [heq,hux]
  exact ConcreteCategory.congr_hom e.hom_inv_id u

theorem stableHurewicz_surjective :
    Function.Surjective (canonicalStableRationalHurewicz d H J j) :=
  stableHurewicz_surjective_of_stageSphere_reduction d H J j
    (fun k n r _ hr y hy hdy =>
      stageSkeleton_cycle_reduce d k (stageKan d k) n r hr y hy hdy)

end Novikov
