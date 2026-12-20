module

public import Novikov.CoverLocalOrientation
public import Novikov.RelativeSmallChains

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)
    (a : ClassifyingCover f)

def coverBaseLocalOpen (b : Bool) : Set X :=
  if b then (coverSheet f a).source else {classifyingCoverFirst f a}ᶜ

theorem coverBaseLocalOpen_isOpen [T2Space X] (b : Bool) : IsOpen (coverBaseLocalOpen f a b) := by
  cases b
  · exact isClosed_singleton.isOpen_compl
  · exact (coverSheet f a).open_source

theorem coverBaseLocalOpen_cover : (Set.univ : Set X) ⊆ ⋃ b, coverBaseLocalOpen f a b := by
  intro y _
  by_cases h : y=classifyingCoverFirst f a
  · exact Set.mem_iUnion.mpr ⟨true,by rw [h]; exact (classifyingCover_isCoveringMap f).isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
  · exact Set.mem_iUnion.mpr ⟨false,h⟩

abbrev coverLocalOpen (b : Bool) : Set (ClassifyingCover f) :=
  classifyingCoverFirst f ⁻¹' coverBaseLocalOpen f a b

theorem coverLocalOpen_isOpen [T2Space X] (b : Bool) : IsOpen (coverLocalOpen f a b) :=
  (coverBaseLocalOpen_isOpen f a b).preimage (classifyingCoverFirst f).hom.continuous

theorem coverLocalOpen_cover : (Set.univ : Set (ClassifyingCover f)) ⊆ ⋃ b, coverLocalOpen f a b := by
  intro x _
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (coverBaseLocalOpen_cover f a (Set.mem_univ (classifyingCoverFirst f x)))
  exact Set.mem_iUnion.mpr ⟨b,hb⟩

theorem coverSmallHit_inSheet (n : ℕ) (s : coverSimplex f n)
    (hs : IsSmallSingularSimplex (coverLocalOpen f a) n s) (ha : coverSimplexHit f {a} n s) :
    singularSimplexRange X n ((classifyingCoverSingularProjection f).app _ s) ⊆ (coverSheet f a).source := by
  obtain ⟨b,hb⟩ := hs
  obtain ⟨y,hy,hy'⟩ := ha
  have hy'' : y=a := hy'
  subst y
  cases b
  · exact False.elim ((hb hy) rfl)
  · rintro _ ⟨t,rfl⟩
    exact hb ⟨t,rfl⟩

def coverLocalProjectDegree (n : ℕ) (z : freeSimplicialChain (classifyingCoverSingular f) n) :
    relativeSingularDegree (X:=X) {classifyingCoverFirst f a}ᶜ n :=
  relativeSingularProject {classifyingCoverFirst f a}ᶜ n (freeSimplicialMap (classifyingCoverSingularProjection f) n z)

def coverLocalProjectLinear (n : ℕ) :
    freeSimplicialChain (classifyingCoverSingular f) n →ₗ[ℚ]
      relativeSingularDegree (X:=X) {classifyingCoverFirst f a}ᶜ n :=
  (relativeSingularProject {classifyingCoverFirst f a}ᶜ n).comp
    (freeSimplicialMap (classifyingCoverSingularProjection f) n)

theorem coverLocalProjectLinear_single_of_inside (n : ℕ) (s : coverSimplex f n) (r : ℚ)
    (h : (classifyingCoverSingularProjection f).app _ s∈singularInside {classifyingCoverFirst f a}ᶜ n) :
    coverLocalProjectLinear f a n (Finsupp.single s r)=0 := by
  rw [coverLocalProjectLinear,LinearMap.comp_apply,freeSimplicialMap_single,basisProjection_eq_zero_iff]
  exact Finsupp.single_mem_supported ℚ r h

theorem coverLocalProjectLinear_face_of_inside (n : ℕ) (s : coverSimplex f (n+1))
    (hs : IsSmallSingularSimplex (coverLocalOpen f a) (n+1) s)
    (ha : coverSimplexHit f {a} (n+1) s) (i : Fin (n+2)) (r : ℚ)
    (h : ¬ coverSimplexHit f {a} n ((classifyingCoverSingular f).δ i s)) :
    coverLocalProjectLinear f a n (Finsupp.single ((classifyingCoverSingular f).δ i s) r)=0 := by
  apply coverLocalProjectLinear_single_of_inside
  rw [SSet.δ_naturality_apply]
  intro y hy hy'
  have he : y=classifyingCoverFirst f a := hy'
  subst y
  exact h (coverSimplex_hit_face_projection f a n s (coverSmallHit_inSheet f a (n+1) s hs ha) ha i hy)

theorem coverLocalProjectLinear_boundary_single (n : ℕ) (s : coverSimplex f (n+1))
    (hs : IsSmallSingularSimplex (coverLocalOpen f a) (n+1) s)
    (ha : coverSimplexHit f {a} (n+1) s) (r : ℚ) :
    coverLocalProjectLinear f a n
      (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
        (freeSimplicialBoundary (classifyingCoverSingular f) n (Finsupp.single s r))).val =
      coverLocalProjectLinear f a n (freeSimplicialBoundary (classifyingCoverSingular f) n (Finsupp.single s r)) := by
  rw [freeSimplicialBoundary_single,map_sum,map_sum]
  have he (i : Fin (n+2)) :
      coverLocalProjectLinear f a n
        (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
          (Finsupp.single ((classifyingCoverSingular f).δ i s) r)).val =
        coverLocalProjectLinear f a n (Finsupp.single ((classifyingCoverSingular f).δ i s) r) := by
    by_cases h : coverSimplexHit f {a} n ((classifyingCoverSingular f).δ i s)
    · have hf : (Finsupp.single ((classifyingCoverSingular f).δ i s) r :
          freeSimplicialChain (classifyingCoverSingular f) n).filter
          (fun t=>t∉singularInside (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n) =
          Finsupp.single ((classifyingCoverSingular f).δ i s) r := by
        exact Finsupp.filter_single_of_pos _ ((coverSimplexHit_iff f {a} n _).mp h)
      exact congrArg (coverLocalProjectLinear f a n) hf
    · have hf : relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
          (Finsupp.single ((classifyingCoverSingular f).δ i s) r)=0 :=
        (basisProjection_eq_zero_iff _ _).mpr (Finsupp.single_mem_supported ℚ r
          (by by_contra hn; exact h ((coverSimplexHit_iff f {a} n _).mpr hn)))
      rw [hf]
      change coverLocalProjectLinear f a n 0 = _
      rw [map_zero,coverLocalProjectLinear_face_of_inside f a n s hs ha i r h]
  rw [Submodule.coe_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  change coverLocalProjectLinear f a n
      (((-1:ℚ)^i.val • relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
        (Finsupp.single ((classifyingCoverSingular f).δ i s) r)).val) =
    (-1:ℚ)^i.val • coverLocalProjectLinear f a n (Finsupp.single ((classifyingCoverSingular f).δ i s) r)
  rw [show (((-1:ℚ)^i.val • relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
    (Finsupp.single ((classifyingCoverSingular f).δ i s) r)).val) =
      (-1:ℚ)^i.val • (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
        (Finsupp.single ((classifyingCoverSingular f).δ i s) r)).val from rfl, map_smul,he]

theorem coverLocalProjectLinear_boundary (n : ℕ)
    (z : relativeSmallSubmodule (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a) (n+1)) :
    coverLocalProjectLinear f a n (relativeSingularBoundary (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n z.val).val =
      relativeSingularBoundary {classifyingCoverFirst f a}ᶜ n (coverLocalProjectLinear f a (n+1) z.val.val) := by
  change coverLocalProjectLinear f a n (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
    (freeSimplicialBoundary (classifyingCoverSingular f) n z.val.val)).val =
    relativeSingularBoundary {classifyingCoverFirst f a}ᶜ n (relativeSingularProject _
      (n+1) (freeSimplicialMap (classifyingCoverSingularProjection f) (n+1) z.val.val))
  rw [relativeSingularBoundary_project,freeSimplicialMap_boundary]
  change _ = coverLocalProjectLinear f a n (freeSimplicialBoundary (classifyingCoverSingular f) n z.val.val)
  let D : Set (coverSimplex f (n+1)) := {s | IsSmallSingularSimplex (coverLocalOpen f a) (n+1) s ∧
    coverSimplexHit f {a} (n+1) s}
  let c : freeSimplicialChain (classifyingCoverSingular f) (n+1) := z.val.val
  have hc : c∈Finsupp.supported ℚ ℚ D := by
    apply (Finsupp.mem_supported ℚ c).mpr
    intro s hs
    exact ⟨(mem_smallSingularSubmodule _ _ c).mp z.property s hs,
      (coverSimplexHit_iff f {a} (n+1) s).mpr ((Finsupp.mem_supported ℚ c).mp z.val.property hs)⟩
  change coverLocalProjectLinear f a n (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
    (freeSimplicialBoundary (classifyingCoverSingular f) n c)).val =
      coverLocalProjectLinear f a n (freeSimplicialBoundary (classifyingCoverSingular f) n c)
  clear_value c
  clear z
  rw [Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨s,hs,rfl⟩ := ht
    exact coverLocalProjectLinear_boundary_single f a n s hs.1 hs.2 1
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    change coverLocalProjectLinear f a n
      ((relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
        (freeSimplicialBoundary (classifyingCoverSingular f) n x)).val +
       (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
        (freeSimplicialBoundary (classifyingCoverSingular f) n y)).val) = _
    rw [map_add,hx,hy]
  | smul r x _ hx =>
    simp only [map_smul]
    change coverLocalProjectLinear f a n (r • (relativeSingularProject (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n
      (freeSimplicialBoundary (classifyingCoverSingular f) n x)).val) = _
    rw [map_smul,hx]

def coverLocalProjection :
    relativeSmallComplex (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a) ⟶
      relativeSingularComplex (X:=X) {classifyingCoverFirst f a}ᶜ :=
  ChainComplex.ofHom (fun n=>ModuleCat.ofHom ((coverLocalProjectLinear f a n).comp
    ((relativeSingularDegree (X:=classifyingCoverTop f) ({a}:Set _)ᶜ n).subtype.comp
      (relativeSmallSubmodule (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a) n).subtype))) (by
      intro n
      rw [relativeSmallComplex_d,relativeSingularComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (coverLocalProjectLinear_boundary f a n z).symm)

theorem coverCompactRelativeLift_small (n : ℕ) (z : smallSingularSubmodule (coverBaseLocalOpen f a) n) :
    coverCompactRelativeLift f ({a}:Set _) isCompact_singleton n z.val∈
      relativeSmallSubmodule (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a) n := by
  change (coverCompactRelativeLift f ({a}:Set _) isCompact_singleton n z.val).val∈smallSingularSubmodule (coverLocalOpen f a) n
  rw [coverCompactRelativeLift_val,mem_smallSingularSubmodule]
  intro s hs
  rw [Finsupp.mem_support_iff,coverCompactLift_coeff] at hs
  by_cases h : coverSimplexHit f {a} n s
  · rw [ite_eq_left h] at hs
    obtain ⟨b,hb⟩ := (mem_smallSingularSubmodule _ _ z.val).mp z.property _
      (Finsupp.mem_support_iff.mpr hs)
    refine ⟨b,?_⟩
    rintro y ⟨t,rfl⟩
    exact hb ⟨t,rfl⟩
  · rw [ite_eq_right h] at hs
    exact False.elim (hs rfl)

def coverLocalLiftDegree (n : ℕ) : smallSingularSubmodule (coverBaseLocalOpen f a) n →ₗ[ℚ]
    relativeSmallSubmodule (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a) n :=
  ((coverCompactRelativeLift f ({a}:Set _) isCompact_singleton n).comp
    (smallSingularSubmodule (coverBaseLocalOpen f a) n).subtype).codRestrict _
      (coverCompactRelativeLift_small f a n)

def coverLocalLift : smallSingularComplex (coverBaseLocalOpen f a) ⟶
    relativeSmallComplex (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a) :=
  ChainComplex.ofHom (fun n=>ModuleCat.ofHom (coverLocalLiftDegree f a n)) (by
    intro n
    rw [smallSingularComplex_d,relativeSmallComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact coverCompactRelativeLift_boundary f {a} isCompact_singleton n c.val)

theorem coverLocalLift_inclusion : coverLocalLift f a ≫ relativeSmallInclusion (X:=classifyingCoverTop f)
    ({a}:Set _)ᶜ (coverLocalOpen f a) =
      smallSingularInclusion (coverBaseLocalOpen f a) ≫ coverCompactRelativeChainMap f {a} isCompact_singleton := by
  apply HomologicalComplex.Hom.ext
  funext n
  rfl

theorem coverBaseLocalHit_projection (n : ℕ) (s : coverSimplex f n)
    (hs : coverSimplexHit f {a} n s) :
    classifyingCoverFirst f a ∈ singularSimplexRange X n ((classifyingCoverSingularProjection f).app _ s) := by
  obtain ⟨y,⟨t,ht⟩,hy⟩ := hs
  have hy' : y=a := hy
  refine ⟨t,?_⟩
  change classifyingCoverFirst f (((classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌)) s t) =
    classifyingCoverFirst f a
  rw [ht,hy']

theorem coverLocalLiftSingle_project (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌)
    (hx : IsSmallSingularSimplex (coverBaseLocalOpen f a) n x) :
    coverLocalProjectLinear f a n (coverCompactLiftSingle f ({a}:Set _) isCompact_singleton n x) =
      relativeSingularProject (X:=X) {classifyingCoverFirst f a}ᶜ n (Finsupp.single x 1) := by
  by_cases ha : classifyingCoverFirst f a∈singularSimplexRange X n x
  · have hs : singularSimplexRange X n x ⊆ (coverSheet f a).source := by
      obtain ⟨b,hb⟩ := hx
      cases b
      · exact False.elim ((hb ha) rfl)
      · exact hb
    let y := coverBaseSimplexLiftLocal f a n x hs
    have hy : (classifyingCoverSingularProjection f).app _ y=x := coverBaseSimplexLiftLocal_projection f a n x hs
    obtain ⟨g,hg⟩ := coverLiftTranslate_exists f n y
    rw [hy] at hg
    have hhit : coverSimplexHit f {a} n y := coverBaseSimplexLiftLocal_hit f a n x hs ha
    have he : coverLiftTranslate_hit_finset f ({a}:Set _) isCompact_singleton n x={g} := by
      ext k
      rw [coverLiftTranslate_hit_mem,Finset.mem_singleton]
      constructor
      · intro hk
        have h := coverBaseSimplexLiftLocal_unique f a n (coverLiftTranslate f n x k)
          (by rw [coverLiftTranslate_projection]; exact hs) hk
        have h' : y=coverLiftTranslate f n x k := by
          unfold y
          simpa only [coverLiftTranslate_projection] using h
        exact coverLiftTranslate_injective f n x (h'.symm.trans hg.symm)
      · rintro rfl
        rw [hg]
        exact hhit
    rw [coverCompactLiftSingle,he,Finset.sum_singleton,coverLocalProjectLinear,LinearMap.comp_apply,freeSimplicialMap_single,
      coverLiftTranslate_projection]
  · have he : coverLiftTranslate_hit_finset f ({a}:Set _) isCompact_singleton n x=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      apply ha
      have h := coverBaseLocalHit_projection f a n (coverLiftTranslate f n x g)
        ((coverLiftTranslate_hit_mem f {a} isCompact_singleton n x g).mp hg)
      rw [coverLiftTranslate_projection] at h
      exact h
    rw [coverCompactLiftSingle,he,Finset.sum_empty,map_zero]
    symm
    apply (basisProjection_eq_zero_iff _ _).mpr
    apply Finsupp.single_mem_supported
    intro y hy hy'
    exact ha (hy' ▸ hy)

theorem coverLocalLift_project (n : ℕ) (z : smallSingularSubmodule (coverBaseLocalOpen f a) n) :
    coverLocalProjectLinear f a n (coverCompactRelativeLift f ({a}:Set _) isCompact_singleton n z.val).val =
      relativeSingularProject (X:=X) {classifyingCoverFirst f a}ᶜ n z.val := by
  rw [coverCompactRelativeLift_val]
  let c : freeSimplicialChain (TopCat.toSSet.obj X) n := z.val
  have hc : c∈Finsupp.supported ℚ ℚ {s | IsSmallSingularSimplex (coverBaseLocalOpen f a) n s} := z.property
  change coverLocalProjectLinear f a n (coverCompactLift f ({a}:Set _) isCompact_singleton n c) =
    relativeSingularProject (X:=X) {classifyingCoverFirst f a}ᶜ n c
  clear_value c
  clear z
  rw [Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨x,hx,rfl⟩ := hs
    simp only [coverCompactLift,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,one_smul]
    exact coverLocalLiftSingle_project f a n x hx
  | zero => simp
  | add x y _ _ hx hy => simp [map_add,hx,hy]
  | smul r x _ hx => simp [map_smul,hx]

theorem coverLocalLift_projection :
    coverLocalLift f a ≫ coverLocalProjection f a =
      smallSingularInclusion (coverBaseLocalOpen f a) ≫ relativeSingularComplexProjection {classifyingCoverFirst f a}ᶜ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact coverLocalLift_project f a n z

end Novikov
