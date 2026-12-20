module

public import Novikov.CoverCompactAction

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

abbrev coverSimplex (n : ℕ) := classifyingCoverSingular f _⦋n⦌

def coverSimplexHit (K : Set (ClassifyingCover f)) (n : ℕ) (s : coverSimplex f n) : Prop :=
  (singularSimplexRange (classifyingCoverTop f) n s ∩ K).Nonempty

theorem coverSimplexHit_iff (K : Set (ClassifyingCover f)) (n : ℕ) (s : coverSimplex f n) :
    coverSimplexHit f K n s ↔ s∉singularInside (X:=classifyingCoverTop f) Kᶜ n := by
  change (singularSimplexRange _ n s ∩ K).Nonempty ↔ ¬ singularSimplexRange _ n s ⊆ Kᶜ
  constructor
  · rintro ⟨x,hx,hk⟩ h
    exact (h hx) hk
  · intro h
    by_contra hn
    apply h
    intro x hx hk
    exact hn ⟨x,hx,hk⟩

theorem coverSimplexHit_face (K : Set (ClassifyingCover f)) (n : ℕ) (s : coverSimplex f (n+1)) (i : Fin (n+2))
    (h : coverSimplexHit f K n ((classifyingCoverSingular f).δ i s)) : coverSimplexHit f K (n+1) s :=
  h.mono (Set.inter_subset_inter_left _ (singularSimplex_face_range_subset _ n s i))

def coverSection (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) := orbitSection (classifyingCoverSingularFreeOrbit f) n x

def coverLiftTranslate (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) (g : G) : coverSimplex f n :=
  @SMul.smul G _ ((classifyingCoverSingularAction f).action n).toSMul g (coverSection f n x)

theorem coverLiftTranslate_projection (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) (g : G) :
    (classifyingCoverSingularProjection f).app _ (coverLiftTranslate f n x g)=x := by
  rw [coverLiftTranslate,(classifyingCoverSingularFreeOrbit f).equivariant,coverSection,orbitSection_apply]

theorem coverLiftTranslate_injective (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    Function.Injective (coverLiftTranslate f n x) :=
  (classifyingCoverSingularFreeOrbit f).free n _

theorem coverLiftTranslate_exists (n : ℕ) (s : coverSimplex f n) :
    ∃ g, coverLiftTranslate f n ((classifyingCoverSingularProjection f).app _ s) g=s := by
  exact (classifyingCoverSingularFreeOrbit f).orbit n s (coverSection f n ((classifyingCoverSingularProjection f).app _ s))
    (orbitSection_apply (classifyingCoverSingularFreeOrbit f) n _).symm

variable (K : Set (ClassifyingCover f)) (hK : IsCompact K)

include hK in
theorem coverLiftTranslate_hit_finite (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    (Set.ofPred (fun g : G=>coverSimplexHit f K n (coverLiftTranslate f n x g))).Finite := by
  let L := singularSimplexRange (classifyingCoverTop f) n (coverSection f n x)
  have hL : IsCompact L := isCompact_range (((classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌))
    (coverSection f n x)).continuous
  apply (classifyingCoverTranslate_inter_finite f L K hL hK).subset
  intro g hg
  change (singularSimplexRange _ n (coverLiftTranslate f n x g) ∩ K).Nonempty at hg
  rw [coverLiftTranslate,classifyingCoverSimplexTranslate_range] at hg
  obtain ⟨_,⟨s,hs,rfl⟩,hy⟩ := hg
  exact ⟨s,hs,hy⟩

def coverLiftTranslate_hit_finset (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) : Finset G :=
  (coverLiftTranslate_hit_finite f K hK n x).toFinset

@[simp] theorem coverLiftTranslate_hit_mem (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) (g : G) :
    g∈coverLiftTranslate_hit_finset f K hK n x ↔ coverSimplexHit f K n (coverLiftTranslate f n x g) :=
  Set.Finite.mem_toFinset _

def coverCompactLiftSingle (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    freeSimplicialChain (classifyingCoverSingular f) n :=
  ∑ g ∈ coverLiftTranslate_hit_finset f K hK n x, Finsupp.single (coverLiftTranslate f n x g) 1

def coverCompactLift (n : ℕ) : freeSimplicialChain (TopCat.toSSet.obj X) n →ₗ[ℚ]
    freeSimplicialChain (classifyingCoverSingular f) n :=
  Finsupp.lsum (R:=ℚ) ℚ (fun x=>LinearMap.toSpanSingleton ℚ _ (coverCompactLiftSingle f K hK n x))

theorem coverCompactLiftSingle_coeff (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n⦌) (s : coverSimplex f n) :
    coverCompactLiftSingle f K hK n x s =
      if (classifyingCoverSingularProjection f).app _ s=x ∧ coverSimplexHit f K n s then 1 else 0 := by
  unfold coverCompactLiftSingle
  rw [Finset.sum_apply']
  by_cases h : (classifyingCoverSingularProjection f).app _ s=x ∧ coverSimplexHit f K n s
  · rw [ite_eq_left h]
    obtain ⟨g,hg⟩ := coverLiftTranslate_exists f n s
    rw [h.1] at hg
    rw [Finset.sum_eq_single g]
    · rw [hg,Finsupp.single_eq_same]
    · intro j hj hne
      apply Finsupp.single_eq_of_ne
      intro he
      exact hne (coverLiftTranslate_injective f n x (he.symm.trans hg.symm))
    · intro hm
      exact False.elim (hm ((coverLiftTranslate_hit_mem f K hK n x g).mpr (hg.symm ▸ h.2)))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro g hg
    apply Finsupp.single_eq_of_ne
    intro he
    apply h
    rw [he]
    exact ⟨coverLiftTranslate_projection f n x g,(coverLiftTranslate_hit_mem f K hK n x g).mp hg⟩

theorem coverCompactLift_coeff (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) (s : coverSimplex f n) :
    coverCompactLift f K hK n c s =
      if coverSimplexHit f K n s then c ((classifyingCoverSingularProjection f).app _ s) else 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => by_cases h : coverSimplexHit f K n s <;> simp [map_add,Finsupp.add_apply,h,hx,hy]
  | single x a =>
    simp only [coverCompactLift,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,Finsupp.smul_apply,
      smul_eq_mul,coverCompactLiftSingle_coeff,Finsupp.single_apply]
    by_cases h : coverSimplexHit f K n s
    · by_cases he : (classifyingCoverSingularProjection f).app _ s=x
      · simp [h,he]
      · simp [h,he,Ne.symm he]
    · simp [h]

def coverCompactRelativeLift (n : ℕ) : freeSimplicialChain (TopCat.toSSet.obj X) n →ₗ[ℚ]
    relativeSingularDegree (X:=classifyingCoverTop f) Kᶜ n :=
  (relativeSingularProject (X:=classifyingCoverTop f) Kᶜ n).comp (coverCompactLift f K hK n)

theorem coverCompactRelativeLift_val (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    (coverCompactRelativeLift f K hK n c).val=coverCompactLift f K hK n c := by
  ext s
  rw [coverCompactRelativeLift,LinearMap.comp_apply,basisProjection_apply]
  rw [coverCompactLift_coeff]
  by_cases h : coverSimplexHit f K n s
  · rw [ite_eq_left h]
    have hf : (coverCompactLift f K hK n c).filter (fun t=>t∉singularInside (X:=classifyingCoverTop f) Kᶜ n) s =
        coverCompactLift f K hK n c s :=
      Finsupp.filter_apply_pos _ _ ((coverSimplexHit_iff f K n s).mp h)
    rw [hf,coverCompactLift_coeff,ite_eq_left h]
  · rw [ite_eq_right h]
    apply Finsupp.filter_apply_neg
    intro hs
    exact h ((coverSimplexHit_iff f K n s).mpr hs)

theorem coverCompactLiftSingle_face_sum (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n+1⦌)
    (s : coverSimplex f n) (hs : coverSimplexHit f K n s) (i : Fin (n+2)) :
    ∑ g ∈ coverLiftTranslate_hit_finset f K hK (n+1) x,
      Finsupp.single ((classifyingCoverSingular f).δ i (coverLiftTranslate f (n+1) x g)) (1:ℚ) s =
      if (TopCat.toSSet.obj X).δ i x = (classifyingCoverSingularProjection f).app _ s then 1 else 0 := by
  let P := classifyingCoverSingularFreeOrbit f
  by_cases h : (TopCat.toSSet.obj X).δ i x = (classifyingCoverSingularProjection f).app _ s
  · rw [ite_eq_left h]
    have hπ : (classifyingCoverSingularProjection f).app _
        ((classifyingCoverSingular f).δ i (coverSection f (n+1) x)) =
        (classifyingCoverSingularProjection f).app _ s := by
      rw [SSet.δ_naturality_apply,coverSection,orbitSection_apply,h]
    obtain ⟨g,hg⟩ := P.orbit n s ((classifyingCoverSingular f).δ i (coverSection f (n+1) x)) hπ.symm
    have he : (classifyingCoverSingular f).δ i (coverLiftTranslate f (n+1) x g)=s := by
      rw [coverLiftTranslate,← (classifyingCoverSingularAction f).faceEquivariant]
      exact hg
    have hhit : g∈coverLiftTranslate_hit_finset f K hK (n+1) x :=
      (coverLiftTranslate_hit_mem f K hK (n+1) x g).mpr (coverSimplexHit_face f K n _ i (he.symm ▸ hs))
    rw [Finset.sum_eq_single g]
    · rw [he,Finsupp.single_eq_same]
    · intro h hh hne
      apply Finsupp.single_eq_of_ne
      intro hj
      apply hne
      have e : (classifyingCoverSingular f).δ i (coverLiftTranslate f (n+1) x h) =
          (classifyingCoverSingular f).δ i (coverLiftTranslate f (n+1) x g) := hj.symm.trans he.symm
      rw [coverLiftTranslate,coverLiftTranslate,← (classifyingCoverSingularAction f).faceEquivariant,
        ← (classifyingCoverSingularAction f).faceEquivariant] at e
      exact P.free n _ h g e
    · intro hm
      exact False.elim (hm hhit)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro g _
    apply Finsupp.single_eq_of_ne
    intro he
    apply h
    rw [he,SSet.δ_naturality_apply,coverLiftTranslate_projection]

theorem coverCompactLift_boundary_coeff (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1))
    (s : coverSimplex f n) (hs : coverSimplexHit f K n s) :
    freeSimplicialBoundary (classifyingCoverSingular f) n (coverCompactLift f K hK (n+1) c) s =
      freeSimplicialBoundary (TopCat.toSSet.obj X) n c ((classifyingCoverSingularProjection f).app _ s) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,Finsupp.add_apply,hx,hy]
  | single x a =>
    simp only [coverCompactLift,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,map_smul,Finsupp.smul_apply,
      smul_eq_mul,coverCompactLiftSingle,map_sum,freeSimplicialBoundary_single,Finset.sum_apply']
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,coverCompactLiftSingle_face_sum f K hK n x s hs i,Finsupp.single_apply]
    by_cases he : (TopCat.toSSet.obj X).δ i x = (classifyingCoverSingularProjection f).app _ s <;> simp [he,mul_comm]

theorem coverCompactRelativeLift_boundary (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) :
    relativeSingularBoundary (X:=classifyingCoverTop f) Kᶜ n (coverCompactRelativeLift f K hK (n+1) c)=
      coverCompactRelativeLift f K hK n (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) := by
  apply Subtype.ext
  ext s
  change (basisProjection (singularInside (X:=classifyingCoverTop f) Kᶜ n)
    (freeSimplicialBoundary (classifyingCoverSingular f) n (coverCompactRelativeLift f K hK (n+1) c).val)).val s = _
  rw [coverCompactRelativeLift_val,basisProjection_apply,coverCompactRelativeLift_val,coverCompactLift_coeff]
  by_cases h : coverSimplexHit f K n s
  · rw [ite_eq_left h]
    calc
      _ = freeSimplicialBoundary (classifyingCoverSingular f) n (coverCompactLift f K hK (n+1) c) s :=
        Finsupp.filter_apply_pos _ _ ((coverSimplexHit_iff f K n s).mp h)
      _ = _ := coverCompactLift_boundary_coeff f K hK n c s h
  · rw [ite_eq_right h]
    apply Finsupp.filter_apply_neg
    intro hh
    exact h ((coverSimplexHit_iff f K n s).mpr hh)

def coverCompactRelativeChainMap : freeSimplicialComplex (TopCat.toSSet.obj X) ⟶ relativeSingularComplex (X:=classifyingCoverTop f) Kᶜ :=
  ChainComplex.ofHom (fun n=>ModuleCat.ofHom (coverCompactRelativeLift f K hK n)) (by
    intro n
    rw [freeSimplicialComplex_d,relativeSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact coverCompactRelativeLift_boundary f K hK n c)

end Novikov
