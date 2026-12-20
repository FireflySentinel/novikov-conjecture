module

public import Novikov.GrassmannSpanning
public import Novikov.GaussMapSignature
public import Novikov.ProjectiveProductNumbers

@[expose] public section

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Novikov

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

def planeShift (q k : ℕ) : ∀ n : ℕ, C(OrientedPlane q k,OrientedPlane (q+n) k)
  | 0 => ContinuousMap.id _
  | n+1 => planeInclusion.comp (planeShift q k n)

theorem planeTangentClass_shift {q k d j : ℕ} (hq : q = k+d) {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) (n : ℕ) (hq' : q+n = k+(d+n)) :
    rationalCohomologyMap (TopCat.ofHom (planeShift q k n)) j (planeTangentClass hq' c)=
      planeTangentClass hq c := by
  induction n with
  | zero =>
    have h : (TopCat.ofHom (planeShift q k 0) :
        TopCat.of (OrientedPlane q k) ⟶ TopCat.of (OrientedPlane q k))=𝟙 _ := rfl
    refine LinearMap.ext fun z => ?_
    change planeTangentClass hq' c (rationalHomologyMap (TopCat.ofHom (planeShift q k 0)) j z)=_
    rw [h,rationalHomologyMap_id]
    rfl
  | succ n ih =>
    have h₀ : q+n = k+(d+n) := by omega
    have h := planeTangentClass_inclusion h₀ hc (show q+n+1 = k+(d+n+1) by omega)
    refine Eq.trans ?_ (ih h₀)
    exact (rationalCohomologyMap_map (TopCat.ofHom (planeShift q k n))
      (TopCat.ofHom planeInclusion) j _).symm.trans (congrArg _ h)

theorem rationalHomology_subsingleton_of_isEmpty (X : TopCat.{0}) [IsEmpty X] (n : ℕ) :
    Subsingleton (rationalHomology X n) := by
  have : IsEmpty ((TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))) :=
    ⟨fun s => IsEmpty.false (X.toSSetObjEquiv _ s (Classical.arbitrary _))⟩
  have h : Subsingleton ((freeSimplicialComplex (TopCat.toSSet.obj X)).X n) :=
    inferInstanceAs (Subsingleton ((TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n)) →₀ ℚ))
  have : Subsingleton ((freeSimplicialComplex (TopCat.toSSet.obj X)).homology n) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) n a
    obtain ⟨y,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) n b
    exact congrArg _ (Subtype.ext (h.elim _ _))
  exact (freeSingularHomologyIso X n).symm.toLinearEquiv.toEquiv.subsingleton

theorem exists_gaussSpanning (i : ℕ) :
    ∃ N : Nat.Partition i → ClosedOrientedManifold.{0} (4*i),
      (∀ I, IsSmoothAtlas (N I)) ∧ (∀ I, Nonempty (N I).space) ∧
      (∀ I, ∀ L : rationalCohomology (N I).space (4*i),
        IsSmoothHirzebruchLClass (N I) i L → L (N I).rationalFundamentalClass=1) ∧
      (∀ I, ordinarySignature (N I)=1) ∧
      ∃ k₀, ∀ k, k₀ ≤ k →
        (∀ I, Nonempty (TubularEmbedding (N I).space (4*i) (4*i+k))) ∧
        ∀ (T : ∀ I, TubularEmbedding (N I).space (4*i) (4*i+k))
          (γ : ∀ I, C((N I).space,OrientedPlane (4*i+k) k)),
          (∀ I x, (γ I x).projection=(T I).normalProjection ((T I).embed x)) →
          ∀ n, 0 < n → Submodule.span ℚ (range fun I =>
            rationalHomologyMap (TopCat.ofHom ((planeShift (4*i+k) k n).comp (γ I))) (4*i)
              (N I).rationalFundamentalClass)=⊤ := by
  obtain ⟨N,hN,hnum,hL,hs⟩ := exists_projectiveDetectingManifolds i
  have hne (I : Nat.Partition i) : Nonempty (N I).space := by
    by_contra h
    have : IsEmpty (N I).space := not_nonempty_iff.mp h
    have := rationalHomology_subsingleton_of_isEmpty (N I).space (4*i)
    obtain ⟨L,hL',-⟩ := isSmoothHirzebruchLClass_existsUnique (N I) (hN I) i
    have h₁ := hL I L hL'
    rw [Subsingleton.elim (N I).rationalFundamentalClass 0,map_zero] at h₁
    exact zero_ne_one h₁
  have htub (I : Nat.Partition i) : ∃ m : ℕ, ∀ M, m ≤ M → Nonempty (TubularEmbedding (N I).space (4*i) M) := by
    have := (N I).hausdorff
    have := (N I).compact
    have := hne I
    have : IsManifold 𝓘(ℝ, Fin (4*i) → ℝ) ∞ (N I).space := hN I
    exact exists_tubularEmbedding_forall (N I).space
  choose m hm using htub
  refine ⟨N,hN,hne,hL,hs,max (4*i+1) (Finset.univ.sup m),fun k hk => ?_⟩
  have hk₁ : 4*i < k := by omega
  have hk₂ (I : Nat.Partition i) : m I ≤ 4*i+k :=
    ((Finset.le_sup (Finset.mem_univ I)).trans (le_max_right _ _)).trans (hk.trans (by omega))
  refine ⟨fun I => hm I _ (hk₂ I),fun T γ hγ n hn => ?_⟩
  have hq : 4*i+k = k+4*i := by omega
  have hq' : 4*i+k+n = k+(4*i+n) := by omega
  choose c hc hc' using fun j : Fin i => exists_linearNormalizedPontryagin j.val
  refine span_gaussClasses_smooth hq' i c
    (planeTangentClass_generates hq' i hk₁ (by omega) c hc hc') N hN
    (fun I => TopCat.ofHom ((planeShift (4*i+k) k n).comp (γ I))) (fun I j => ?_) (fun P hP h => hnum P hP h)
  have e : rationalCohomologyMap (TopCat.ofHom ((planeShift (4*i+k) k n).comp (γ I))) (4*(j.val+1))
      (planeTangentClass hq' (c j))=
      rationalCohomologyMap (TopCat.ofHom (γ I)) (4*(j.val+1)) (planeTangentClass hq (c j)) :=
    (rationalCohomologyMap_map (TopCat.ofHom (γ I)) (TopCat.ofHom (planeShift (4*i+k) k n)) _ _).symm.trans
      (congrArg _ (planeTangentClass_shift hq (hc j) n hq'))
  rw [e]
  obtain ⟨a,ha⟩ : ∃ a, 4*i=a+1 := ⟨4*i-1,by have := j.isLt; omega⟩
  have key : ∀ (b : ℕ) (e : b=a+1) (M : ClosedOrientedManifold.{0} b), IsSmoothAtlas M →
      ∀ (T : TubularEmbedding M.space b (b+k)) (γ : C(M.space,OrientedPlane (b+k) k)),
        (∀ x, (γ x).projection=T.normalProjection (T.embed x)) → ∀ (h : b+k = k+b),
          IsSmoothRationalPontryagin M j.val
            (rationalCohomologyMap (TopCat.ofHom γ) (4*(j.val+1)) (planeTangentClass h (c j))) := by
    intro b e M hM T γ hγ h
    subst e
    have : IsManifold 𝓘(ℝ, Fin (a+1) → ℝ) ∞ M.space := hM
    exact isSmoothRationalPontryagin_gaussMap M T γ hγ h j.val (hc j) (hc' j)
  exact key (4*i) ha (N I) (hN I) (T I) (γ I) (hγ I) hq

end Novikov
