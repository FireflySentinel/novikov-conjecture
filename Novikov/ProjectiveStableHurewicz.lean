module

public import Novikov.StableSemiSimplicialChainMap
public import Novikov.ProjectiveCobordismExplicitZero
public import Novikov.ModuleShortComplexHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents CategoryTheory.Preadditive
open Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u v

namespace RationalStableSemiSimplicialData

variable (P : RationalStableSemiSimplicialData.{u})

def stableGenerator (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋m⦌ₛ)) : P.stableChains.X j :=
  (P.relationSubmodule j).mkQ (P.rawGenerator k m j h x)

theorem stableGenerator_zero (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋m⦌ₛ)) (hx : P.isBase k m x) :
    P.stableGenerator k m j h x = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (Or.inl (Or.inl ⟨k,m,x,h,hx,rfl⟩))

theorem stableGenerator_suspension (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋m⦌ₛ)) (y : (P.level (k+1)).obj (op ⦋m+1⦌ₛ))
    (hxy : P.isSuspension k m x y) :
    P.stableGenerator (k+1) (m+1) j (by omega) y = P.stableGenerator k m j h x := by
  change (P.relationSubmodule j).mkQ (P.rawGenerator (k+1) (m+1) j (by omega) y) =
    (P.relationSubmodule j).mkQ (P.rawGenerator k m j h x)
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (Or.inl (Or.inr ⟨k,m,x,y,h,hxy,rfl⟩))

theorem rawGenerator_boundary_vertex (k j l : ℤ) (h : (0:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋0⦌ₛ)) :
    P.rawChains.d j l (P.rawGenerator k 0 j h x) = 0 := by
  have hz := (P.levelChains k).extend_d_from_eq_zero (stableLevelEmbedding k)
    j l 0 h (by simp [ComplexShape.down_Rel])
  have hc := ConcreteCategory.congr_hom ((Sigma.ι P.shiftedLevelChains k).comm j l)
    (((P.levelChains k).extendXIso (stableLevelEmbedding k) h).inv (Finsupp.single x (1:ℚ)))
  change P.rawChains.d j l (P.rawGenerator k 0 j h x) =
    (Sigma.ι P.shiftedLevelChains k).f l ((P.shiftedLevelChains k).d j l _) at hc
  rw [hc]
  change (Sigma.ι P.shiftedLevelChains k).f l (((P.levelChains k).extend (stableLevelEmbedding k)).d j l _) = 0
  rw [hz]
  simp

theorem stableGenerator_boundary_vertex (k j : ℤ) (h : (0:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋0⦌ₛ)) :
    P.stableChains.d j (j-1) (P.stableGenerator k 0 j h x) = 0 := by
  change (P.relationSubmodule (j-1)).mkQ (P.rawChains.d j (j-1) (P.rawGenerator k 0 j h x)) = 0
  rw [P.rawGenerator_boundary_vertex k j (j-1) h x,map_zero]

theorem levelBoundary_single (k : ℤ) (m : ℕ) (x : (P.level k).obj (op ⦋m+1⦌ₛ)) :
    (P.levelChains k).d (m+1) m (Finsupp.single x (1:ℚ)) =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val •
        Finsupp.single ((P.level k).map (semiSimplexFace i).op x) (1:ℚ) := by
  let a := Finsupp.single x (1:ℚ)
  let S := P.levelChains k
  let F := (P.level k).obj (op ⦋m+1⦌ₛ) →₀ ℚ
  let G := (P.level k).obj (op ⦋m⦌ₛ) →₀ ℚ
  let δ (i : Fin (m+2)) : F →ₗ[ℚ] G :=
    ((stableRationalFree.{u}).map ((P.level k).map (semiSimplexFace i).op)).hom
  have hd : S.d (m+1) m =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val • ((P.level k) ⋙ stableRationalFree.{u}).map (semiSimplexFace i).op := by
    simp [S,levelChains,semiSimplicialModuleChains,semiSimplicialD]
  have hda : S.d (m+1) m a =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val •
        Finsupp.single ((P.level k).map (semiSimplexFace i).op x) (1:ℚ) := by
    rw [hd]
    change (∑ i : Fin (m+2), ((-1:ℤ)^i.val •
      ((P.level k) ⋙ stableRationalFree.{u}).map (semiSimplexFace i).op)).hom a = _
    rw [ModuleCat.hom_sum]
    change (∑ i : Fin (m+2), (-1:ℤ)^i.val • δ i) a = _
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (-1:ℤ)^i.val • δ i a = _
    exact congrArg (fun b : G => (-1:ℤ)^i.val • b)
      (stableRationalFree_map_single ((P.level k).map (semiSimplexFace i).op) x 1)
  exact hda

theorem rawGenerator_boundary_succ (k : ℤ) (m : ℕ) (j l : ℤ)
    (h : ((m+1:ℕ):ℤ)-k=j) (h' : (m:ℤ)-k=l)
    (x : (P.level k).obj (op ⦋m+1⦌ₛ)) :
    P.rawChains.d j l (P.rawGenerator k (m+1) j h x) =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val •
        P.rawGenerator k m l h' ((P.level k).map (semiSimplexFace i).op x) := by
  let e := stableLevelEmbedding k
  let a := Finsupp.single x (1:ℚ)
  have hc := ConcreteCategory.congr_hom ((Sigma.ι P.shiftedLevelChains k).comm j l)
    (((P.levelChains k).extendXIso e h).inv a)
  change P.rawChains.d j l (P.rawGenerator k (m+1) j h x) =
    (Sigma.ι P.shiftedLevelChains k).f l (((P.levelChains k).extend e).d j l
      (((P.levelChains k).extendXIso e h).inv a)) at hc
  let S := P.levelChains k
  let G := (P.level k).obj (op ⦋m⦌ₛ) →₀ ℚ
  let EI := S.extendXIso e h
  let EJ := S.extendXIso e h'
  have he : EI.inv ≫ (S.extend e).d j l = S.d (m+1) m ≫ EJ.inv := by
    rw [S.extend_d_eq e h h',←Category.assoc,EI.inv_hom_id,Category.id_comp]
  have hea : (S.extend e).d j l (EI.inv a) = EJ.inv (S.d (m+1) m a) :=
    ConcreteCategory.congr_hom he a
  rw [hc,hea]
  have hda : S.d (m+1) m a =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val •
        Finsupp.single ((P.level k).map (semiSimplexFace i).op x) (1:ℚ) :=
    P.levelBoundary_single k m x
  let J : G →ₗ[ℚ] P.rawChains.X l := ((Sigma.ι P.shiftedLevelChains k).f l).hom.comp EJ.inv.hom
  change J (S.d (m+1) m a) = ∑ i : Fin (m+2), (-1:ℤ)^i.val •
    J (Finsupp.single ((P.level k).map (semiSimplexFace i).op x) (1:ℚ))
  rw [hda,map_sum]
  simp only [map_zsmul]

theorem stableGenerator_boundary_succ (k : ℤ) (m : ℕ) (j l : ℤ)
    (h : ((m+1:ℕ):ℤ)-k=j) (h' : (m:ℤ)-k=l)
    (x : (P.level k).obj (op ⦋m+1⦌ₛ)) :
    P.stableChains.d j l (P.stableGenerator k (m+1) j h x) =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val •
        P.stableGenerator k m l h' ((P.level k).map (semiSimplexFace i).op x) := by
  let q := (P.relationSubmodule l).mkQ
  change q (P.rawChains.d j l (P.rawGenerator k (m+1) j h x)) =
    ∑ i : Fin (m+2), (-1:ℤ)^i.val •
      q (P.rawGenerator k m l h' ((P.level k).map (semiSimplexFace i).op x))
  rw [P.rawGenerator_boundary_succ k m j l h h' x,map_sum]
  simp only [map_zsmul]

theorem stableGenerator_map (Q : RationalStableSemiSimplicialData.{u})
    (f : ∀ k, P.level k ⟶ Q.level k) (hb : P.MapsBase Q f) (hs : P.MapsSuspension Q f)
    (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j) (x : (P.level k).obj (op ⦋m⦌ₛ)) :
    (P.stableMap Q f hb hs).f j (P.stableGenerator k m j h x) =
      Q.stableGenerator k m j h ((f k).app (op ⦋m⦌ₛ) x) := by
  change (Q.relationSubmodule j).mkQ ((P.rawMap Q f).f j (P.rawGenerator k m j h x)) = _
  rw [P.rawMap_generator]
  rfl

abbrev stableVertexShortComplex (k : ℤ) :
    CategoryTheory.ShortComplex (ModuleCat.{u} ℚ) :=
  P.stableChains.sc' (1-k) (-k) (-k-1)

def stableVertexHomologyClass (k : ℤ) (x : (P.level k).obj (op ⦋0⦌ₛ)) :
    (P.stableVertexShortComplex k).homology :=
  ShortComplex.cycleClass (P.stableVertexShortComplex k)
    (P.stableGenerator k 0 (-k) (by omega) x)
    (P.stableGenerator_boundary_vertex k (-k) (by omega) x)

theorem stableVertexHomologyClass_edge (k : ℤ)
    (e : (P.level k).obj (op ⦋1⦌ₛ)) (x y : (P.level k).obj (op ⦋0⦌ₛ))
    (hx : (P.level k).map (semiSimplexFace (0 : Fin 2)).op e = x)
    (hy : (P.level k).map (semiSimplexFace (1 : Fin 2)).op e = y) :
    P.stableVertexHomologyClass k x = P.stableVertexHomologyClass k y := by
  unfold stableVertexHomologyClass
  apply (ShortComplex.cycleClass_eq_iff _ _ _ _ _).mpr
  refine ⟨P.stableGenerator k 1 (1-k) (by omega) e,?_⟩
  change P.stableChains.d (1-k) (-k) (P.stableGenerator k 1 (1-k) (by omega) e) =
    P.stableGenerator k 0 (-k) (by omega) x - P.stableGenerator k 0 (-k) (by omega) y
  rw [P.stableGenerator_boundary_succ k 0 (1-k) (-k) (by omega) (by omega),Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul,sub_eq_add_neg,hx,hy]

theorem stableVertexHomologyClass_natural (Q : RationalStableSemiSimplicialData.{u})
    (f : P.stableChains ⟶ Q.stableChains)
    (k : ℤ) (x : (P.level k).obj (op ⦋0⦌ₛ)) (y : (Q.level k).obj (op ⦋0⦌ₛ))
    (h : f.f (-k) (P.stableGenerator k 0 (-k) (by omega) x) =
      Q.stableGenerator k 0 (-k) (by omega) y) :
    CategoryTheory.ShortComplex.homologyMap
      ((shortComplexFunctor' _ _ (1-k) (-k) (-k-1)).map f)
      (P.stableVertexHomologyClass k x) = Q.stableVertexHomologyClass k y := by
  let φ : P.stableVertexShortComplex k ⟶ Q.stableVertexShortComplex k :=
    (shortComplexFunctor' _ _ (1-k) (-k) (-k-1)).map f
  change CategoryTheory.ShortComplex.homologyMap φ _ = _
  unfold stableVertexHomologyClass
  rw [ShortComplex.cycleClass_map]
  apply (ShortComplex.cycleClass_eq_iff _ _ _ _ _).mpr
  exact ⟨0, (map_zero (Q.stableVertexShortComplex k).f.hom).trans (sub_eq_zero.mpr h).symm⟩

def stableVertexDegreeHomologyIso (k : ℤ) :
    P.stableChains.homology (-k) ≅ (P.stableVertexShortComplex k).homology :=
  CategoryTheory.ShortComplex.homologyMapIso
    (P.stableChains.isoSc' (1-k) (-k) (-k-1)
      (by simp only [ChainComplex.prev]; omega) (by simp))

def stableVertexHurewicz (k : ℤ) (x : (P.level k).obj (op ⦋0⦌ₛ)) :
    P.stableChains.homology (-k) :=
  (P.stableVertexDegreeHomologyIso k).inv (P.stableVertexHomologyClass k x)

theorem stableVertexHurewicz_base (k : ℤ) (x : (P.level k).obj (op ⦋0⦌ₛ))
    (hx : P.isBase k 0 x) : P.stableVertexHurewicz k x = 0 := by
  have h0 : P.stableGenerator k 0 (-k) (by omega) x = 0 :=
    P.stableGenerator_zero k 0 (-k) (by omega) x hx
  have hv : P.stableVertexHomologyClass k x = 0 := by
    unfold stableVertexHomologyClass
    apply (ShortComplex.cycleClass_zero_iff _ _ _).mpr
    exact ⟨0,(map_zero (P.stableVertexShortComplex k).f.hom).trans h0.symm⟩
  unfold stableVertexHurewicz
  rw [hv]
  exact map_zero (P.stableVertexDegreeHomologyIso k).inv.hom

theorem stableVertexHurewicz_edge (k : ℤ)
    (e : (P.level k).obj (op ⦋1⦌ₛ)) (x y : (P.level k).obj (op ⦋0⦌ₛ))
    (hx : (P.level k).map (semiSimplexFace (0 : Fin 2)).op e = x)
    (hy : (P.level k).map (semiSimplexFace (1 : Fin 2)).op e = y) :
    P.stableVertexHurewicz k x = P.stableVertexHurewicz k y :=
  congrArg (P.stableVertexDegreeHomologyIso k).inv (P.stableVertexHomologyClass_edge k e x y hx hy)

theorem stableVertexHurewicz_natural (Q : RationalStableSemiSimplicialData.{u})
    (f : P.stableChains ⟶ Q.stableChains)
    (k : ℤ) (x : (P.level k).obj (op ⦋0⦌ₛ)) (y : (Q.level k).obj (op ⦋0⦌ₛ))
    (h : f.f (-k) (P.stableGenerator k 0 (-k) (by omega) x) =
      Q.stableGenerator k 0 (-k) (by omega) y) :
    HomologicalComplex.homologyMap f (-k) (P.stableVertexHurewicz k x) =
      Q.stableVertexHurewicz k y := by
  apply (Q.stableVertexDegreeHomologyIso k).toLinearEquiv.injective
  have hn := (natIsoSc' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ)
    (1-k) (-k) (-k-1) (by simp only [ChainComplex.prev]; omega) (by simp)).hom.naturality f
  have hn' := congrArg ((CategoryTheory.ShortComplex.homologyFunctor (ModuleCat.{u} ℚ)).map) hn
  simp only [Functor.map_comp] at hn'
  have he := ConcreteCategory.congr_hom hn' (P.stableVertexHurewicz k x)
  let φ := (shortComplexFunctor' _ _ (1-k) (-k) (-k-1)).map f
  change (Q.stableVertexDegreeHomologyIso k).hom
      (HomologicalComplex.homologyMap f (-k) (P.stableVertexHurewicz k x)) =
    CategoryTheory.ShortComplex.homologyMap φ ((P.stableVertexDegreeHomologyIso k).hom
      (P.stableVertexHurewicz k x)) at he
  change _ = (Q.stableVertexDegreeHomologyIso k).hom (Q.stableVertexHurewicz k y)
  unfold stableVertexHurewicz at he ⊢
  rw [Iso.inv_hom_id_apply] at he ⊢
  exact he.trans (P.stableVertexHomologyClass_natural Q f k x y h)

theorem stableVertexHurewicz_triangle (k : ℤ)
    (D : (P.level (k+1)).obj (op ⦋2⦌ₛ))
    (x : Fin 3 → (P.level k).obj (op ⦋0⦌ₛ))
    (h : ∀ i : Fin 3, P.isSuspension k 0 (x i)
      ((P.level (k+1)).map (semiSimplexFace i).op D)) :
    P.stableVertexHurewicz k (x 0) + P.stableVertexHurewicz k (x 2) =
      P.stableVertexHurewicz k (x 1) := by
  let S := P.stableVertexShortComplex k
  let a (i : Fin 3) := P.stableGenerator k 0 (-k) (by omega) (x i)
  have ha (i : Fin 3) : S.g (a i) = 0 :=
    P.stableGenerator_boundary_vertex k (-k) (by omega) (x i)
  have hsum : S.g (a 0+a 2) = 0 := by
    exact (S.g.hom.map_add (a 0) (a 2)).trans (by rw [ha,ha,add_zero])
  have hface (i : Fin 3) :
      P.stableGenerator (k+1) 1 (-k) (by omega) ((P.level (k+1)).map (semiSimplexFace i).op D) =
        a i :=
    P.stableGenerator_suspension k 0 (-k) (by omega) (x i) _ (h i)
  have hb : S.f (P.stableGenerator (k+1) 2 (1-k) (by omega) D) = a 0+a 2-a 1 := by
    change P.stableChains.d (1-k) (-k) (P.stableGenerator (k+1) 2 (1-k) (by omega) D) = _
    rw [P.stableGenerator_boundary_succ (k+1) 1 (1-k) (-k) (by omega) (by omega)]
    rw [Fin.sum_univ_three,hface 0,hface 1,hface 2]
    change (1:ℤ) • a 0 + (-1:ℤ) • a 1 + (1:ℤ) • a 2 = _
    simp only [one_zsmul,neg_one_zsmul]
    abel
  have hc : ShortComplex.cycleClass S (a 0+a 2) hsum = ShortComplex.cycleClass S (a 1) (ha 1) :=
    (ShortComplex.cycleClass_eq_iff _ _ _ _ _).mpr
      ⟨P.stableGenerator (k+1) 2 (1-k) (by omega) D,hb⟩
  have hadd : ShortComplex.cycleClass S (a 0+a 2) hsum =
      ShortComplex.cycleClass S (a 0) (ha 0) + ShortComplex.cycleClass S (a 2) (ha 2) := by
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [map_add,ShortComplex.cycleClass_i,ShortComplex.cycleClass_i,ShortComplex.cycleClass_i,map_add]
  change (P.stableVertexDegreeHomologyIso k).inv (ShortComplex.cycleClass S (a 0) (ha 0)) +
      (P.stableVertexDegreeHomologyIso k).inv (ShortComplex.cycleClass S (a 2) (ha 2)) =
    (P.stableVertexDegreeHomologyIso k).inv (ShortComplex.cycleClass S (a 1) (ha 1))
  rw [←map_add,←hadd,hc]

end RationalStableSemiSimplicialData

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

theorem semiSimplexFace_cone {m : ℕ} (i : Fin (m+2)) :
    coneSimplexMap (semiSimplexFace i) = semiSimplexFace i.castSucc := by
  apply SemiSimplexCategory.hom_ext
  change coneOrderEmbedding (Fin.succAboveOrderEmb i) = Fin.succAboveOrderEmb i.castSucc
  exact coneOrderEmbedding_succAbove i

theorem semiSimplexFace_coneBase (m : ℕ) :
    semiSimplexFace (Fin.last (m+1)) = coneBase ⦋m⦌ₛ := by
  apply SemiSimplexCategory.hom_ext
  ext i
  exact congrArg Fin.val (Fin.succAbove_last_apply i)

theorem semiSimplexFace_coneApex :
    semiSimplexFace (0 : Fin 2) = coneApex ⦋0⦌ₛ := by
  apply SemiSimplexCategory.hom_ext
  ext i
  fin_cases i
  rfl

def projectiveSphericalSimplex (k : ℤ) (m : ℕ) (A : ProjectiveAd d k ⦋m⦌ₛ) : Prop :=
  match m, A with
  | 0, _ => True
  | m+1, A => ∀ i : Fin (m+2),
      projectiveAdRestriction d (semiSimplexFace i) A = zeroProjectiveAd d k ⦋m⦌ₛ

theorem projectiveSphericalSimplex_cone_iff (k : ℤ) (m : ℕ) (A : ProjectiveAd d k ⦋m⦌ₛ) :
    projectiveSphericalSimplex d (k+1) (m+1) (coneProjectiveAd d A) ↔
      projectiveSphericalSimplex d k m A := by
  cases m with
  | zero =>
    change (∀ i : Fin 2, projectiveAdRestriction d (semiSimplexFace i)
      (coneProjectiveAd d A) = zeroProjectiveAd d (k+1) ⦋0⦌ₛ) ↔ True
    refine ⟨fun _ => trivial,fun _ i => ?_⟩
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [semiSimplexFace_coneBase,coneProjectiveAd_base]
    · have ha : a = 0 := Fin.fin_one_eq_zero a
      subst a
      change projectiveAdRestriction d (semiSimplexFace (0 : Fin 2)) (coneProjectiveAd d A) = _
      rw [semiSimplexFace_coneApex,coneProjectiveAd_apex]
  | succ m =>
    change (∀ i : Fin (m+3),
      projectiveAdRestriction d (semiSimplexFace i) (coneProjectiveAd d A) =
        zeroProjectiveAd d (k+1) ⦋m+1⦌ₛ) ↔ _
    constructor
    · intro h i
      have hi := h i.castSucc
      rw [←semiSimplexFace_cone i,coneProjectiveAd_restrict_cone] at hi
      rw [←coneProjectiveAd_zero d k ⦋m⦌ₛ] at hi
      exact (projectiveConeAdEquiv d k ⦋m⦌ₛ).injective (Subtype.ext hi)
    · intro h i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · rw [semiSimplexFace_coneBase]
        exact coneProjectiveAd_base d A
      · rw [←semiSimplexFace_cone a,coneProjectiveAd_restrict_cone,h a,coneProjectiveAd_zero]

theorem projectiveSphericalSimplex_apex (k : ℤ) (m : ℕ) (A : ProjectiveAd d k ⦋m+1⦌ₛ)
    (hA : projectiveSphericalSimplex d k (m+1) A) :
    projectiveAdRestriction d (coneApex ⦋m⦌ₛ) A = zeroProjectiveAd d k ⦋0⦌ₛ := by
  let f : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ := SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => Fin.last m) (by
      intro a b hab
      have ha : a = 0 := Fin.fin_one_eq_zero a
      have hb : b = 0 := Fin.fin_one_eq_zero b
      exact (not_lt_of_ge (show b ≤ a by simpa only [ha,hb] using (le_rfl : (0 : Fin 1) ≤ 0)) hab).elim))
  have hf : f ≫ semiSimplexFace (0 : Fin (m+2)) = coneApex ⦋m⦌ₛ := by
    apply SemiSimplexCategory.hom_ext
    ext i
    simp only [SemiSimplexCategory.homEquiv_comp,semiSimplexFace,coneApex,f,Equiv.apply_symm_apply]
    change ((0 : Fin (m+2)).succAbove (Fin.last m)).val = (Fin.last (m+1)).val
    rw [Fin.succAbove_zero,Fin.succ_last]
  rw [←hf,←projectiveAdRestriction_comp,hA 0,zeroProjectiveAd_restrict]

theorem projectiveSphericalSimplex_stable_vertex (m : ℕ) (k j : ℤ)
    (h : (m:ℤ)-k=j) (A : ProjectiveAd d k ⦋m⦌ₛ)
    (hA : projectiveSphericalSimplex d k m A) :
    let P := projectiveStableSemiSimplicialData d
    ∃ B : ProjectiveAd d (-j) ⦋0⦌ₛ,
      P.stableGenerator k m j h A = P.stableGenerator (-j) 0 j (by omega) B := by
  induction m generalizing k j with
  | zero =>
    have e : k=-j := by omega
    subst k
    exact ⟨A,rfl⟩
  | succ m ih =>
    intro P
    obtain ⟨k',rfl⟩ : ∃ k' : ℤ, k'+1=k := ⟨k-1,by omega⟩
    have hb : projectiveAdRestriction d (coneBase ⦋m⦌ₛ) A =
        zeroProjectiveAd d (k'+1) ⦋m⦌ₛ := by
      rw [←semiSimplexFace_coneBase]
      exact hA (Fin.last (m+1))
    let A' : ProjectiveLoopAd d (k'+1) ⦋m⦌ₛ :=
      ⟨A,hb,projectiveSphericalSimplex_apex d (k'+1) m A hA⟩
    let B := (projectiveConeAdEquiv d k' ⦋m⦌ₛ).symm A'
    have hB : coneProjectiveAd d B=A :=
      congrArg Subtype.val ((projectiveConeAdEquiv d k' ⦋m⦌ₛ).apply_symm_apply A')
    have hsB := (projectiveSphericalSimplex_cone_iff d k' m B).mp (hB.symm ▸ hA)
    obtain ⟨V,hV⟩ := ih k' j (by omega) B hsB
    refine ⟨V,?_⟩
    rw [←hB]
    have hS : (projectiveStableSemiSimplicialData d).isSuspension k' m B (coneProjectiveAd d B) :=
      rfl
    exact ((projectiveStableSemiSimplicialData d).stableGenerator_suspension k' m j (by omega) B
      (coneProjectiveAd d B) hS).trans hV

def projectiveStableHurewicz (k : ℤ) :
    projectiveCobordismPiZero d k → (projectiveStableRationalChains d).homology (-k) :=
  Quot.lift ((projectiveStableSemiSimplicialData d).stableVertexHurewicz k) (by
    intro A B h
    obtain ⟨E,hA,hB⟩ := h
    exact (projectiveStableSemiSimplicialData d).stableVertexHurewicz_edge k E A B
      (Subtype.ext hA) (Subtype.ext hB))

theorem projectiveStableHurewicz_zero (k : ℤ) :
    projectiveStableHurewicz d k (Quot.mk _ (zeroProjectiveAd d k ⦋0⦌ₛ)) = 0 :=
  (projectiveStableSemiSimplicialData d).stableVertexHurewicz_base k _ rfl

theorem projectiveStableHurewiczVertex_suspension (k : ℤ) (A : ProjectiveAd d k ⦋0⦌ₛ) :
    let P := projectiveStableSemiSimplicialData d
    ∃ h : (P.stableVertexShortComplex k).g
      (P.stableGenerator (k+1) 1 (-k) (by omega) (coneProjectiveAd d A)) = 0,
      ShortComplex.cycleClass (P.stableVertexShortComplex k)
        (P.stableGenerator (k+1) 1 (-k) (by omega) (coneProjectiveAd d A)) h =
      P.stableVertexHomologyClass k A := by
  intro P
  have e : P.stableGenerator (k+1) 1 (-k) (by omega) (coneProjectiveAd d A) =
      P.stableGenerator k 0 (-k) (by omega) A :=
    P.stableGenerator_suspension k 0 (-k) (by omega) A _ rfl
  have h : (P.stableVertexShortComplex k).g
      (P.stableGenerator (k+1) 1 (-k) (by omega) (coneProjectiveAd d A)) = 0 :=
    (congrArg (fun x => (P.stableVertexShortComplex k).g x) e).trans
      (P.stableGenerator_boundary_vertex k (-k) (by omega) A)
  refine ⟨h,?_⟩
  unfold RationalStableSemiSimplicialData.stableVertexHomologyClass
  rw [ShortComplex.cycleClass_eq_iff]
  exact ⟨0,(map_zero (P.stableVertexShortComplex k).f.hom).trans (sub_eq_zero.mpr e).symm⟩

def projectiveStableHurewiczAt (z : ProjectiveChain (C:=C)) (hz : IsZero z) (k : ℤ) :
    projectiveCobordismPiZero d k → (projectiveStableRationalChainsAt d z hz).homology (-k) :=
  Quot.lift ((projectiveStableSemiSimplicialDataAt d z hz).stableVertexHurewicz k) (by
    intro A B h
    obtain ⟨E,hA,hB⟩ := h
    exact (projectiveStableSemiSimplicialDataAt d z hz).stableVertexHurewicz_edge k E A B
      (Subtype.ext hA) (Subtype.ext hB))

omit [HasZeroObject (Karoubi C)] in
theorem projectiveStableHurewiczAt_zero (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (k : ℤ) :
    projectiveStableHurewiczAt d z hz k (Quot.mk _ (zeroProjectiveAdAt d z hz k ⦋0⦌ₛ)) = 0 :=
  (projectiveStableSemiSimplicialDataAt d z hz).stableVertexHurewicz_base k _ rfl

section SphericalSimplices

variable (z : ProjectiveChain (C := C)) (hz : IsZero z)

private abbrev coneBoundaryRestrictedAt {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (c' : Cocone (projectiveAdBoundaryDiagram d (coneAdDataAt d z hz A))) :
    Cocone (coneBoundarySupportFunctor d A) :=
  zeroExtendRestrictCoconeAt z hz (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
    (coneBoundarySupportFunctor d A) c'

private abbrev coneBoundaryContractedAt {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (c' : Cocone (projectiveAdBoundaryDiagram d (coneAdDataAt d z hz A))) :
    Cocone (projectiveAdBoundaryDiagram d A) :=
  CategoryTheory.Functor.Final.extendCocone.obj (coneBoundaryRestrictedAt d z hz A c')

private def coneBoundaryContractedAtIsColimit {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (c' : Cocone (projectiveAdBoundaryDiagram d (coneAdDataAt d z hz A))) (hc' : IsColimit c') :
    IsColimit (coneBoundaryContractedAt d z hz A c') := by
  let Q := coneProperFaceProperty S
  let up : ∀ {E F}, (E ⟶ F) → Q E → Q F := fun f h => coneProperFace_upward f h
  let F := coneBoundarySupportFunctor d A
  let b := coneBoundaryRestrictedAt d z hz A c'
  let extend (s : Cocone F) : Cocone (projectiveAdBoundaryDiagram d (coneAdDataAt d z hz A)) :=
    zeroExtendCoconeAt z hz Q up F s
  have hb : IsColimit b := by
    refine ⟨fun s => hc'.desc (extend s), ?_, ?_⟩
    · intro s i
      change ((zeroExtendObjIsoAt z hz Q up F i.obj i.property).inv ≫ c'.ι.app i.obj) ≫
        hc'.desc (extend s) = s.ι.app i
      rw [Category.assoc]
      refine (congrArg (fun f => (zeroExtendObjIsoAt z hz Q up F i.obj i.property).inv ≫ f)
        (hc'.fac (extend s) i.obj)).trans ?_
      change (zeroExtendObjIsoAt z hz Q up F i.obj i.property).inv ≫
        zeroExtendLegAt z hz Q up F s i.obj = s.ι.app i
      rw [zeroExtendLegAt, dite_eq_left i.property, Iso.inv_hom_id_assoc]
    · intro s m hm
      apply hc'.uniq (extend s) m
      intro i
      by_cases hi : Q i
      · have he := hm ⟨i, hi⟩
        change ((zeroExtendObjIsoAt z hz Q up F i hi).inv ≫ c'.ι.app i) ≫ m = s.ι.app ⟨i, hi⟩ at he
        change c'.ι.app i ≫ m = zeroExtendLegAt z hz Q up F s i
        rw [zeroExtendLegAt, dite_eq_left hi, ← he, ← Category.assoc, Iso.hom_inv_id_assoc]
      · exact (zeroExtendObjAt_zero z hz Q up F i hi).eq_of_src _ _
  exact (CategoryTheory.Functor.Final.isColimitExtendCoconeEquiv (coneProperStrip S) b).symm hb

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem coneBoundaryContractedAt_leg {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (c' : Cocone (projectiveAdBoundaryDiagram d (coneAdDataAt d z hz A)))
    (E : (properSimplexFaces (coneSimplex S)).FullSubcategory) :
    (coneAdBoundaryCoconeAt d z hz A (coneBoundaryContractedAt d z hz A c')).ι.app E = c'.ι.app E := by
  let Q := coneProperFaceProperty S
  let up : ∀ {E F}, (E ⟶ F) → Q E → Q F := fun f h => coneProperFace_upward f h
  let F := coneBoundarySupportFunctor d A
  let b := coneBoundaryRestrictedAt d z hz A c'
  let c := coneBoundaryContractedAt d z hz A c'
  by_cases h : Q E
  · rw [coneAdBoundaryLegAt_nonzero d z hz A c E h]
    have he : c.ι.app ((coneProperStrip S).obj ⟨E, h⟩) = b.ι.app ⟨E, h⟩ :=
      CategoryTheory.Functor.Final.colimit_cocone_comp_aux b ⟨E, h⟩
    rw [he]
    change eqToHom (coneAdChainAt_eq d z hz A E.obj h) ≫
      eqToHom (coneAdChainAt_eq d z hz A E.obj h).symm ≫ c'.ι.app E = c'.ι.app E
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · exact (zeroExtendObjAt_zero z hz Q up F E h).eq_of_src _ _

omit [HasZeroObject (Karoubi C)] in
private theorem coneAdTopPoincareAt_reflect {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (hA : projectiveAdTopPoincare d (coneAdDataAt d z hz A)) : projectiveAdTopPoincare d A := by
  obtain ⟨c', hc', hcBound, hs, p, hBoundary, hPair, hND⟩ := hA
  let c := coneBoundaryContractedAt d z hz A c'
  let hc := coneBoundaryContractedAtIsColimit d z hz A c' hc'
  have hleg (E : (properSimplexFaces (coneSimplex S)).FullSubcategory) :
      (coneAdBoundaryCoconeAt d z hz A c).ι.app E = c'.ι.app E :=
    coneBoundaryContractedAt_leg d z hz A c' E
  let hc'' := coneAdBoundaryIsColimitAt d z hz A c hc
  let f := hc.desc (projectiveAdBoundaryCocone d A)
  let f' := hc'.desc (projectiveAdBoundaryCocone d (coneAdDataAt d z hz A))
  let t := projectiveAdBoundaryCocone d (coneAdDataAt d z hz A)
  have he : hc''.desc t = f' := by
    apply hc'.hom_ext
    intro E
    exact (congrArg (fun g => g ≫ hc''.desc t) (hleg E).symm).trans
      ((hc''.fac t E).trans (hc'.fac t E).symm)
  have hB : projectiveAdBoundaryPairing d (coneAdDataAt d z hz A)
      (coneAdBoundaryCoconeAt d z hz A c) = projectiveAdBoundaryPairing d (coneAdDataAt d z hz A) c' := by
    unfold projectiveAdBoundaryPairing
    split_ifs
    · apply Finset.sum_congr rfl
      intro i _
      unfold projectiveAdBoundaryFacetTerm
      rw [hleg]
      rfl
    · rfl
  have hY := coneAdChainAtTop_eq d z hz A
  have hf' : f' ≫ eqToHom hY = f := he ▸ coneAdBoundaryDescAt d z hz A c hc
  have hf : HEq f' f := (comp_eqToHom_heq f' hY).symm.trans (heq_of_eq hf')
  have hn : ((coneSimplex S).len : ℤ) - (k + 1) = (S.len : ℤ) - k := by
    change ((S.len + 1 : ℕ) : ℤ) - (k + 1) = _
    omega
  let q := relativeSymmetricTransport d hY hf hn p
  refine ⟨c, hc, hcBound, splitMonoComponents_transport hY hf hs, q, ?_, ?_, ?_⟩
  · exact eq_of_heq ((relativeSymmetricTransport_boundary d hY hf hn p).trans
      ((heq_of_eq (hBoundary.trans hB.symm)).trans (coneAdBoundaryPairingAt_heq d z hz A c)))
  · exact eq_of_heq ((relativeSymmetricTransport_pairing d hY hf hn p).trans
      ((heq_of_eq hPair).trans (coneAdDataAt_topPairing_heq d z hz A)))
  · exact relativeSymmetricTransport_nondegenerate d hY hf hn p hND

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem unconeAdData_coneAt_chain {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S) :
    (unconeAdData d (coneAdDataAt d z hz A)).chain = A.chain := by
  let P := coneFaceProperty S
  let up : ∀ {E F}, (E ⟶ F) → P E → P F := fun f h => coneFaceProperty_upward f h
  let F := coneFaceStripFunctor S ⋙ A.chain
  have he : P.ι ⋙ zeroExtendFunctorAt z hz P up F = F := by
    fapply CategoryTheory.Functor.ext
    · intro E
      exact zeroExtendObjectAt_eq z P F E.obj E.property
    · intro E _ _
      exact dite_eq_left E.property
  change coneFaceEmbedding S ⋙ (P.ι ⋙ zeroExtendFunctorAt z hz P up F) = _
  rw [he]
  change (coneFaceEmbedding S ⋙ coneFaceStripFunctor S) ⋙ A.chain = _
  rw [coneFaceStrip_embedding]
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem coneAdDataAt_uncone {k : ℤ} {S : SemiSimplexCategory}
    (B : ProjectiveAdData d (k + 1) (coneSimplex S))
    (hB : ∀ E, ¬ coneFaceProperty S E → B.chain.obj E = z) :
    coneAdDataAt d z hz (unconeAdData d B) = B := by
  let P := coneFaceProperty S
  let up : ∀ {E F}, (E ⟶ F) → P E → P F := fun f h => coneFaceProperty_upward f h
  have hc : zeroExtendFunctorAt z hz P up (P.ι ⋙ B.chain) = B.chain := by
    have ho (E : Over (coneSimplex S)) : (zeroExtendFunctorAt z hz P up (P.ι ⋙ B.chain)).obj E =
        B.chain.obj E := by
      by_cases h : P E
      · exact zeroExtendObjectAt_eq z P _ E h
      · exact (zeroExtendObjectAt_eq_zero z P _ E h).trans (hB E h).symm
    fapply CategoryTheory.Functor.ext
    · exact ho
    · intro E F f
      by_cases hi : P E
      · exact dite_eq_left hi
      · exact (zeroExtendObjAt_zero z hz P up (P.ι ⋙ B.chain) E hi).eq_of_src _ _
  have hChain : (coneAdDataAt d z hz (unconeAdData d B)).chain = B.chain := by
    change zeroExtendFunctorAt z hz P up ((coneFaceStripFunctor S ⋙ coneFaceFunctor S) ⋙ B.chain) = _
    rw [coneFaceStrip_then_cone]
    exact hc
  apply projectiveAdData_ext_heq d hChain
  intro E
  by_cases h : coneFaceProperty S E
  · exact (coneAdDataAt_pairing_heq d z hz (unconeAdData d B) E h).trans
      ((unconeAdData_pairing_heq d B (coneFaceStripObj S ⟨E, h⟩)).trans
        (dependentValue_heq B.pairing (coneFaceStripObj_image S ⟨E, h⟩)))
  · have hzero : IsZero (B.chain.obj E) := (hB E h).symm ▸ hz
    exact (heq_of_eq (coneAdDataAt_pairing_zero d z hz (unconeAdData d B) E h)).trans
      ((quasiSymmetricZero_heq d (congrArg (fun F => F.obj E) hChain) rfl).trans
        (heq_of_eq (quasiSymmetric_of_zero_chain d hzero _ (B.pairing E))).symm)

omit [HasZeroObject (Karoubi C)] in
private theorem coneAdDataAt_reflect {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (hA : (coneAdDataAt d z hz A).IsAd d) : A.IsAd d := by
  have hChain := unconeAdData_coneAt_chain d z hz A
  refine ⟨?_, ?_, ?_⟩
  · intro E
    rw [← hChain]
    exact hA.1 ((coneFaceFunctor S).obj E)
  · intro E F f i
    rw [← hChain]
    exact hA.2.1 _ _ ((coneFaceFunctor S).map f) i
  · intro T f
    apply coneAdTopPoincareAt_reflect d z hz
    rw [← coneAdDataAt_restrict_cone]
    exact hA.2.2 (coneSimplex T) (coneSimplexMap f)

omit [HasZeroObject (Karoubi C)] in
theorem coneProjectiveAdAt_injective {k : ℤ} {S : SemiSimplexCategory} :
    Function.Injective (coneProjectiveAdAt d z hz (k := k) (S := S)) := by
  intro A B h
  apply Subtype.ext
  have he (U : ProjectiveAd d k S) : unconeAdData d (coneAdDataAt d z hz U.val) = U.val := by
    apply projectiveAdData_ext_heq d (unconeAdData_coneAt_chain d z hz U.val)
    intro E
    exact (unconeAdData_pairing_heq d (coneAdDataAt d z hz U.val) E).trans
      ((coneAdDataAt_pairing_heq d z hz U.val _ (coneFaceFunctor_property S E)).trans
        (dependentValue_heq U.val.pairing (coneFaceStripObj_cone S E)))
  exact (he A).symm.trans ((congrArg (fun V : ProjectiveAd d (k + 1) (coneSimplex S) =>
    unconeAdData d V.val) h).trans (he B))

omit [HasZeroObject (Karoubi C)] in
private theorem coneProjectiveAdAt_of_base_apex {k : ℤ} {S : SemiSimplexCategory}
    (B : ProjectiveAd d (k + 1) (coneSimplex S))
    (hb : projectiveAdRestriction d (coneBase S) B = zeroProjectiveAdAt d z hz (k + 1) S)
    (ha : projectiveAdRestriction d (coneApex S) B = zeroProjectiveAdAt d z hz (k + 1) ⦋0⦌ₛ) :
    ∃ A : ProjectiveAd d k S, coneProjectiveAdAt d z hz A = B := by
  have hface {T : SemiSimplexCategory} (f : T ⟶ coneSimplex S) (h : ¬ coneFaceProperty S (Over.mk f)) :
      projectiveAdRestriction d f B = zeroProjectiveAdAt d z hz (k + 1) T := by
    by_cases he : (SemiSimplexCategory.homEquiv f) (Fin.last T.len) = Fin.last (S.len + 1)
    · have hlen : ¬ 0 < T.len := fun hpos => h ⟨hpos, he⟩
      obtain ⟨n⟩ := T
      cases n with
      | zero => rw [coneFace_eq_apex f he]; exact ha
      | succ n => exact (hlen (Nat.zero_lt_succ n)).elim
    · obtain ⟨g, hg⟩ := coneFace_factor_base f he
      rw [hg, ← projectiveAdRestriction_comp, hb]
      exact Subtype.ext (zeroProjectiveAdDataAt_restrict d z (k + 1) g)
  have hchain (E : Over (coneSimplex S)) (h : ¬ coneFaceProperty S E) : B.val.chain.obj E = z := by
    have hE : Over.mk E.hom = E := by
      rcases E with ⟨T, r, e⟩
      cases r
      rfl
    have he : ¬ coneFaceProperty S (Over.mk E.hom) := hE.symm ▸ h
    have hc := congrArg (fun A : ProjectiveAd d (k + 1) E.left => A.val.chain.obj (projectiveAdTop E.left))
      (hface E.hom he)
    change B.val.chain.obj (Over.mk (𝟙 E.left ≫ E.hom)) = z at hc
    rwa [Category.id_comp, hE] at hc
  let A := unconeAdData d B.val
  have hAB : coneAdDataAt d z hz A = B.val := coneAdDataAt_uncone d z hz B.val hchain
  exact ⟨⟨A, coneAdDataAt_reflect d z hz A (hAB.symm ▸ B.property)⟩, Subtype.ext hAB⟩

def projectiveSphericalSimplexAt (k : ℤ) (m : ℕ) (A : ProjectiveAd d k ⦋m⦌ₛ) : Prop :=
  match m, A with
  | 0, _ => True
  | m + 1, A => ∀ i : Fin (m + 2),
      projectiveAdRestriction d (semiSimplexFace i) A = zeroProjectiveAdAt d z hz k ⦋m⦌ₛ

omit [HasZeroObject (Karoubi C)] in
private theorem projectiveSphericalSimplexAt_apex (k : ℤ) (m : ℕ) (A : ProjectiveAd d k ⦋m + 1⦌ₛ)
    (hA : projectiveSphericalSimplexAt d z hz k (m + 1) A) :
    projectiveAdRestriction d (coneApex ⦋m⦌ₛ) A = zeroProjectiveAdAt d z hz k ⦋0⦌ₛ := by
  let f : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ := SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => Fin.last m) (by
      intro a b hab
      have ha : a = 0 := Fin.fin_one_eq_zero a
      have hb : b = 0 := Fin.fin_one_eq_zero b
      exact (not_lt_of_ge (show b ≤ a by simpa only [ha, hb] using (le_rfl : (0 : Fin 1) ≤ 0)) hab).elim))
  have hf : f ≫ semiSimplexFace (0 : Fin (m + 2)) = coneApex ⦋m⦌ₛ := by
    apply SemiSimplexCategory.hom_ext
    ext i
    simp only [SemiSimplexCategory.homEquiv_comp, semiSimplexFace, coneApex, f, Equiv.apply_symm_apply]
    change ((0 : Fin (m + 2)).succAbove (Fin.last m)).val = (Fin.last (m + 1)).val
    rw [Fin.succAbove_zero, Fin.succ_last]
  rw [← hf, ← projectiveAdRestriction_comp, hA 0]
  exact Subtype.ext (zeroProjectiveAdDataAt_restrict d z k f)

omit [HasZeroObject (Karoubi C)] in
theorem projectiveSphericalSimplexAt_stable_vertex (m : ℕ) (k j : ℤ)
    (h : (m : ℤ) - k = -j) (A : ProjectiveAd d k ⦋m⦌ₛ)
    (hA : projectiveSphericalSimplexAt d z hz k m A) :
    let P := projectiveStableSemiSimplicialDataAt d z hz
    ∃ B : ProjectiveAd d j ⦋0⦌ₛ,
      P.stableGenerator k m (-j) h A = P.stableGenerator j 0 (-j) (zero_sub j) B ∧
      B.val.chain.obj (projectiveAdTop ⦋0⦌ₛ) = A.val.chain.obj (projectiveAdTop ⦋m⦌ₛ) ∧
      HEq (B.val.pairing (projectiveAdTop ⦋0⦌ₛ)) (A.val.pairing (projectiveAdTop ⦋m⦌ₛ)) := by
  induction m generalizing k j with
  | zero =>
    have e : k = j := by omega
    subst k
    exact ⟨A, rfl, rfl, HEq.rfl⟩
  | succ m ih =>
    intro P
    obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k' + 1 = k := ⟨k - 1, by omega⟩
    have hbase : projectiveAdRestriction d (coneBase ⦋m⦌ₛ) A = zeroProjectiveAdAt d z hz (k' + 1) ⦋m⦌ₛ := by
      rw [← semiSimplexFace_coneBase]
      exact hA (Fin.last (m + 1))
    obtain ⟨D, rfl⟩ := coneProjectiveAdAt_of_base_apex d z hz A hbase
      (projectiveSphericalSimplexAt_apex d z hz (k' + 1) m A hA)
    have hs : projectiveSphericalSimplexAt d z hz k' m D := by
      cases m with
      | zero => trivial
      | succ p =>
        intro i
        have hi := hA i.castSucc
        rw [← semiSimplexFace_cone i, coneProjectiveAdAt_restrict_cone,
          ← coneProjectiveAdAt_zero d z hz k' ⦋p⦌ₛ] at hi
        exact coneProjectiveAdAt_injective d z hz hi
    obtain ⟨B, hB, hX, hp⟩ := ih k' j (by omega) D hs
    exact ⟨B, (P.stableGenerator_suspension k' m (-j) (by omega) D
      (coneProjectiveAdAt d z hz D) rfl).trans hB,
      hX.trans (coneAdChainAtTop_eq d z hz D.val).symm,
      hp.trans (coneAdDataAt_topPairing_heq d z hz D.val).symm⟩

end SphericalSimplices

end AdditiveAdjoint
end Novikov
