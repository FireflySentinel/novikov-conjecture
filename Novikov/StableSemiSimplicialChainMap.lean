module

public import NovikovDefinitions.StableSemiSimplicialChains

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex CategoryTheory.Preadditive
open scoped Classical Simplicial

namespace Novikov

universe u

def semiSimplicialModuleChainMap {F G : SemiSimplexCategoryᵒᵖ ⥤ ModuleCat.{u} ℚ} (η : F ⟶ G) :
    semiSimplicialModuleChains F ⟶ semiSimplicialModuleChains G :=
  ChainComplex.ofHom (fun n => η.app (op ⦋n⦌ₛ)) (fun n => by
    simp only [semiSimplicialModuleChains,ChainComplex.of_d,semiSimplicialD,comp_sum,sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [comp_zsmul,zsmul_comp,η.naturality])

theorem stableRationalFree_map_single {X Y : Type u} (f : X ⟶ Y) (x : X) (r : ℚ) :
    stableRationalFree.map f (Finsupp.single x r) = Finsupp.single (f x) r :=
  Finsupp.mapDomain_single

namespace RationalStableSemiSimplicialData

variable (P : RationalStableSemiSimplicialData.{u})

section

variable (Q : RationalStableSemiSimplicialData.{u})
    (f : ∀ k, P.level k ⟶ Q.level k)

def levelChainMap (k : ℤ) : P.levelChains k ⟶ Q.levelChains k :=
  semiSimplicialModuleChainMap (Functor.whiskerRight (f k) (stableRationalFree.{u}))

def shiftedLevelChainMap (k : ℤ) : P.shiftedLevelChains k ⟶ Q.shiftedLevelChains k :=
  HomologicalComplex.extendMap (P.levelChainMap Q f k) (stableLevelEmbedding k)

def rawMap : P.rawChains ⟶ Q.rawChains :=
  Sigma.desc (fun k => P.shiftedLevelChainMap Q f k ≫ Sigma.ι Q.shiftedLevelChains k)

@[reassoc] theorem rawMap_ι (k : ℤ) :
    Sigma.ι P.shiftedLevelChains k ≫ P.rawMap Q f =
      P.shiftedLevelChainMap Q f k ≫ Sigma.ι Q.shiftedLevelChains k :=
  Sigma.ι_comp_desc _ _

theorem rawMap_generator (k : ℤ) (n : ℕ) (j : ℤ) (h : (n:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋n⦌ₛ)) :
    (P.rawMap Q f).f j (P.rawGenerator k n j h x) =
      Q.rawGenerator k n j h ((f k).app (op ⦋n⦌ₛ) x) := by
  change ((Sigma.ι P.shiftedLevelChains k ≫ P.rawMap Q f).f j)
      (((P.levelChains k).extendXIso (stableLevelEmbedding k) h).inv (Finsupp.single x (1:ℚ))) = _
  rw [P.rawMap_ι,HomologicalComplex.comp_f,shiftedLevelChainMap,extendMap_f _ _ h]
  let i := (P.levelChains k).extendXIso (stableLevelEmbedding k) h
  let i' := (Q.levelChains k).extendXIso (stableLevelEmbedding k) h
  let a := (P.levelChainMap Q f k).f n
  let b : ((Q.levelChains k).extend (stableLevelEmbedding k)).X j ⟶ Q.rawChains.X j :=
    (Sigma.ι Q.shiftedLevelChains k).f j
  have e : i.inv ≫ ((i.hom ≫ a ≫ i'.inv) ≫ b) = a ≫ i'.inv ≫ b := by
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  calc
    _ = (a ≫ i'.inv ≫ b) (Finsupp.single x (1:ℚ)) :=
      ConcreteCategory.congr_hom e (Finsupp.single x (1:ℚ))
    _ = _ := by
      change b (i'.inv (stableRationalFree.map ((f k).app (op ⦋n⦌ₛ))
        (Finsupp.single x (1:ℚ)))) =
        b (i'.inv (Finsupp.single ((f k).app (op ⦋n⦌ₛ) x) (1:ℚ)))
      rw [stableRationalFree_map_single]

def MapsBase : Prop :=
  ∀ k n x, P.isBase k n x → Q.isBase k n ((f k).app (op ⦋n⦌ₛ) x)

def MapsSuspension : Prop :=
  ∀ k n x y, P.isSuspension k n x y →
    Q.isSuspension k n ((f k).app (op ⦋n⦌ₛ) x) ((f (k+1)).app (op ⦋n+1⦌ₛ) y)

variable (hb : P.MapsBase Q f) (hs : P.MapsSuspension Q f)

include hb hs in
private theorem rawMap_relations (j : ℤ) (x : P.rawChains.X j) (hx : x ∈ P.relations j) :
    (P.rawMap Q f).f j x ∈ Q.relations j := by
  rcases hx with ⟨k,n,a,h,ha,rfl⟩ | ⟨k,n,a,b,h,hab,rfl⟩
  · exact Or.inl ⟨k,n,_,h,hb k n a ha,P.rawMap_generator Q f k n j h a⟩
  · exact Or.inr ⟨k,n,_,_,h,hs k n a b hab,by
      rw [map_sub,P.rawMap_generator,P.rawMap_generator]⟩

include hb hs in
private theorem rawMap_relationSubmodule (j : ℤ) :
    P.relationSubmodule j ≤ (Q.relationSubmodule j).comap ((P.rawMap Q f).f j).hom := by
  rw [relationSubmodule,Submodule.span_le]
  rintro x (hx | ⟨y,hy,rfl⟩)
  · exact Submodule.subset_span (Or.inl (P.rawMap_relations Q f hb hs j x hx))
  · have h := ConcreteCategory.congr_hom ((P.rawMap Q f).comm (j+1) j) y
    change ((Q.rawChains.d (j+1) j).hom (((P.rawMap Q f).f (j+1)).hom y)) =
      ((P.rawMap Q f).f j).hom ((P.rawChains.d (j+1) j).hom y) at h
    change ((P.rawMap Q f).f j).hom ((P.rawChains.d (j+1) j).hom y) ∈ Q.relationSubmodule j
    rw [←h]
    exact Submodule.subset_span (Or.inr ⟨_,P.rawMap_relations Q f hb hs (j+1) y hy,rfl⟩)

def stableMap : P.stableChains ⟶ Q.stableChains where
  f j := ModuleCat.ofHom ((P.relationSubmodule j).mapQ (Q.relationSubmodule j)
    ((P.rawMap Q f).f j).hom (by exact P.rawMap_relationSubmodule Q f hb hs j))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (P.relationSubmodule n).mkQ_surjective z
    change (Q.relationSubmodule m).mkQ ((Q.rawChains.d n m).hom (((P.rawMap Q f).f n).hom x)) =
      (Q.relationSubmodule m).mkQ (((P.rawMap Q f).f m).hom ((P.rawChains.d n m).hom x))
    exact congrArg (Q.relationSubmodule m).mkQ (ConcreteCategory.congr_hom ((P.rawMap Q f).comm n m) x)

end

set_option backward.isDefEq.respectTransparency false in
theorem rawMap_id :
    P.rawMap P (fun k => 𝟙 (P.level k)) = 𝟙 P.rawChains := by
  apply Sigma.hom_ext
  intro k
  rw [rawMap_ι,Category.comp_id]
  have h : P.levelChainMap P (fun k => 𝟙 (P.level k)) k = 𝟙 _ := by
    ext1 n
    change (stableRationalFree.{u}).map (𝟙 ((P.level k).obj (op ⦋n⦌ₛ))) = 𝟙 _
    exact (stableRationalFree.{u}).map_id _
  unfold shiftedLevelChainMap
  rw [h,extendMap_id,Category.id_comp]

theorem stableMap_id
    (hb : P.MapsBase P (fun k => 𝟙 (P.level k)))
    (hs : P.MapsSuspension P (fun k => 𝟙 (P.level k))) :
    P.stableMap P (fun k => 𝟙 (P.level k)) hb hs = 𝟙 P.stableChains := by
  ext1 j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (P.relationSubmodule j).mkQ_surjective z
  change (P.relationSubmodule j).mkQ (((P.rawMap P (fun k => 𝟙 (P.level k))).f j).hom x) =
    (P.relationSubmodule j).mkQ x
  rw [P.rawMap_id]
  rfl

variable (Q : RationalStableSemiSimplicialData.{u})
    (f : ∀ k, P.level k ⟶ Q.level k)

variable (R : RationalStableSemiSimplicialData.{u})
    (g : ∀ k, Q.level k ⟶ R.level k)

set_option backward.isDefEq.respectTransparency false in
theorem rawMap_comp :
    P.rawMap R (fun k => f k ≫ g k) = P.rawMap Q f ≫ Q.rawMap R g := by
  apply Sigma.hom_ext
  intro k
  rw [rawMap_ι,←Category.assoc,rawMap_ι,Category.assoc,rawMap_ι]
  have h : P.levelChainMap R (fun k => f k ≫ g k) k =
      P.levelChainMap Q f k ≫ Q.levelChainMap R g k := by
    ext1 n
    change (stableRationalFree.{u}).map ((f k).app (op ⦋n⦌ₛ) ≫ (g k).app (op ⦋n⦌ₛ)) =
      (stableRationalFree.{u}).map ((f k).app (op ⦋n⦌ₛ)) ≫
        (stableRationalFree.{u}).map ((g k).app (op ⦋n⦌ₛ))
    exact (stableRationalFree.{u}).map_comp _ _
  unfold shiftedLevelChainMap
  rw [h,extendMap_comp,Category.assoc]

theorem stableMap_comp
    (hb₁ : P.MapsBase Q f) (hs₁ : P.MapsSuspension Q f)
    (hb₂ : Q.MapsBase R g) (hs₂ : Q.MapsSuspension R g)
    (hb₃ : P.MapsBase R (fun k => f k ≫ g k))
    (hs₃ : P.MapsSuspension R (fun k => f k ≫ g k)) :
    P.stableMap R (fun k => f k ≫ g k) hb₃ hs₃ =
      P.stableMap Q f hb₁ hs₁ ≫ Q.stableMap R g hb₂ hs₂ := by
  ext1 j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (P.relationSubmodule j).mkQ_surjective z
  change (R.relationSubmodule j).mkQ (((P.rawMap R (fun k => f k ≫ g k)).f j).hom x) =
    (R.relationSubmodule j).mkQ (((Q.rawMap R g).f j).hom (((P.rawMap Q f).f j).hom x))
  rw [P.rawMap_comp Q f R g]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem rawDegree_hom_ext (j : ℤ) {X : ModuleCat.{u} ℚ}
    {a b : P.rawChains.X j ⟶ X}
    (h : ∀ (k : ℤ) (n : ℕ) (e : (n:ℤ)-k=j) (x : (P.level k).obj (op ⦋n⦌ₛ)),
      a (P.rawGenerator k n j e x) = b (P.rawGenerator k n j e x)) : a=b := by
  let E := eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) j
  have hc := isColimitOfHasCoproductOfPreservesColimit E P.shiftedLevelChains
  apply hc.hom_ext
  rintro ⟨k⟩
  change (Sigma.ι P.shiftedLevelChains k).f j ≫ a =
    (Sigma.ι P.shiftedLevelChains k).f j ≫ b
  by_cases hk : ∃ n : ℕ, (n:ℤ)-k=j
  · obtain ⟨n,e⟩ := hk
    let i := (P.levelChains k).extendXIso (stableLevelEmbedding k) e
    apply (cancel_epi i.inv).mp
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    exact h k n e x
  · exact ((P.levelChains k).isZero_extend_X (stableLevelEmbedding k) j
      (fun n e => hk ⟨n,e⟩)).eq_of_src _ _

theorem stableDegree_hom_ext (j : ℤ) {X : ModuleCat.{u} ℚ}
    {a b : P.stableChains.X j ⟶ X}
    (h : ∀ (k : ℤ) (n : ℕ) (e : (n:ℤ)-k=j) (x : (P.level k).obj (op ⦋n⦌ₛ)),
      a ((P.relationSubmodule j).mkQ (P.rawGenerator k n j e x)) =
        b ((P.relationSubmodule j).mkQ (P.rawGenerator k n j e x))) :
    a=b := by
  have he : ModuleCat.ofHom (P.relationSubmodule j).mkQ ≫ a =
      ModuleCat.ofHom (P.relationSubmodule j).mkQ ≫ b := P.rawDegree_hom_ext j h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (P.relationSubmodule j).mkQ_surjective z
  exact ConcreteCategory.congr_hom he x

end RationalStableSemiSimplicialData

end Novikov
