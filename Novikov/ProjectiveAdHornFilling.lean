module

public import Novikov.ProjectiveCobordismSpectrum
public import NovikovDefinitions.SemiSimplicialChains
public import Novikov.SurgeryGluing
public import Novikov.SurgeryOddGluing
public import Novikov.SurgeryPairingHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

section Quasi

variable (X : ProjectiveChain (C := C)) (n : ℤ)

theorem quasiSymmetricBoundary_zero :
    quasiSymmetricBoundary d X n (0 : QuasiSymmetricStructure d X n) = 0 := by
  apply Prod.ext
  · exact map_zero _
  · funext s t
    cases s <;> simp [quasiSymmetricBoundary]

theorem quasiSymmetricBoundary_add (p q : QuasiSymmetricStructure d X n) :
    quasiSymmetricBoundary d X n (p+q) =
      quasiSymmetricBoundary d X n p+quasiSymmetricBoundary d X n q := by
  apply Prod.ext
  · exact map_add _ _ _
  · funext s t
    cases s with
    | zero =>
      simp only [quasiSymmetricBoundary,Prod.snd_add,Prod.fst_add,Pi.add_apply,map_add]
      abel
    | succ s =>
      simp only [quasiSymmetricBoundary,Prod.snd_add,Pi.add_apply,map_add,smul_add,smul_sub]
      abel

def quasiSymmetricDifferential :
    QuasiSymmetricStructure d X n →+ QuasiSymmetricStructure d X (n-1) where
  toFun := quasiSymmetricBoundary d X n
  map_zero' := quasiSymmetricBoundary_zero d X n
  map_add' := quasiSymmetricBoundary_add d X n

theorem quasiSymmetricBoundary_zsmul (a : ℤ) (p : QuasiSymmetricStructure d X n) :
    quasiSymmetricBoundary d X n (a • p) = a • quasiSymmetricBoundary d X n p :=
  map_zsmul (quasiSymmetricDifferential d X n) a p

theorem quasiSymmetricBoundary_push {Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (p : QuasiSymmetricStructure d X n) :
    quasiSymmetricBoundary d Y n (quasiSymmetricPush d f n p) =
      quasiSymmetricPush d f (n-1) (quasiSymmetricBoundary d X n p) := by
  apply Prod.ext
  · exact pushPairing_boundary d f n p.1
  · funext s t
    cases s with
    | zero =>
      have ht := t.property
      let q : GradingIndex n := ⟨t.val,by omega⟩
      let q' : GradingIndex ((n+1)-1) := ⟨t.val,by omega⟩
      change -((pairingBoundary d Y (n+1) (pushPairing d f (n+1) (p.2 0))) q' -
        ((pushPairing d f n p.1) q - gradedTranspose d Y n (pushPairing d f n p.1) q)) =
        (pushPairing d f ((n-1)+1) ((quasiSymmetricBoundary d X n p).2 0)) t
      rw [pushPairing_boundary,pushPairing_transpose]
      unfold pushPairing quasiSymmetricBoundary
      simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,comp_sub,sub_comp,comp_neg,neg_comp]
      rfl
    | succ s =>
      have ht := t.property
      let q : GradingIndex (n+(s+1 : ℕ)) := ⟨t.val,by omega⟩
      let q' : GradingIndex ((n+(s+2 : ℕ))-1) := ⟨t.val,by omega⟩
      change orientationSign ((s+2 : ℕ) : ℤ) •
        ((pairingBoundary d Y (n+(s+2 : ℕ)) (pushPairing d f (n+(s+2 : ℕ)) (p.2 (s+1)))) q' -
        ((pushPairing d f (n+(s+1 : ℕ)) (p.2 s)) q +
        orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d Y (n+(s+1 : ℕ))
          (pushPairing d f (n+(s+1 : ℕ)) (p.2 s)) q)) =
        (pushPairing d f ((n-1)+(s+2 : ℕ)) ((quasiSymmetricBoundary d X n p).2 (s+1))) t
      rw [pushPairing_boundary,pushPairing_transpose]
      unfold pushPairing quasiSymmetricBoundary
      simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,comp_sub,sub_comp,comp_add,add_comp,
        zsmul_comp,comp_zsmul]
      rfl

def relativeOfQuasi {Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ)
    (b : SymmetricStructure d X (n-1)) (p : QuasiSymmetricStructure d Y n)
    (h : quasiSymmetricBoundary d Y n p = quasiSymmetricPush d f (n-1) (quasiOfSymmetric d b)) :
    RelativeSymmetricStructure d f n where
  boundaryStructure := b
  leading := p.1
  higher s := orientationSign ((s+1 : ℕ) : ℤ) • p.2 s
  leadingBoundary := congrArg Prod.fst h
  firstBoundary t := by
    have ht := t.property
    let q : GradingIndex ((n-1)+1) := ⟨t.val,by omega⟩
    let q' : GradingIndex ((n+1)-1) := ⟨t.val,by omega⟩
    have he := congrArg (fun a : QuasiSymmetricStructure d Y (n-1) => a.2 0 q) h
    change -((pairingBoundary d Y (n+1) (p.2 0)) q' -
      (p.1 t-gradedTranspose d Y n p.1 t)) = pushPairing d f ((n-1)+1) (b.higher 0) q at he
    change (pairingBoundary d Y (n+1) (orientationSign ((0+1 : ℕ) : ℤ) • p.2 0)) q' =
      pushPairing d f ((n-1)+1) (b.higher 0) q + -(p.1 t-gradedTranspose d Y n p.1 t)
    rw [show orientationSign ((0+1:ℕ):ℤ) = -1 by decide,map_zsmul]
    simp only [Pi.smul_apply,neg_one_zsmul]
    rw [← he]
    abel
  higherBoundary s t := by
    have ht := t.property
    let q : GradingIndex ((n-1)+(s+2 : ℕ)) := ⟨t.val,by omega⟩
    let q' : GradingIndex ((n+(s+2 : ℕ))-1) := ⟨t.val,by omega⟩
    have he := congrArg (fun a : QuasiSymmetricStructure d Y (n-1) => a.2 (s+1) q) h
    change orientationSign ((s+2 : ℕ):ℤ) •
      ((pairingBoundary d Y (n+(s+2 : ℕ)) (p.2 (s+1))) q' -
      (p.2 s t + orientationSign ((s+2 : ℕ):ℤ) • gradedTranspose d Y (n+(s+1 : ℕ)) (p.2 s) t)) =
      pushPairing d f ((n-1)+(s+2 : ℕ)) (b.higher (s+1)) q at he
    change (pairingBoundary d Y (n+(s+2 : ℕ)) (orientationSign ((s+2 : ℕ):ℤ) • p.2 (s+1))) q' =
      pushPairing d f ((n-1)+(s+2 : ℕ)) (b.higher (s+1)) q +
      -((orientationSign ((s+1 : ℕ):ℤ) • p.2 s) t + orientationSign ((s+2 : ℕ):ℤ) •
        gradedTranspose d Y (n+(s+1 : ℕ)) (orientationSign ((s+1 : ℕ):ℤ) • p.2 s) t)
    simp only [map_zsmul,Pi.smul_apply,smul_smul,orientationSign_adjacent_mul,neg_one_zsmul]
    rw [← he,smul_sub,smul_add,smul_smul,orientationSign_sq,one_smul]
    rw [show orientationSign ((s+2 : ℕ):ℤ) = -orientationSign ((s+1 : ℕ):ℤ) by
      rw [show ((s+2 : ℕ):ℤ) = ((s+1 : ℕ):ℤ)+1 by omega,orientationSign_succ],neg_smul,neg_smul]
    abel

theorem quasiOfRelative_relativeOfQuasi {Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ)
    (b : SymmetricStructure d X (n-1)) (p : QuasiSymmetricStructure d Y n)
    (h : quasiSymmetricBoundary d Y n p = quasiSymmetricPush d f (n-1) (quasiOfSymmetric d b)) :
    quasiOfRelative d (relativeOfQuasi d X f n b p h) = p := by
  apply Prod.ext
  · rfl
  · funext s
    change orientationSign ((s+1 : ℕ):ℤ) • (orientationSign ((s+1 : ℕ):ℤ) • p.2 s) = p.2 s
    rw [smul_smul,orientationSign_sq,one_smul]

end Quasi

section AdIncidence

variable {X Y : ProjectiveChain (C:=C)} {a b : ℤ}

theorem quasiSymmetricPush_cast (f : X ⟶ Y) (e : a=b) (p : QuasiSymmetricStructure d X a) :
    quasiSymmetricPush d f b (cast (congrArg (QuasiSymmetricStructure d X) e) p) =
      cast (congrArg (QuasiSymmetricStructure d Y) e) (quasiSymmetricPush d f a p) := by
  subst b
  rfl

theorem projectiveAdBoundaryPairing_push {S : SemiSimplexCategory} {k : ℤ} (A : ProjectiveAdData d k S)
    (c c' : Cocone (projectiveAdBoundaryDiagram d A)) (f : c.pt ⟶ c'.pt)
    (hf : ∀ E, c.ι.app E ≫ f = c'.ι.app E) :
    quasiSymmetricPush d f ((S.len:ℤ)-k-1) (projectiveAdBoundaryPairing d A c) =
      projectiveAdBoundaryPairing d A c' := by
  by_cases h : 0 < S.len
  · simp only [projectiveAdBoundaryPairing,dite_eq_left h,map_sum,map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have he : ((projectiveAdFacet S h i).obj.left.len:ℤ)-k = (S.len:ℤ)-k-1 := by
      have hh := projectiveAdFacet_length S h i
      omega
    unfold projectiveAdBoundaryFacetTerm
    rw [quasiSymmetricPush_cast d f he,← quasiSymmetricPush_comp,hf]
  · simp only [projectiveAdBoundaryPairing,dite_eq_right h,map_zero]

theorem projectiveAdTopPairing_boundary [HasFiniteBiproducts C] {k : ℤ} {S : SemiSimplexCategory}
    (A : ProjectiveAdData d k S) (hA : projectiveAdTopPoincare d A) :
    quasiSymmetricBoundary d _ ((S.len:ℤ)-k) (A.pairing (projectiveAdTop S)) =
      projectiveAdBoundaryPairing d A (projectiveAdBoundaryCocone d A) := by
  obtain ⟨c,hc,_,_,p,hb,hp,_⟩ := hA
  rw [← hp,quasiSymmetricBoundary_ofRelative,hb]
  exact projectiveAdBoundaryPairing_push d A c _ _ (hc.fac _)

end AdIncidence


section HornFaces

def hornFaces (S : SemiSimplexCategory) (i : Fin (S.len+1)) : ObjectProperty (Over S) :=
  fun E => ∃ j : Fin (S.len+1), j ≠ i ∧ j ∉ Set.range (SemiSimplexCategory.homEquiv E.hom)

theorem hornFaces_downward {S : SemiSimplexCategory} {i : Fin (S.len+1)}
    {E F : Over S} (f : E ⟶ F) (hF : hornFaces S i F) : hornFaces S i E := by
  obtain ⟨j,hji,hj⟩ := hF
  refine ⟨j,hji,?_⟩
  rintro ⟨a,ha⟩
  apply hj
  refine ⟨SemiSimplexCategory.homEquiv f.left a,?_⟩
  have h := congrArg SemiSimplexCategory.homEquiv (Over.w f)
  rw [SemiSimplexCategory.homEquiv_comp] at h
  exact (congrArg (fun e => e a) h).trans ha

theorem hornFaces_proper {S : SemiSimplexCategory} {i : Fin (S.len+1)}
    {E : Over S} (hE : hornFaces S i E) : properSimplexFaces S E := by
  obtain ⟨j,_,hj⟩ := hE
  let f := SemiSimplexCategory.homEquiv E.hom
  have hcard := Fintype.card_lt_of_injective_not_surjective f f.injective (fun h => hj (h j))
  simpa [properSimplexFaces] using hcard

theorem hornFaces_facet {S : SemiSimplexCategory} (h : 0 < S.len)
    {i j : Fin (S.len+1)} (hj : j ≠ i) : hornFaces S i (projectiveAdFacet S h j).obj := by
  refine ⟨j,hj,?_⟩
  rcases S with ⟨m⟩
  cases m with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ m =>
    change j ∉ Set.range (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm
      (Fin.succAboveOrderEmb j)))
    rw [Equiv.apply_symm_apply]
    rintro ⟨a,ha⟩
    exact Fin.succAbove_ne j a ha

abbrev hornFaceDiagramFunctor {S : SemiSimplexCategory} {i : Fin (S.len+1)}
    (E : (hornFaces S i).FullSubcategory) : Over E.obj.left ⥤ (hornFaces S i).FullSubcategory :=
  ObjectProperty.lift _ (Over.map E.obj.hom) (fun F => hornFaces_downward
    (Over.homMk F.hom (by rfl)) E.property)

theorem semiSimplexOver_eq_of_range_eq {S : SemiSimplexCategory} {E F : Over S}
    (h : Set.range (SemiSimplexCategory.homEquiv E.hom) =
      Set.range (SemiSimplexCategory.homEquiv F.hom)) : E=F := by
  have he : E.left.len=F.left.len := by
    let a := SemiSimplexCategory.homEquiv E.hom
    let b := SemiSimplexCategory.homEquiv F.hom
    let e := (Equiv.ofInjective a a.injective).trans
      ((Set.equivOfEq h).trans (Equiv.ofInjective b b.injective).symm)
    have hh := Fintype.card_congr e
    simpa using hh
  rcases E with ⟨⟨m⟩,r,a⟩
  rcases F with ⟨⟨n⟩,s,b⟩
  change m=n at he
  subst n
  have hab : a=b :=
    SemiSimplexCategory.homEquiv.injective (OrderEmbedding.range_eq_iff.mp h)
  subst b
  cases r
  cases s
  rfl

theorem semiSimplexOver_top_range (S : SemiSimplexCategory) :
    Set.range (SemiSimplexCategory.homEquiv (projectiveAdTop S).hom) = Set.univ := by
  change Set.range (SemiSimplexCategory.homEquiv (𝟙 S)) = Set.univ
  rw [SemiSimplexCategory.homEquiv_id]
  exact Set.range_id

theorem projectiveAdFacet_range (S : SemiSimplexCategory) (h : 0 < S.len)
    (i : Fin (S.len+1)) :
    Set.range (SemiSimplexCategory.homEquiv (projectiveAdFacet S h i).obj.hom) = {i}ᶜ := by
  rcases S with ⟨m⟩
  cases m with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ m =>
    change Set.range (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm
      (Fin.succAboveOrderEmb i))) = _
    rw [Equiv.apply_symm_apply]
    exact Fin.range_succAboveOrderEmb i

theorem hornFaces_complement (S : SemiSimplexCategory) (h : 0 < S.len)
    (i : Fin (S.len+1)) (E : Over S) :
    ¬ hornFaces S i E ↔ E = projectiveAdTop S ∨ E = (projectiveAdFacet S h i).obj := by
  constructor
  · intro hn
    have hr (j : Fin (S.len+1)) (hj : j ≠ i) :
        j ∈ Set.range (SemiSimplexCategory.homEquiv E.hom) := by
      by_contra he
      exact hn ⟨j,hj,he⟩
    by_cases hi : i ∈ Set.range (SemiSimplexCategory.homEquiv E.hom)
    · left
      apply semiSimplexOver_eq_of_range_eq
      rw [semiSimplexOver_top_range]
      apply Set.eq_univ_of_forall
      intro j
      by_cases hj : j=i
      · rwa [hj]
      · exact hr j hj
    · right
      apply semiSimplexOver_eq_of_range_eq
      rw [projectiveAdFacet_range]
      ext j
      change j ∈ Set.range (SemiSimplexCategory.homEquiv E.hom) ↔ j ≠ i
      constructor
      · intro hj he
        exact hi (he ▸ hj)
      · exact hr j
  · rintro (rfl|rfl) ⟨j,hji,hj⟩
    · rw [semiSimplexOver_top_range] at hj
      exact hj (Set.mem_univ j)
    · rw [projectiveAdFacet_range] at hj
      exact hj hji

theorem hornFaces_not_top (S : SemiSimplexCategory) (i : Fin (S.len+1)) :
    ¬ hornFaces S i (projectiveAdTop S) := by
  rintro ⟨j,_,hj⟩
  rw [semiSimplexOver_top_range] at hj
  exact hj (Set.mem_univ j)

theorem hornFaces_not_missingFacet (S : SemiSimplexCategory) (h : 0< S.len)
    (i : Fin (S.len+1)) : ¬ hornFaces S i (projectiveAdFacet S h i).obj :=
  (hornFaces_complement S h i _).mpr (Or.inr rfl)

end HornFaces

section HornData

variable {S : SemiSimplexCategory} {i : Fin (S.len+1)} {k : ℤ}

structure ProjectiveHornData (k : ℤ) (S : SemiSimplexCategory) (i : Fin (S.len+1)) where
  chain : (hornFaces S i).FullSubcategory ⥤ ProjectiveChain (C := C)
  pairing : ∀ E : (hornFaces S i).FullSubcategory,
    QuasiSymmetricStructure d (chain.obj E) ((E.obj.left.len : ℤ)-k)

def ProjectiveHornData.restrictFace (A : ProjectiveHornData d k S i)
    (E : (hornFaces S i).FullSubcategory) : ProjectiveAdData d k E.obj.left where
  chain := hornFaceDiagramFunctor E ⋙ A.chain
  pairing F := A.pairing ((hornFaceDiagramFunctor E).obj F)

def ProjectiveAdData.toHorn (A : ProjectiveAdData d k S) (i : Fin (S.len+1)) :
    ProjectiveHornData d k S i where
  chain := (hornFaces S i).ι ⋙ A.chain
  pairing E := A.pairing E.obj

theorem ProjectiveAdData.toHorn_restrictFace (A : ProjectiveAdData d k S)
    (E : (hornFaces S i).FullSubcategory) :
    (A.toHorn d i).restrictFace d E = A.restrict d E.obj.hom := by
  cases A
  rfl

variable [HasFiniteBiproducts C]

def ProjectiveHornData.IsHorn (A : ProjectiveHornData d k S i) : Prop :=
  ∀ E : (hornFaces S i).FullSubcategory, (A.restrictFace d E).IsAd d

abbrev ProjectiveHorn (k : ℤ) (S : SemiSimplexCategory) (i : Fin (S.len+1)) :=
  {A : ProjectiveHornData d k S i // A.IsHorn d}

def projectiveHornRestriction (A : ProjectiveAd d k S) (i : Fin (S.len+1)) :
    ProjectiveHorn d k S i :=
  ⟨A.val.toHorn d i,fun E => by
    rw [ProjectiveAdData.toHorn_restrictFace]
    exact A.property.restrict d E.obj.hom⟩

end HornData

section SplitChainQuotient

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  [IsIdempotentComplete V]

structure SplitChainQuotient {X Y : ChainComplex V ℤ} (f : X ⟶ Y) where
  quotient : ChainComplex V ℤ
  projection : Y ⟶ quotient
  split : Novikov.DegreewiseSplit f projection

def splitChainQuotient {X Y : ChainComplex V ℤ} (f : X ⟶ Y)
    (hf : ∀ i : ℤ, IsSplitMono (f.f i)) : SplitChainQuotient f := by
  let r (i : ℤ) : Y.X i ⟶ X.X i := @retraction _ _ _ _ (f.f i) (hf i)
  have hr (i : ℤ) : f.f i ≫ r i = 𝟙 _ := @IsSplitMono.id _ _ _ _ (f.f i) (hf i)
  let p (i : ℤ) : Y.X i ⟶ Y.X i := 𝟙 _ - r i ≫ f.f i
  have hp (i : ℤ) : p i ≫ p i = p i := by
    dsimp [p]
    rw [sub_comp,Category.id_comp,comp_sub,Category.comp_id]
    have he : (r i ≫ f.f i) ≫ (r i ≫ f.f i) = r i ≫ f.f i := by
      rw [Category.assoc,← Category.assoc (f.f i) (r i),hr,Category.id_comp]
    rw [he,sub_self,sub_zero]
  choose Z j q hjq hqj using fun i => IsIdempotentComplete.idempotents_split (Y.X i) (p i) (hp i)
  have hfj (i : ℤ) : f.f i ≫ q i = 0 := by
    have h0 : f.f i ≫ p i = 0 := by
      dsimp [p]
      rw [comp_sub,Category.comp_id,← Category.assoc,hr,Category.id_comp,sub_self]
    calc
      f.f i ≫ q i = f.f i ≫ (q i ≫ j i) ≫ q i := by
        rw [Category.assoc (q i),hjq,Category.comp_id]
      _ = 0 := by rw [hqj,← Category.assoc,h0,zero_comp]
  have hjr (i : ℤ) : j i ≫ r i = 0 := by
    have h0 : p i ≫ r i=0 := by
      dsimp [p]
      rw [sub_comp,Category.id_comp,Category.assoc,hr,Category.comp_id,sub_self]
    calc
      j i ≫ r i = (j i ≫ q i) ≫ (j i ≫ r i) := by rw [hjq,Category.id_comp]
      _ = j i ≫ (q i ≫ j i) ≫ r i := by simp only [Category.assoc]
      _ = 0 := by rw [hqj,h0,comp_zero]
  have hcomm (a b : ℤ) : q a ≫ (j a ≫ Y.d a b ≫ q b) = Y.d a b ≫ q b := by
    rw [← Category.assoc (q a) (j a),hqj]
    dsimp [p]
    rw [sub_comp,Category.id_comp,Category.assoc,← Category.assoc (f.f a),f.comm,
      Category.assoc,hfj,comp_zero,comp_zero,sub_zero]
  let Q : ChainComplex V ℤ :=
    { X := Z
      d a b := j a ≫ Y.d a b ≫ q b
      shape a b h := by rw [Y.shape a b h,zero_comp,comp_zero]
      d_comp_d' a b c _ _ := by
        rw [Category.assoc,Category.assoc,hcomm,← Category.assoc (Y.d a b),
          Y.d_comp_d,zero_comp,comp_zero] }
  let π : Y ⟶ Q :=
    { f := q
      comm' a b _ := hcomm a b }
  exact
    { quotient := Q
      projection := π
      split :=
        { retract := r
          sectionHom := j
          inclusion_retract := hr
          section_projection := hjq
          inclusion_projection := hfj
          section_retract := hjr
          split_identity := fun i => by
            change r i ≫ f.f i + q i ≫ j i = _
            rw [hqj]
            dsimp [p]
            abel } }

def splitChainQuotient_isCokernel {X Y : ChainComplex V ℤ} {f : X ⟶ Y}
    (Q : SplitChainQuotient f) :
    IsColimit (CokernelCofork.ofπ (f := f) Q.projection (by
      apply HomologicalComplex.Hom.ext
      funext i
      exact Q.split.inclusion_projection i)) := by
  let c : CokernelCofork f := CokernelCofork.ofπ Q.projection (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact Q.split.inclusion_projection i)
  let desc (s : CokernelCofork f) : Q.quotient ⟶ s.pt :=
    { f i := Q.split.sectionHom i ≫ s.π.f i
      comm' i j _ := by
        have hz (i : ℤ) : f.f i ≫ s.π.f i = 0 :=
          congrArg (fun u : X ⟶ s.pt => u.f i) s.condition
        change (Q.split.sectionHom i ≫ s.π.f i) ≫ s.pt.d i j =
          Q.quotient.d i j ≫ Q.split.sectionHom j ≫ s.π.f j
        rw [Category.assoc,s.π.comm,← Category.assoc,Q.split.section_d,add_comp,
          Category.assoc,hz,comp_zero,zero_add]
        exact Category.assoc _ _ _ }
  refine CategoryTheory.Limits.isColimitAux c desc ?_ ?_
  · intro s
    apply HomologicalComplex.Hom.ext
    funext i
    change Q.projection.f i ≫ Q.split.sectionHom i ≫ s.π.f i = s.π.f i
    have hz : f.f i ≫ s.π.f i=0 := congrArg (fun u : X ⟶ s.pt => u.f i) s.condition
    have hh := congrArg (fun a : Y.X i ⟶ Y.X i => a ≫ s.π.f i) (Q.split.split_identity i)
    rw [add_comp,Category.assoc,hz,comp_zero,zero_add,Category.id_comp] at hh
    simpa only [Category.assoc] using hh
  · intro s m hm
    apply HomologicalComplex.Hom.ext
    funext i
    have he : Q.projection.f i ≫ m.f i = s.π.f i :=
      congrArg (fun u : Y ⟶ s.pt => u.f i) hm
    change m.f i = Q.split.sectionHom i ≫ s.π.f i
    rw [← he,← Category.assoc,Q.split.section_projection,Category.id_comp]

end SplitChainQuotient

section SplitPushout

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
  [IsIdempotentComplete V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {L A B : ChainComplex V ℤ} (f : L ⟶ A) (g : L ⟶ B)

def splitPushoutRelation : L ⟶ Novikov.binaryChain A B :=
  f ≫ Novikov.binaryChainInl A B - g ≫ Novikov.binaryChainInr A B

omit [IsIdempotentComplete V] in
theorem splitPushoutRelation_split (hf : ∀ i : ℤ,IsSplitMono (f.f i)) (i : ℤ) :
    IsSplitMono ((splitPushoutRelation f g).f i) := by
  let r := @retraction _ _ _ _ (f.f i) (hf i)
  refine ⟨⟨biprod.fst ≫ r,?_⟩⟩
  change (f.f i ≫ biprod.inl - g.f i ≫ biprod.inr) ≫ biprod.fst ≫ r = 𝟙 _
  rw [sub_comp,Category.assoc,Category.assoc,biprod.inl_fst_assoc,biprod.inr_fst_assoc,
    zero_comp,comp_zero,sub_zero]
  exact @IsSplitMono.id _ _ _ _ (f.f i) (hf i)

def splitPushoutQuotient (hf : ∀ i : ℤ,IsSplitMono (f.f i)) : SplitChainQuotient (splitPushoutRelation f g) :=
  splitChainQuotient (splitPushoutRelation f g) (splitPushoutRelation_split f g hf)

abbrev splitPushoutCocone (hf : ∀ i : ℤ,IsSplitMono (f.f i)) : PushoutCocone f g :=
  let Q := splitPushoutQuotient f g hf
  PushoutCocone.mk
    (Novikov.binaryChainInl A B ≫ Q.projection)
    (Novikov.binaryChainInr A B ≫ Q.projection)
    (by
      have hz : splitPushoutRelation f g ≫ Q.projection = 0 := by
        apply HomologicalComplex.Hom.ext
        funext i
        exact Q.split.inclusion_projection i
      unfold splitPushoutRelation at hz
      rw [sub_comp] at hz
      simpa only [Category.assoc] using sub_eq_zero.mp hz)

def splitPushoutCocone_isColimit (hf : ∀ i : ℤ,IsSplitMono (f.f i)) :
    IsColimit (splitPushoutCocone f g hf) := by
  let Q := splitPushoutQuotient f g hf
  let c := splitPushoutCocone f g hf
  let hc := splitChainQuotient_isCokernel Q
  let desc (s : PushoutCocone f g) : c.pt ⟶ s.pt := by
    let T := Novikov.binaryChainDesc s.inl s.inr
    have ht : splitPushoutRelation f g ≫ T = 0 := by
      unfold splitPushoutRelation
      rw [sub_comp,Category.assoc,Category.assoc,Novikov.binaryChainInl_desc,
        Novikov.binaryChainInr_desc,s.condition,sub_self]
    exact hc.desc (CokernelCofork.ofπ T ht)
  have hdesc (s : PushoutCocone f g) :
      Q.projection ≫ desc s = Novikov.binaryChainDesc s.inl s.inr := hc.fac _ WalkingParallelPair.one
  refine PushoutCocone.isColimitAux c desc (fun s => ?_) (fun s => ?_) (fun s m h => ?_)
  · change (Novikov.binaryChainInl A B ≫ Q.projection) ≫ desc s = s.inl
    rw [Category.assoc,hdesc,Novikov.binaryChainInl_desc]
  · change (Novikov.binaryChainInr A B ≫ Q.projection) ≫ desc s = s.inr
    rw [Category.assoc,hdesc,Novikov.binaryChainInr_desc]
  · have h₁ : c.inl ≫ m=s.inl := h WalkingSpan.left
    have h₂ : c.inr ≫ m=s.inr := h WalkingSpan.right
    apply Cofork.IsColimit.hom_ext hc
    change Q.projection ≫ m=Q.projection ≫ desc s
    rw [hdesc]
    apply HomologicalComplex.Hom.ext
    funext i
    apply biprod.hom_ext'
    · change biprod.inl ≫ Q.projection.f i ≫ m.f i = _
      have hh := congrArg (fun h : A ⟶ s.pt => h.f i)
        (h₁.trans (Novikov.binaryChainInl_desc s.inl s.inr).symm)
      change (biprod.inl ≫ Q.projection.f i) ≫ m.f i =
        biprod.inl ≫ (Novikov.binaryChainDesc s.inl s.inr).f i at hh
      exact (Category.assoc _ _ _).symm.trans hh
    · change biprod.inr ≫ Q.projection.f i ≫ m.f i = _
      have hh := congrArg (fun h : B ⟶ s.pt => h.f i)
        (h₂.trans (Novikov.binaryChainInr_desc s.inl s.inr).symm)
      change (biprod.inr ≫ Q.projection.f i) ≫ m.f i =
        biprod.inr ≫ (Novikov.binaryChainDesc s.inl s.inr).f i at hh
      exact (Category.assoc _ _ _).symm.trans hh

theorem splitPushoutCocone_inr_split (hf : ∀ i : ℤ,IsSplitMono (f.f i)) (i : ℤ) :
    IsSplitMono ((splitPushoutCocone f g hf).inr.f i) := by
  let Q := splitPushoutQuotient f g hf
  let r := @retraction _ _ _ _ (f.f i) (hf i)
  let T : (Novikov.binaryChain A B).X i ⟶ B.X i :=
    biprod.fst ≫ r ≫ g.f i + biprod.snd
  have ht : (splitPushoutRelation f g).f i ≫ T=0 := by
    change (f.f i ≫ biprod.inl-g.f i ≫ biprod.inr) ≫
      (biprod.fst ≫ r ≫ g.f i+biprod.snd)=0
    rw [sub_comp,comp_add,comp_add]
    simp only [Category.assoc,biprod.inl_fst_assoc,biprod.inr_fst_assoc,
      biprod.inl_snd,biprod.inr_snd,Category.comp_id,comp_zero,zero_comp,add_zero,zero_add]
    rw [← Category.assoc (f.f i) r,@IsSplitMono.id _ _ _ _ (f.f i) (hf i),Category.id_comp,sub_self]
  have hq : Q.projection.f i ≫ Q.split.sectionHom i ≫ T=T := by
    have he := congrArg (fun a : (Novikov.binaryChain A B).X i ⟶ _ => a ≫ T)
      (Q.split.split_identity i)
    rw [add_comp,Category.assoc,ht,comp_zero,zero_add,Category.id_comp] at he
    simpa only [Category.assoc] using he
  refine ⟨⟨Q.split.sectionHom i ≫ T,?_⟩⟩
  change (biprod.inr ≫ Q.projection.f i) ≫ Q.split.sectionHom i ≫ T=𝟙 _
  rw [Category.assoc,hq]
  unfold T
  rw [comp_add,biprod.inr_fst_assoc,biprod.inr_snd,zero_comp,zero_add]

end SplitPushout

section PairingKernel

variable {X Y : ProjectiveChain (C := C)}

theorem pairingBoundaryNext_push (f : X ⟶ Y) (n : ℤ)
    (p : GradedPairing d X (n+1)) :
    pairingBoundaryNext d Y n (pushPairing d f (n+1) p) =
      pushPairing d f n (pairingBoundaryNext d X n p) := by
  funext q
  have hq := q.property
  exact congrFun (pushPairing_boundary d f (n+1) p) ⟨q.val,by omega⟩

theorem pairingKernel_cycle_boundary (e : HomotopyEquiv X Y)
    (he : e.inv ≫ e.hom = 𝟙 Y) (n : ℤ)
    (p : GradedPairing d X n)
    (hp : pairingBoundary d X n p=0) (h : pushPairing d e.hom n p=0) :
    ∃ q : GradedPairing d X (n+1),
      pairingBoundaryNext d X n q=p ∧ pushPairing d e.hom (n+1) q=0 := by
  let b := pushPairingDifference d n p hp e.homotopyHomInvId.symm
  have hb : pairingBoundaryNext d X n b=p := by
    rw [show b=pushPairingDifference d n p hp e.homotopyHomInvId.symm from rfl,
      pushPairingDifference_boundary,pushPairing_id,pushPairing_comp,h,map_zero,sub_zero]
  refine ⟨b-pushPairing d e.inv (n+1) (pushPairing d e.hom (n+1) b),?_,?_⟩
  · rw [map_sub,pairingBoundaryNext_push,pairingBoundaryNext_push,hb,h,map_zero,sub_zero]
  · rw [map_sub,← pushPairing_comp,he,pushPairing_id,sub_self]

end PairingKernel

section IndexedPairing

variable (X : ProjectiveChain (C := C)) (n : ℤ)

def pairingStepBoundary (m : ℕ) :
    GradedPairing d X (n+(m+1 : ℕ)) →+ GradedPairing d X (n+m) where
  toFun p q := pairingBoundary d X (n+(m+1 : ℕ)) p ⟨q.val,by have h := q.property; omega⟩
  map_zero' := by funext q; exact congrFun (map_zero (pairingBoundary d X (n+(m+1 : ℕ)))) _
  map_add' p q := by funext r; exact congrFun (map_add (pairingBoundary d X (n+(m+1 : ℕ))) p q) _

theorem pairingStepBoundary_transpose (m : ℕ) (p : GradedPairing d X (n+(m+1 : ℕ))) :
    pairingStepBoundary d X n m (gradedTranspose d X (n+(m+1 : ℕ)) p) =
      gradedTranspose d X (n+m) (pairingStepBoundary d X n m p) := by
  funext q
  have hq := q.property
  exact congrFun (pairingBoundary_transpose d X (n+(m+1 : ℕ)) p) ⟨q.val,by omega⟩

theorem pairingBoundary_cycle_of_step_zero (m : ℕ)
    (p : GradedPairing d X (n+(m+1 : ℕ))) (hp : pairingStepBoundary d X n m p=0) :
    pairingBoundary d X (n+(m+1 : ℕ)) p=0 := by
  funext q
  have hq := q.property
  exact congrFun hp ⟨q.val,by omega⟩

def quasiComponent (p : QuasiSymmetricStructure d X n) (m : ℕ) :
    GradedPairing d X (n+m) :=
  match m with
  | 0 => fun q => p.1 ⟨q.val,by have h := q.property; omega⟩
  | s+1 => p.2 s

theorem quasiComponent_push {Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (p : QuasiSymmetricStructure d X n) (m : ℕ) :
    quasiComponent d Y n (quasiSymmetricPush d f n p) m =
      pushPairing d f (n+m) (quasiComponent d X n p m) := by
  cases m <;> rfl

theorem quasiComponent_zero :
    ∀ m, quasiComponent d X n (0 : QuasiSymmetricStructure d X n) m=0 := by
  intro m
  cases m <;> rfl

theorem quasiComponent_leading_cycle (p : QuasiSymmetricStructure d X n)
    (h : quasiSymmetricBoundary d X n p=0) :
    pairingBoundary d X (n+(0:ℕ)) (quasiComponent d X n p 0)=0 := by
  funext t
  have ht := t.property
  exact congrFun (congrArg Prod.fst h) ⟨t.val,by omega⟩

theorem quasiComponent_cycle_succ (p : QuasiSymmetricStructure d X n)
    (h : quasiSymmetricBoundary d X n p=0) (m : ℕ) :
    pairingStepBoundary d X n m (quasiComponent d X n p (m+1)) =
      quasiComponent d X n p m +
        orientationSign ((m+1 : ℕ):ℤ) • gradedTranspose d X (n+m) (quasiComponent d X n p m) := by
  funext t
  have ht := t.property
  cases m with
  | zero =>
    let q : GradingIndex (n-1+(0+1:ℕ)) := ⟨t.val,by omega⟩
    let r : GradingIndex n := ⟨t.val,by omega⟩
    let r' : GradingIndex ((n+1)-1) := ⟨t.val,by omega⟩
    have he := congrArg (fun z : QuasiSymmetricStructure d X (n-1) => z.2 0 q) h
    change -((pairingBoundary d X (n+1) (p.2 0)) r' -
      (p.1 r - gradedTranspose d X n p.1 r)) = 0 at he
    have he' := sub_eq_zero.mp (neg_eq_zero.mp he)
    change (pairingBoundary d X (n+1) (p.2 0)) r' =
      p.1 r + orientationSign ((0+1:ℕ):ℤ) •
      (gradedTranspose d X (n+(0:ℕ)) (quasiComponent d X n p 0)) t
    rw [show orientationSign ((0+1:ℕ):ℤ) = -1 by decide,neg_one_zsmul,← sub_eq_add_neg]
    exact he'
  | succ m =>
    let q : GradingIndex (n-1+(m+1+1:ℕ)) := ⟨t.val,by omega⟩
    let r' : GradingIndex ((n+(m+2:ℕ))-1) := ⟨t.val,by omega⟩
    have he := congrArg (fun z : QuasiSymmetricStructure d X (n-1) => z.2 (m+1) q) h
    change orientationSign ((m+2:ℕ):ℤ) •
      ((pairingBoundary d X (n+(m+2:ℕ)) (p.2 (m+1))) r' -
        (p.2 m t+orientationSign ((m+2:ℕ):ℤ) • gradedTranspose d X (n+(m+1:ℕ)) (p.2 m) t))=0 at he
    exact sub_eq_zero.mp (orientationSign_smul_eq_zero _ _ he)

end IndexedPairing

section QuasiKernel

variable {X Y : ProjectiveChain (C := C)}
    (e : HomotopyEquiv X Y) (he : e.inv ≫ e.hom=𝟙 Y) (n : ℤ)

include he in
theorem pairingKernel_step_boundary (m : ℕ) (p : GradedPairing d X (n+m))
    (hp : pairingBoundary d X (n+m) p=0) (h : pushPairing d e.hom (n+m) p=0) :
    ∃ q : GradedPairing d X (n+(m+1 : ℕ)),
      pairingStepBoundary d X n m q=p ∧ pushPairing d e.hom (n+(m+1 : ℕ)) q=0 := by
  obtain ⟨q,hq,hpush⟩ := pairingKernel_cycle_boundary d e he (n+m) p hp h
  let r : GradedPairing d X (n+(m+1 : ℕ)) := fun t =>
    q ⟨t.val,by have ht := t.property; omega⟩
  refine ⟨r,?_,?_⟩
  · funext t
    exact congrFun hq t
  · funext t
    exact congrFun hpush ⟨t.val,by have ht := t.property; omega⟩

def pairingKernelChoose (m : ℕ) (p : GradedPairing d X (n+m)) :
    GradedPairing d X (n+(m+1 : ℕ)) :=
  if h : pairingBoundary d X (n+m) p=0 ∧ pushPairing d e.hom (n+m) p=0 then
    Classical.choose (pairingKernel_step_boundary d e he n m p h.1 h.2)
  else 0

theorem pairingKernelChoose_spec (m : ℕ) (p : GradedPairing d X (n+m))
    (hp : pairingBoundary d X (n+m) p=0) (h : pushPairing d e.hom (n+m) p=0) :
    pairingStepBoundary d X n m (pairingKernelChoose d e he n m p)=p ∧
      pushPairing d e.hom (n+(m+1 : ℕ)) (pairingKernelChoose d e he n m p)=0 := by
  rw [pairingKernelChoose,dite_eq_left ⟨hp,h⟩]
  exact Classical.choose_spec (pairingKernel_step_boundary d e he n m p hp h)

def quasiKernelRec (p : QuasiSymmetricStructure d X n) (m : ℕ) :
    GradedPairing d X (n+(m+1 : ℕ)) := match m with
  | 0 => pairingKernelChoose d e he n 0 (quasiComponent d X n p 0)
  | m+1 =>
    let q := quasiKernelRec p m
    pairingKernelChoose d e he n (m+1)
      (q + orientationSign ((m+1 : ℕ):ℤ) • gradedTranspose d X (n+(m+1 : ℕ)) q +
        orientationSign ((m+1 : ℕ):ℤ) • quasiComponent d X n p (m+1))

def quasiKernelTarget (p : QuasiSymmetricStructure d X n) (m : ℕ) :
    GradedPairing d X (n+m) := match m with
  | 0 => quasiComponent d X n p 0
  | m+1 =>
    let q := quasiKernelRec d e he n p m
    q + orientationSign ((m+1 : ℕ):ℤ) • gradedTranspose d X (n+(m+1 : ℕ)) q +
      orientationSign ((m+1 : ℕ):ℤ) • quasiComponent d X n p (m+1)

theorem quasiKernelRec_eq_choose (p : QuasiSymmetricStructure d X n) (m : ℕ) :
    quasiKernelRec d e he n p m =
      pairingKernelChoose d e he n m (quasiKernelTarget d e he n p m) := by
  cases m <;> rfl

theorem alternatingPairingRec_cancel {T : Type*} [AddCommGroup T] (t : T →+ T)
    (ht : ∀ x, t (t x)=x) (a b : ℤ) (hab : b=-a) (ha : a*a=1)
    (x y : T) :
    (x+a • t x+a • y)+b • t (x+a • t x+a • y)+b • (y+b • t y)=0 := by
  have hab' : b*a = -1 := by rw [hab,neg_mul,ha]
  have hb : b*b=1 := by rw [hab,neg_mul_neg,ha]
  simp only [map_add,map_zsmul,ht,smul_add,smul_smul,hab',hb,one_smul,neg_one_zsmul]
  simp only [hab,neg_smul]
  abel

theorem quasiKernelRec_spec (p : QuasiSymmetricStructure d X n)
    (hp : quasiSymmetricBoundary d X n p=0)
    (h : quasiSymmetricPush d e.hom n p=0) (m : ℕ) :
    pairingStepBoundary d X n m (quasiKernelRec d e he n p m) =
        quasiKernelTarget d e he n p m ∧
      pushPairing d e.hom (n+(m+1 : ℕ)) (quasiKernelRec d e he n p m)=0 := by
  have hpush (j : ℕ) :
      pushPairing d e.hom (n+j) (quasiComponent d X n p j)=0 := by
    rw [← quasiComponent_push,h,quasiComponent_zero]
  induction m with
  | zero =>
    rw [quasiKernelRec_eq_choose]
    exact pairingKernelChoose_spec d e he n 0 _ (quasiComponent_leading_cycle d X n p hp) (hpush 0)
  | succ m ih =>
    rw [quasiKernelRec_eq_choose]
    apply pairingKernelChoose_spec
    · apply pairingBoundary_cycle_of_step_zero d X n m
      change pairingStepBoundary d X n m
        (quasiKernelRec d e he n p m +
          orientationSign ((m+1 : ℕ):ℤ) • gradedTranspose d X (n+(m+1 : ℕ)) (quasiKernelRec d e he n p m) +
          orientationSign ((m+1 : ℕ):ℤ) • quasiComponent d X n p (m+1))=0
      rw [map_add,map_add,map_zsmul,map_zsmul,pairingStepBoundary_transpose,ih.1,
        quasiComponent_cycle_succ d X n p hp]
      cases m with
      | zero =>
        change quasiComponent d X n p 0 +
          orientationSign ((0+1 : ℕ):ℤ) • gradedTranspose d X (n+(0 : ℕ))
            (quasiComponent d X n p 0) + orientationSign ((0+1 : ℕ):ℤ) •
            (quasiComponent d X n p 0 +
              orientationSign ((0+1 : ℕ):ℤ) • gradedTranspose d X (n+(0 : ℕ))
                (quasiComponent d X n p 0))=0
        rw [show orientationSign ((0+1 : ℕ):ℤ) = -1 by decide]
        simp only [neg_one_zsmul,neg_add,neg_neg]
        abel
      | succ m =>
        change (quasiKernelRec d e he n p m + orientationSign ((m+1 : ℕ):ℤ) •
            gradedTranspose d X (n+(m+1 : ℕ)) (quasiKernelRec d e he n p m) +
            orientationSign ((m+1 : ℕ):ℤ) • quasiComponent d X n p (m+1)) +
          orientationSign ((m+2 : ℕ):ℤ) • gradedTranspose d X (n+(m+1 : ℕ))
            (quasiKernelRec d e he n p m + orientationSign ((m+1 : ℕ):ℤ) •
              gradedTranspose d X (n+(m+1 : ℕ)) (quasiKernelRec d e he n p m) +
              orientationSign ((m+1 : ℕ):ℤ) • quasiComponent d X n p (m+1)) +
          orientationSign ((m+2 : ℕ):ℤ) •
            (quasiComponent d X n p (m+1) + orientationSign ((m+2 : ℕ):ℤ) •
              gradedTranspose d X (n+(m+1 : ℕ)) (quasiComponent d X n p (m+1))) = 0
        apply alternatingPairingRec_cancel (gradedTranspose d X _)
        · exact gradedTranspose_sq d X _
        · rw [show ((m+2 : ℕ):ℤ)=((m+1 : ℕ):ℤ)+1 by omega,orientationSign_succ]
        · exact orientationSign_sq _
    · change pushPairing d e.hom (n+(m+1 : ℕ))
        (quasiKernelRec d e he n p m +
          orientationSign ((m+1 : ℕ):ℤ) • gradedTranspose d X (n+(m+1 : ℕ)) (quasiKernelRec d e he n p m) +
          orientationSign ((m+1 : ℕ):ℤ) • quasiComponent d X n p (m+1))=0
      rw [map_add,map_add,map_zsmul,map_zsmul,← pushPairing_transpose,ih.2,hpush,map_zero,smul_zero,add_zero,add_zero]

theorem quasiKernel_boundary {X Y : ProjectiveChain (C := C)}
    (e : HomotopyEquiv X Y) (he : e.inv ≫ e.hom=𝟙 Y) (N : ℤ)
    (p : QuasiSymmetricStructure d X (N-1))
    (hp : quasiSymmetricBoundary d X (N-1) p=0)
    (h : quasiSymmetricPush d e.hom (N-1) p=0) :
    ∃ q : QuasiSymmetricStructure d X N,
      quasiSymmetricBoundary d X N q=p ∧ quasiSymmetricPush d e.hom N q=0 := by
  let q : QuasiSymmetricStructure d X N :=
    (fun t => quasiKernelRec d e he (N-1) p 0 ⟨t.val,by have ht := t.property; omega⟩,
      fun s t => quasiKernelRec d e he (N-1) p (s+1) ⟨t.val,by have ht := t.property; omega⟩)
  refine ⟨q,?_,?_⟩
  · apply Prod.ext
    · funext t
      have ht := t.property
      exact congrFun (quasiKernelRec_spec d e he (N-1) p hp h 0).1 ⟨t.val,by omega⟩
    · funext s t
      have ht := t.property
      cases s with
      | zero =>
        let a : GradingIndex N := ⟨t.val,by omega⟩
        let b : GradingIndex ((N+1)-1) := ⟨t.val,by omega⟩
        have hh := congrFun (quasiKernelRec_spec d e he (N-1) p hp h 1).1
          ⟨t.val,by omega⟩
        change (pairingBoundary d X (N+1) (q.2 0)) b =
          q.1 a + orientationSign ((0+1 : ℕ):ℤ) • gradedTranspose d X N q.1 a +
            orientationSign ((0+1 : ℕ):ℤ) • p.2 0 t at hh
        change -((pairingBoundary d X (N+1) (q.2 0)) b -
          (q.1 a - gradedTranspose d X N q.1 a)) = p.2 0 t
        rw [hh,show orientationSign ((0+1 : ℕ):ℤ) = -1 by decide]
        simp only [neg_one_zsmul]
        abel
      | succ s =>
        let a : GradingIndex (N+(s+1 : ℕ)) := ⟨t.val,by omega⟩
        let b : GradingIndex ((N+(s+2 : ℕ))-1) := ⟨t.val,by omega⟩
        have hh := congrFun (quasiKernelRec_spec d e he (N-1) p hp h (s+2)).1
          ⟨t.val,by omega⟩
        change (pairingBoundary d X (N+(s+2 : ℕ)) (q.2 (s+1))) b =
          q.2 s a + orientationSign ((s+2 : ℕ):ℤ) • gradedTranspose d X (N+(s+1 : ℕ)) (q.2 s) a +
            orientationSign ((s+2 : ℕ):ℤ) • p.2 (s+1) t at hh
        change orientationSign ((s+2 : ℕ):ℤ) •
          ((pairingBoundary d X (N+(s+2 : ℕ)) (q.2 (s+1))) b -
          (q.2 s a+orientationSign ((s+2 : ℕ):ℤ) • gradedTranspose d X (N+(s+1 : ℕ)) (q.2 s) a)) =
            p.2 (s+1) t
        rw [hh,add_sub_cancel_left,smul_smul,orientationSign_sq,one_smul]
  · apply Prod.ext
    · funext t
      have ht := t.property
      exact congrFun (quasiKernelRec_spec d e he (N-1) p hp h 0).2 ⟨t.val,by omega⟩
    · funext s t
      have ht := t.property
      exact congrFun (quasiKernelRec_spec d e he (N-1) p hp h (s+1)).2 ⟨t.val,by omega⟩

end QuasiKernel


section MappingCylinder

variable [HasFiniteBiproducts C]

open HomologicalComplex HomologicalComplex.homotopyCofiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {B Y : ProjectiveChain (C := C)} (f : B ⟶ Y)

def hornCylinderGraph : B ⟶ Novikov.binaryChain B Y :=
  Novikov.binaryChainInl B Y-f≫Novikov.binaryChainInr B Y

def hornCylinderFold : Novikov.binaryChain B Y ⟶ Y :=
  Novikov.binaryChainDesc f (𝟙 Y)

def hornCylinderSplitting : Novikov.DegreewiseSplit (hornCylinderGraph f) (hornCylinderFold f) where
  retract _ := biprod.fst
  sectionHom _ := biprod.inr
  inclusion_retract i := by
    change (biprod.inl-f.f i≫biprod.inr)≫biprod.fst=𝟙 _
    rw [sub_comp,Category.assoc,biprod.inl_fst,biprod.inr_fst,comp_zero,sub_zero]
  section_projection i :=
    congrArg (fun g : Y ⟶ Y => g.f i) (Novikov.binaryChainInr_desc f (𝟙 Y))
  inclusion_projection i := by
    change (biprod.inl-f.f i≫biprod.inr)≫(hornCylinderFold f).f i=0
    have hl : biprod.inl≫(hornCylinderFold f).f i=f.f i :=
      congrArg (fun g : B ⟶ Y => g.f i) (Novikov.binaryChainInl_desc f (𝟙 Y))
    have hr : biprod.inr≫(hornCylinderFold f).f i=𝟙 _ :=
      congrArg (fun g : Y ⟶ Y => g.f i) (Novikov.binaryChainInr_desc f (𝟙 Y))
    rw [sub_comp,Category.assoc,hl,hr,Category.comp_id,sub_self]
  section_retract _ := biprod.inr_fst
  split_identity i := by
    change biprod.fst≫(biprod.inl-f.f i≫biprod.inr)+
      (biprod.fst≫f.f i+biprod.snd≫𝟙 _)≫biprod.inr=𝟙 _
    rw [Category.comp_id,comp_sub,add_comp]
    simp only [Category.assoc]
    have ht : (biprod.snd≫biprod.inr+biprod.fst≫biprod.inl :
        (B.X i ⊞ Y.X i) ⟶ _) = 𝟙 _ := (Novikov.binarySecondSplitting B Y).split_identity i
    rw [← ht]
    abel

abbrev hornCylinder : ProjectiveChain (C := C) := homotopyCofiber (hornCylinderGraph f)

def hornCylinderInclusion : B ⟶ hornCylinder f :=
  Novikov.binaryChainInl B Y≫inr (hornCylinderGraph f)

def hornCylinderSection : Y ⟶ hornCylinder f :=
  Novikov.binaryChainInr B Y≫inr (hornCylinderGraph f)

def hornCylinderProjection : hornCylinder f ⟶ Y :=
  Novikov.coneSplitMonoQuotientMap (hornCylinderSplitting f)

theorem hornCylinderInclusion_projection :
    hornCylinderInclusion f≫hornCylinderProjection f=f := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (biprod.inl≫inrX (hornCylinderGraph f) i)≫(hornCylinderProjection f).f i=f.f i
  rw [Category.assoc]
  change biprod.inl≫(inrX (hornCylinderGraph f) i≫
    (Novikov.coneSplitMonoQuotientMap (hornCylinderSplitting f)).f i)=f.f i
  rw [Novikov.coneSplitMonoQuotientMap_inr]
  exact congrArg (fun g : B ⟶ Y => g.f i) (Novikov.binaryChainInl_desc f (𝟙 Y))

theorem hornCylinderSection_projection :
    hornCylinderSection f≫hornCylinderProjection f=𝟙 Y := by
  apply HomologicalComplex.Hom.ext
  funext i
  change (biprod.inr≫inrX (hornCylinderGraph f) i)≫(hornCylinderProjection f).f i=𝟙 _
  rw [Category.assoc]
  change biprod.inr≫(inrX (hornCylinderGraph f) i≫
    (Novikov.coneSplitMonoQuotientMap (hornCylinderSplitting f)).f i)=𝟙 _
  rw [Novikov.coneSplitMonoQuotientMap_inr]
  exact congrArg (fun g : Y ⟶ Y => g.f i) (Novikov.binaryChainInr_desc f (𝟙 Y))

theorem hornCylinderInclusion_split (i : ℤ) :
    IsSplitMono ((hornCylinderInclusion f).f i) := by
  refine ⟨⟨sndX (hornCylinderGraph f) i≫biprod.fst,?_⟩⟩
  change (biprod.inl≫inrX (hornCylinderGraph f) i)≫
    (sndX (hornCylinderGraph f) i≫biprod.fst)=𝟙 _
  rw [Category.assoc,← Category.assoc (inrX _ _) (sndX _ _),
    inrX_sndX,Category.id_comp,biprod.inl_fst]

def hornCylinderEquivalence : HomotopyEquiv (hornCylinder f) Y := by
  let h := Novikov.coneSplitMonoQuotientMap_equiv (hornCylinderSplitting f)
  let e := Classical.choose h
  have he : e.hom=hornCylinderProjection f := Classical.choose_spec h
  let e' := e.copy (Homotopy.ofEq he)
  have hj : hornCylinderSection f≫e'.hom=𝟙 Y := hornCylinderSection_projection f
  have hh : Homotopy e'.inv (hornCylinderSection f) :=
    (Homotopy.ofEq (show e'.inv=hornCylinderSection f≫(e'.hom≫e'.inv) by
      rw [← Category.assoc,hj,Category.id_comp])).trans
      ((e'.homotopyHomInvId.compLeft (hornCylinderSection f)).trans
        (Homotopy.ofEq (Category.comp_id _)))
  exact ⟨e'.hom,hornCylinderSection f,
    (hh.symm.compLeft e'.hom).trans e'.homotopyHomInvId,Homotopy.ofEq hj⟩

theorem hornCylinder_bounded (hB : boundedProjectiveChain B) (hY : boundedProjectiveChain Y) :
    boundedProjectiveChain (hornCylinder f) := by
  obtain ⟨a,b,hB⟩ := hB
  obtain ⟨c,e,hY⟩ := hY
  refine ⟨min (a+1) (min a c),max (b+1) (max b e),fun i hi => ?_⟩
  let E := XIsoBiprod (hornCylinderGraph f) i (i-1) (by change i-1+1=i; omega)
  exact ((biprod_isZero_iff _ _).mpr
    ⟨hB _ (by omega),(biprod_isZero_iff _ _).mpr ⟨hB _ (by omega),hY _ (by omega)⟩⟩).of_iso E


theorem relativeStructureEquivalence_of_equiv {B X Y : ProjectiveChain (C := C)}
    {g : B ⟶ X} {f : B ⟶ Y} {n : ℤ}
    (e : HomotopyEquiv X Y) (h : g≫e.hom=f)
    (p : RelativeSymmetricStructure d f n) (q : RelativeSymmetricStructure d g n)
    (hb : q.boundaryStructure=p.boundaryStructure)
    (hp : pushPairing d e.hom n q.leading=p.leading)
    (hp' : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d p)) :
    HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d q) := by
  obtain ⟨r,hr⟩ := hp'
  let a := projectiveDualChainHomotopyEquiv d n e
  let b := chainConeMapHomotopyEquiv (HomotopyEquiv.refl B) e
    (h.trans (Category.id_comp f).symm)
  let Q := relativeStructureChainMap d q
  have hq : a.hom≫Q≫b.hom=r.hom := by
    rw [hr]
    exact relativeStructureChainMap_push_eq d e.hom h q p (congrArg SymmetricStructure.leading hb) hp
  let t := a.symm.trans (r.trans b.symm)
  have H : Homotopy t.hom Q := by
    change Homotopy (a.inv≫(r.hom≫b.inv)) Q
    rw [← hq]
    have H₁ : Homotopy (a.inv≫(a.hom≫Q≫b.hom)≫b.inv) (Q≫b.hom≫b.inv) := by
      exact (Homotopy.ofEq (show a.inv≫(a.hom≫Q≫b.hom)≫b.inv =
          (a.inv≫a.hom)≫(Q≫b.hom≫b.inv) by simp only [Category.assoc])).trans
        ((a.homotopyInvHomId.compRight (Q≫b.hom≫b.inv)).trans
          (Homotopy.ofEq (Category.id_comp _)))
    exact H₁.trans ((b.homotopyHomInvId.compLeft Q).trans (Homotopy.ofEq (Category.comp_id _)))
  exact ⟨t.copy H,rfl⟩

theorem relativeSymmetricNondegenerate_of_equiv {B X Y : ProjectiveChain (C := C)}
    {g : B ⟶ X} {f : B ⟶ Y} {n : ℤ}
    (e : HomotopyEquiv X Y) (h : g≫e.hom=f)
    (p : RelativeSymmetricStructure d f n) (q : RelativeSymmetricStructure d g n)
    (hb : q.boundaryStructure=p.boundaryStructure)
    (hp : pushPairing d e.hom n q.leading=p.leading)
    (hnd : relativeSymmetricNondegenerate d p) :
    relativeSymmetricNondegenerate d q := by
  obtain ⟨r,hr⟩ := hnd.2
  have hr' : r.hom = relativeStructureChainMap d p := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact hr i
  obtain ⟨t,ht⟩ := relativeStructureEquivalence_of_equiv d e h p q hb hp ⟨r,hr'⟩
  refine ⟨?_,⟨t,fun i => congrArg (fun v => v.f i) ht⟩⟩
  rw [hb]
  exact hnd.1

theorem hornCylinder_relative_lift {n : ℤ} (p : RelativeSymmetricStructure d f n) :
    ∃ q : RelativeSymmetricStructure d (hornCylinderInclusion f) n,
      q.boundaryStructure=p.boundaryStructure ∧
      quasiSymmetricPush d (hornCylinderProjection f) n (quasiOfRelative d q)=quasiOfRelative d p ∧
      (relativeSymmetricNondegenerate d p → relativeSymmetricNondegenerate d q) := by
  let X := hornCylinder f
  let e := hornCylinderEquivalence f
  let g := hornCylinderInclusion f
  let b := quasiOfSymmetric d p.boundaryStructure
  let a := quasiOfRelative d p
  have he : e.inv≫e.hom=𝟙 Y := hornCylinderSection_projection f
  have hg : g≫e.hom=f := hornCylinderInclusion_projection f
  let L := quasiSymmetricPush d e.inv n a
  let R := quasiSymmetricPush d g (n-1) b-quasiSymmetricBoundary d X n L
  have hL : quasiSymmetricBoundary d X n L=quasiSymmetricPush d (f≫e.inv) (n-1) b := by
    change quasiSymmetricBoundary d X n (quasiSymmetricPush d e.inv n a)=_
    rw [quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofRelative,quasiSymmetricPush_comp]
  have hR : quasiSymmetricBoundary d X (n-1) R=0 := by
    change quasiSymmetricDifferential d X (n-1) (quasiSymmetricPush d g (n-1) b-
      quasiSymmetricBoundary d X n L)=0
    rw [hL,map_sub]
    change quasiSymmetricBoundary d X (n-1) (quasiSymmetricPush d g (n-1) b)-
      quasiSymmetricBoundary d X (n-1) (quasiSymmetricPush d (f≫e.inv) (n-1) b)=0
    rw [quasiSymmetricBoundary_push,quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofSymmetric,
      map_zero,map_zero,sub_zero]
  have hpushR : quasiSymmetricPush d e.hom (n-1) R=0 := by
    change quasiSymmetricPush d e.hom (n-1) (quasiSymmetricPush d g (n-1) b-
      quasiSymmetricBoundary d X n L)=0
    rw [hL,map_sub,← quasiSymmetricPush_comp,← quasiSymmetricPush_comp,hg,Category.assoc,he,Category.comp_id,sub_self]
  obtain ⟨S,hS,hSp⟩ := quasiKernel_boundary d e he n R hR hpushR
  have hsum : quasiSymmetricBoundary d X n (L+S)=quasiSymmetricPush d g (n-1) b := by
    rw [quasiSymmetricBoundary_add,hS]
    change quasiSymmetricBoundary d X n L+(quasiSymmetricPush d g (n-1) b-
      quasiSymmetricBoundary d X n L)=_
    abel
  let q := relativeOfQuasi d B g n p.boundaryStructure (L+S) hsum
  have hh : quasiSymmetricPush d e.hom n (quasiOfRelative d q)=a := by
    rw [quasiOfRelative_relativeOfQuasi,map_add,hSp,add_zero]
    change quasiSymmetricPush d e.hom n (quasiSymmetricPush d e.inv n a)=_
    rw [← quasiSymmetricPush_comp,he,quasiSymmetricPush_id]
  refine ⟨q,rfl,hh,fun hnd => ?_⟩
  exact relativeSymmetricNondegenerate_of_equiv d e hg p q rfl (congrArg Prod.fst hh) hnd

end MappingCylinder


end Novikov.AdditiveAdjoint
