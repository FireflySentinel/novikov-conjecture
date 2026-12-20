module

public import NovikovDefinitions.ProjectiveStableChains
public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

abbrev edgeVertex (i : Fin 2) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

section ConnectedComponents

variable [HasFiniteBiproducts C]

def projectiveAdPathRelation (k : ℤ) (a b : ProjectiveAd d k ⦋0⦌ₛ) : Prop :=
  ∃ E : ProjectiveAd d k ⦋1⦌ₛ,
    E.val.restrict d (edgeVertex 0) = a.val ∧ E.val.restrict d (edgeVertex 1) = b.val

abbrev projectiveCobordismPiZero (k : ℤ) := Quot (projectiveAdPathRelation d k)

end ConnectedComponents

namespace ProjectiveAdData

variable {k : ℤ} {S T U : SemiSimplexCategory}

theorem restrict_id (A : ProjectiveAdData d k S) : A.restrict d (𝟙 S) = A :=
  ConcreteCategory.congr_hom ((projectiveAdDataDiagram d k).map_id (op S)) A

theorem restrict_comp (A : ProjectiveAdData d k S) (f : U ⟶ T) (g : T ⟶ S) :
    (A.restrict d g).restrict d f = A.restrict d (f ≫ g) :=
  (ConcreteCategory.congr_hom ((projectiveAdDataDiagram d k).map_comp g.op f.op) A).symm

end ProjectiveAdData

section Restriction

variable [HasFiniteBiproducts C]

namespace ProjectiveAdData

theorem IsAd.restrict {k : ℤ} {S T : SemiSimplexCategory} {A : ProjectiveAdData d k S}
    (hA : A.IsAd d) (f : T ⟶ S) : (A.restrict d f).IsAd d :=
  (projectiveAdRestriction d f ⟨A,hA⟩).property

end ProjectiveAdData

end Restriction

@[simp] theorem coneOrderEmbedding_castSucc {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (i : Fin (m+1)) :
    coneOrderEmbedding f i.castSucc = (f i).castSucc := by simp [coneOrderEmbedding]

@[simp] theorem coneOrderEmbedding_last {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) :
    coneOrderEmbedding f (Fin.last (m+1)) = Fin.last (n+1) := by simp [coneOrderEmbedding]

theorem coneSimplexMap_id (S : SemiSimplexCategory) : coneSimplexMap (𝟙 S) = 𝟙 (coneSimplex S) :=
  coneSimplexFunctor.map_id S

theorem coneSimplexMap_comp {S T U : SemiSimplexCategory} (f : S ⟶ T) (g : T ⟶ U) :
    coneSimplexMap (f ≫ g) = coneSimplexMap f ≫ coneSimplexMap g :=
  coneSimplexFunctor.map_comp f g

theorem cone_stripLastOrderEmbedding {m n : ℕ} (f : Fin (m+2) ↪o Fin (n+2))
    (h : f (Fin.last (m+1)) = Fin.last (n+1)) : coneOrderEmbedding (stripLastOrderEmbedding f h) = f :=
  (stripConeEmbedding f h).property

theorem coneFaceFunctor_property (S : SemiSimplexCategory) (E : Over S) :
    coneFaceProperty S ((coneFaceFunctor S).obj E) := by
  refine ⟨Nat.zero_lt_succ _,?_⟩
  exact coneOrderEmbedding_last (SemiSimplexCategory.homEquiv E.hom)

theorem coneFaceProperty_upward {S : SemiSimplexCategory} {E F : Over (coneSimplex S)}
    (g : E ⟶ F) (hE : coneFaceProperty S E) : coneFaceProperty S F := by
  let e := SemiSimplexCategory.homEquiv E.hom
  let f := SemiSimplexCategory.homEquiv F.hom
  let u := SemiSimplexCategory.homEquiv g.left
  have hc : u.trans f = e := by
    exact (SemiSimplexCategory.homEquiv_comp g.left F.hom).symm.trans
      (congrArg SemiSimplexCategory.homEquiv (Over.w g))
  have hlen : E.left.len ≤ F.left.len := by
    have hh := Fintype.card_le_of_injective u u.injective
    simpa using hh
  refine ⟨(hE.1).trans_le hlen,?_⟩
  have he : f (u (Fin.last E.left.len)) = Fin.last (S.len+1) :=
    (congrArg (fun x => x (Fin.last E.left.len)) hc).trans hE.2
  have hle : f (u (Fin.last E.left.len)) ≤ f (Fin.last F.left.len) := f.monotone (Fin.le_last _)
  exact le_antisymm (Fin.le_last _) (he ▸ hle)

theorem coneFaceStripObj_image (S : SemiSimplexCategory) (E : (coneFaceProperty S).FullSubcategory) :
    (coneFaceFunctor S).obj (coneFaceStripObj S E) = E.obj :=
  congrArg (fun A => A.obj) (coneFaceSection S E).property

theorem coneFaceStripObj_length (S : SemiSimplexCategory) (E : (coneFaceProperty S).FullSubcategory) :
    (coneFaceStripObj S E).left.len+1 = E.obj.left.len :=
  congrArg (fun U : Over (coneSimplex S) => U.left.len) (coneFaceStripObj_image S E)

theorem coneFaceStripObj_eq (S : SemiSimplexCategory) (E : (coneFaceProperty S).FullSubcategory) :
    (coneFaceEmbedding S).obj (coneFaceStripObj S E) = E :=
  ObjectProperty.FullSubcategory.ext (coneFaceStripObj_image S E)

section ZeroExtension

variable {I D : Type*} [Category* I] [Category* D] [Preadditive D] [HasZeroObject D]
variable (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
variable (F : P.FullSubcategory ⥤ D)

abbrev zeroExtendObject (i : I) : D := if h : P i then F.obj ⟨i,h⟩ else 0

omit [Preadditive D] in
theorem zeroExtendObject_eq (i : I) (h : P i) : zeroExtendObject P F i = F.obj ⟨i,h⟩ := dite_eq_left h

omit [Preadditive D] in
theorem zeroExtendObject_eq_zero (i : I) (h : ¬ P i) : zeroExtendObject P F i = 0 := dite_eq_right h

def zeroExtendArrow {i j : I} (f : i ⟶ j) : zeroExtendObject P F i ⟶ zeroExtendObject P F j :=
  if h : P i then eqToHom (zeroExtendObject_eq P F i h) ≫
    F.map (ObjectProperty.homMk (X:=⟨i,h⟩) (Y:=⟨j,up f h⟩) f) ≫
    eqToHom (zeroExtendObject_eq P F j (up f h)).symm
  else 0

abbrev zeroExtendFunctor : I ⥤ D where
  obj := zeroExtendObject P F
  map := zeroExtendArrow P up F
  map_id i := by
    by_cases h : P i
    · rw [zeroExtendArrow,dite_eq_left h]
      change eqToHom (zeroExtendObject_eq P F i h) ≫ F.map (𝟙 (⟨i,h⟩ : P.FullSubcategory)) ≫
        eqToHom (zeroExtendObject_eq P F i h).symm = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
      simp
    · rw [zeroExtendArrow,dite_eq_right h]
      have hz : IsZero (zeroExtendObject P F i) := by rw [zeroExtendObject_eq_zero P F i h]; exact isZero_zero D
      exact hz.eq_of_src _ _
  map_comp {i j k} f g := by
    by_cases h : P i
    · have hj := up f h
      have hk := up g hj
      simp only [zeroExtendArrow,dite_eq_left h,dite_eq_left hj,Category.assoc,eqToHom_trans_assoc]
      rw [eqToHom_refl,Category.id_comp]
      let f' : (⟨i,h⟩ : P.FullSubcategory) ⟶ ⟨j,hj⟩ := ObjectProperty.homMk f
      let g' : (⟨j,hj⟩ : P.FullSubcategory) ⟶ ⟨k,hk⟩ := ObjectProperty.homMk g
      change eqToHom (zeroExtendObject_eq P F i h) ≫ F.map (f' ≫ g') ≫ eqToHom (zeroExtendObject_eq P F k hk).symm =
        eqToHom (zeroExtendObject_eq P F i h) ≫ F.map f' ≫ F.map g' ≫ eqToHom (zeroExtendObject_eq P F k hk).symm
      rw [CategoryTheory.Functor.map_comp,Category.assoc]
    · rw [zeroExtendArrow,dite_eq_right h,zeroExtendArrow,dite_eq_right h,zero_comp]

end ZeroExtension

section ExplicitZeroExtension

variable {I D : Type*} [Category* I] [Category* D] [Preadditive D]
variable (z : D) (hz : IsZero z)
variable (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
variable (F : P.FullSubcategory ⥤ D)

omit [Preadditive D] in
theorem zeroExtendObjectAt_eq (i : I) (h : P i) : zeroExtendObjectAt z P F i = F.obj ⟨i,h⟩ := dite_eq_left h

omit [Preadditive D] in
theorem zeroExtendObjectAt_eq_zero (i : I) (h : ¬ P i) : zeroExtendObjectAt z P F i = z := dite_eq_right h

end ExplicitZeroExtension

section ConeAdDefinitions

variable [HasZeroObject (Karoubi C)]
variable {k : ℤ} {S : SemiSimplexCategory}

abbrev coneAdChain (A : ProjectiveAdData d k S) : Over (coneSimplex S) ⥤ ProjectiveChain (C:=C) :=
  zeroExtendFunctor (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
    (coneFaceStripFunctor S ⋙ A.chain)

theorem coneAdChain_eq (A : ProjectiveAdData d k S) (E : Over (coneSimplex S)) (h : coneFaceProperty S E) :
    (coneAdChain d A).obj E = A.chain.obj (coneFaceStripObj S ⟨E,h⟩) :=
  zeroExtendObject_eq _ _ E h

theorem coneAdDegree_eq (E : Over (coneSimplex S)) (h : coneFaceProperty S E) :
    ((coneFaceStripObj S ⟨E,h⟩).left.len : ℤ)-k = (E.left.len : ℤ)-(k+1) := by
  have he := coneFaceStripObj_length S ⟨E,h⟩
  change (coneFaceStripObj S ⟨E,h⟩).left.len + 1 = E.left.len at he
  omega

abbrev coneAdData (A : ProjectiveAdData d k S) : ProjectiveAdData d (k+1) (coneSimplex S) where
  chain := coneAdChain d A
  pairing E := if h : coneFaceProperty S E then
    cast (congrArg₂ (QuasiSymmetricStructure d) (coneAdChain_eq d A E h).symm (coneAdDegree_eq (k:=k) E h))
      (A.pairing (coneFaceStripObj S ⟨E,h⟩))
    else 0

def zeroProjectiveAdData (k : ℤ) (S : SemiSimplexCategory) : ProjectiveAdData d k S where
  chain := (Functor.const (Over S)).obj (0 : ProjectiveChain (C := C))
  pairing _ := 0

end ConeAdDefinitions

section ExplicitConeAdDefinitions

variable (z : ProjectiveChain (C:=C)) (hz : IsZero z)
variable {k : ℤ} {S : SemiSimplexCategory}

theorem coneAdChainAt_eq (A : ProjectiveAdData d k S) (E : Over (coneSimplex S)) (h : coneFaceProperty S E) :
    (coneAdChainAt d z hz A).obj E = A.chain.obj (coneFaceStripObj S ⟨E,h⟩) :=
  zeroExtendObjectAt_eq z _ _ E h

end ExplicitConeAdDefinitions

def coneBase (S : SemiSimplexCategory) : S ⟶ coneSimplex S :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono Fin.castSucc
    (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h))

def coneApex (S : SemiSimplexCategory) : ⦋0⦌ₛ ⟶ coneSimplex S :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => Fin.last (S.len+1))
    (fun a b h => False.elim ((not_lt_of_ge (show b ≤ a by have ha := Fin.fin_one_eq_zero a; have hb := Fin.fin_one_eq_zero b; rw [ha,hb])) h)))

section

variable [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]

def projectiveStableSemiSimplicialData : RationalStableSemiSimplicialData.{max u v} where
  level := projectiveCobordismLevel d
  isBase k n A := A.val = zeroProjectiveAdData d k ⦋n⦌ₛ
  isSuspension _ _ A B := B.val = coneAdData d A.val

def projectiveStableRationalChains : ChainComplex (ModuleCat.{max u v} ℚ) ℤ :=
  (projectiveStableSemiSimplicialData d).stableChains

end

theorem quasiSymmetricBoundary_ofSymmetric {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) : quasiSymmetricBoundary d X n (quasiOfSymmetric d p) = 0 := by
  apply Prod.ext
  · exact p.leadingCycle
  · funext s t
    cases s with
    | zero =>
      have ht := t.property
      let q : GradingIndex n := ⟨t.val,by omega⟩
      exact neg_eq_zero.mpr (sub_eq_zero.mpr (p.firstBoundary q))
    | succ s =>
      have ht := t.property
      let q : GradingIndex (n+(s+1 : ℕ)) := ⟨t.val,by omega⟩
      exact (congrArg (fun z => orientationSign ((s+2 : ℕ) : ℤ) • z)
        (sub_eq_zero.mpr (p.higherBoundary s q))).trans (smul_zero _)

theorem orientationSign_smul_eq_zero {A : Type*} [AddCommGroup A] (r : ℤ) (a : A)
    (h : orientationSign r • a = 0) : a = 0 := by
  have he := congrArg (fun b : A => orientationSign r • b) h
  simpa only [smul_smul,orientationSign_sq,one_smul,smul_zero] using he

def symmetricOfQuasi {X : ProjectiveChain (C := C)} {n : ℤ} (p : QuasiSymmetricStructure d X n)
    (h : quasiSymmetricBoundary d X n p = 0) : SymmetricStructure d X n where
  leading := p.1
  higher := p.2
  leadingCycle := congrArg Prod.fst h
  firstBoundary t := by
    have ht := t.property
    have he := congrArg (fun q : QuasiSymmetricStructure d X (n-1) => q.2 0 ⟨t.val,by omega⟩) h
    change -(pairingBoundary d X (n+1) (p.2 0) ⟨t.val,by omega⟩ -
      (p.1 t - gradedTranspose d X n p.1 t)) = 0 at he
    exact sub_eq_zero.mp (neg_eq_zero.mp he)
  higherBoundary s t := by
    have ht := t.property
    have he := congrArg (fun q : QuasiSymmetricStructure d X (n-1) => q.2 (s+1) ⟨t.val,by omega⟩) h
    change orientationSign ((s+2 : ℕ) : ℤ) •
      (pairingBoundary d X (n+(s+2 : ℕ)) (p.2 (s+1)) ⟨t.val,by omega⟩ -
      (p.2 s t + orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d X (n+(s+1 : ℕ)) (p.2 s) t)) = 0 at he
    exact sub_eq_zero.mp (orientationSign_smul_eq_zero _ _ he)

def quasiSymmetricCyclesEquiv (X : ProjectiveChain (C := C)) (n : ℤ) :
    {p : QuasiSymmetricStructure d X n // quasiSymmetricBoundary d X n p = 0} ≃
      SymmetricStructure d X n where
  toFun p := symmetricOfQuasi d p.val p.property
  invFun p := ⟨quasiOfSymmetric d p,quasiSymmetricBoundary_ofSymmetric d p⟩
  left_inv p := Subtype.ext rfl
  right_inv p := by cases p; rfl

theorem quasiSymmetricPush_id (X : ProjectiveChain (C := C)) (n : ℤ) (p : QuasiSymmetricStructure d X n) :
    quasiSymmetricPush d (𝟙 X) n p = p := by
  apply Prod.ext
  · exact pushPairing_id d X n p.1
  · funext s
    exact pushPairing_id d X _ (p.2 s)

theorem quasiSymmetricPush_comp {X Y Z : ProjectiveChain (C := C)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℤ) (p : QuasiSymmetricStructure d X n) :
    quasiSymmetricPush d (f ≫ g) n p = quasiSymmetricPush d g n (quasiSymmetricPush d f n p) := by
  apply Prod.ext
  · exact pushPairing_comp d f g n p.1
  · funext s
    exact pushPairing_comp d f g _ (p.2 s)

theorem orientationSign_adjacent_mul (s : ℕ) :
    orientationSign ((s+2 : ℕ) : ℤ) * orientationSign ((s+1 : ℕ) : ℤ) = -1 := by
  rw [show ((s+2 : ℕ) : ℤ) = ((s+1 : ℕ) : ℤ)+1 by omega,orientationSign_succ,neg_mul,orientationSign_sq]

theorem quasiSymmetricBoundary_ofRelative {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) :
    quasiSymmetricBoundary d Y n (quasiOfRelative d p) =
      quasiSymmetricPush d f (n-1) (quasiOfSymmetric d p.boundaryStructure) := by
  apply Prod.ext
  · exact p.leadingBoundary
  · funext s t
    cases s with
    | zero =>
      have ht := t.property
      let q : GradingIndex n := ⟨t.val,by omega⟩
      have he := p.firstBoundary q
      change -(pairingBoundary d Y (n+1) (orientationSign ((0+1:ℕ):ℤ) • p.higher 0)
        ⟨q.val,by have hq := q.property; omega⟩ - (p.leading q - gradedTranspose d Y n p.leading q)) =
        pushPairing d f ((n-1)+1) (p.boundaryStructure.higher 0) t
      rw [show orientationSign ((0+1:ℕ):ℤ) = -1 by decide,map_zsmul]
      simp only [Pi.smul_apply,neg_one_zsmul,neg_sub]
      rw [he]
      abel
    | succ s =>
      have ht := t.property
      let q : GradingIndex (n+(s+1 : ℕ)) := ⟨t.val,by omega⟩
      have he := p.higherBoundary s q
      change orientationSign ((s+2:ℕ):ℤ) •
        (pairingBoundary d Y (n+(s+2:ℕ)) (orientationSign ((s+2:ℕ):ℤ) • p.higher (s+1))
          ⟨q.val,by have hq := q.property; omega⟩ -
        ((orientationSign ((s+1:ℕ):ℤ) • p.higher s) q + orientationSign ((s+2:ℕ):ℤ) •
          gradedTranspose d Y (n+(s+1:ℕ)) (orientationSign ((s+1:ℕ):ℤ) • p.higher s) q)) =
        pushPairing d f ((n-1)+(s+2:ℕ)) (p.boundaryStructure.higher (s+1)) t
      simp only [map_zsmul,Pi.smul_apply,smul_sub,smul_add,smul_smul,orientationSign_sq,one_smul,
        orientationSign_adjacent_mul,neg_smul]
      rw [he]
      rw [smul_neg]
      abel

end Novikov.AdditiveAdjoint
