module

public import Novikov.AssemblyConeTriangle
public import Novikov.AssemblyConePairMap
public import Novikov.AssemblyConeLoop
public import Novikov.ComplexRingLPeriodicity
public import Novikov.OrbitProjectiveSpectrum
public import Novikov.ProjectiveAdFunctor
public import Novikov.ProjectiveAdVertexIdentity
import all Novikov.ProjectiveEdgeFromPair

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Matrix
open scoped Classical TensorProduct

namespace Novikov.ConePair

open AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Transport

variable {S : Type} [CommRing S] [StarRing S]

theorem push_heq {X Y Z : ProjectiveChain (C:=Mat_ (SingleObj S))} (h : X=Y) (n : ℤ)
    (a : QuasiSymmetricStructure (formData S) X n) (b : QuasiSymmetricStructure (formData S) Y n)
    (hab : HEq a b) (g : Y ⟶ Z) :
    quasiSymmetricPush (formData S) (eqToHom h ≫ g) n a=quasiSymmetricPush (formData S) g n b := by
  subst Y
  obtain rfl := eq_of_heq hab
  rw [eqToHom_refl,Category.id_comp]

theorem hom_transport {D : Type*} [Category D] {X X' Y Y' L LV : D} (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : HEq f g) (hX : X=X') (hY : Y=Y') (e1 : Y'=L) (e3 : X'=LV) (j : LV ⟶ L)
    (m : g ≫ eqToHom e1=eqToHom e3 ≫ j) : f ≫ eqToHom (hY.trans e1)=eqToHom (hX.trans e3) ≫ j := by
  subst X' Y'
  obtain rfl := eq_of_heq h
  exact m

variable (σ : (formData ℂ).ProjectiveAdData 1 (⟨2⟩ : SemiSimplexCategory)) (i : Fin 3)
    (e : (formData ℂ).ProjectiveAdData 1 (⟨1⟩ : SemiSimplexCategory))
    (h : σ.restrict (formData ℂ) (semiSimplexFace i)=e)

include h in
theorem face_obj {V : CategoryTheory.Over (⟨1⟩ : SemiSimplexCategory)} {V' : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)} (hV : (Over.map (semiSimplexFace i)).obj V=V') :
    σ.chain.obj V'=e.chain.obj V := by
  subst e V'
  rfl

include h in
theorem face_pairing {V : CategoryTheory.Over (⟨1⟩ : SemiSimplexCategory)} {V' : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)} (hV : (Over.map (semiSimplexFace i)).obj V=V') :
    HEq (σ.pairing V') (e.pairing V) := by
  subst e V'
  exact (projectiveAdData_restrict_pairing_heq (formData ℂ) σ (semiSimplexFace i) V).symm

include h in
theorem face_map {V F : CategoryTheory.Over (⟨1⟩ : SemiSimplexCategory)} (t : V ⟶ F) {V' F' : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)}
    (hV : (Over.map (semiSimplexFace i)).obj V=V') (hF : (Over.map (semiSimplexFace i)).obj F=F')
    (a : V' ⟶ F') : HEq (σ.chain.map a) (e.chain.map t) := by
  subst e V' F'
  obtain rfl : a=(Over.map (semiSimplexFace i)).map t := semiOver_hom_eq _ _
  rfl

theorem vertex_ext (A B : (formData S).ProjectiveAdData 1 (⟨0⟩ : SemiSimplexCategory)) (X : ProjectiveChain (C:=Mat_ (SingleObj S)))
    (hA : A.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))=X) (hB : B.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))=X)
    (p : quasiSymmetricPush (formData S) (eqToHom hA) _ (A.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))=
      quasiSymmetricPush (formData S) (eqToHom hB) _ (B.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))) : A=B := by
  have hchain : A.chain=B.chain := by
    fapply CategoryTheory.Functor.ext
    · intro E
      obtain rfl := vertexOver_eq_top E
      exact hA.trans hB.symm
    · intro E F a
      obtain rfl := vertexOver_eq_top E
      obtain rfl := vertexOver_eq_top F
      obtain rfl : a=𝟙 _ := semiOver_hom_eq _ _
      rw [A.chain.map_id,B.chain.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  refine projectiveAdData_ext_heq (formData S) hchain (fun E => ?_)
  obtain rfl := vertexOver_eq_top E
  have key (X0 Y0 Z : ProjectiveChain (C:=Mat_ (SingleObj S))) (a : X0=Z) (b : Y0=Z) (n : ℤ)
      (x : QuasiSymmetricStructure (formData S) X0 n) (y : QuasiSymmetricStructure (formData S) Y0 n)
      (q : quasiSymmetricPush (formData S) (eqToHom a) n x=quasiSymmetricPush (formData S) (eqToHom b) n y) :
      HEq x y := by
    subst X0 Y0
    rw [eqToHom_refl] at q
    exact heq_of_eq ((quasiSymmetricPush_id (formData S) Z n x).symm.trans
      (q.trans (quasiSymmetricPush_id (formData S) Z n y)))
  exact key _ _ X hA hB _ _ _ p

theorem zeroChain_structure (n : ℤ)
    (p : QuasiSymmetricStructure (formData S) (canonicalZeroProjectiveChain (SingleObj S)) n) : p=0 := by
  refine Prod.ext (funext fun q => ?_) (funext fun s => funext fun q => ?_)
  · exact (zeroChain_isZero (R:=S) _).eq_of_tgt _ _
  · exact (zeroChain_isZero (R:=S) _).eq_of_tgt _ _

def aPairs (D M1 M2 : Matrix (Fin 1) (Fin 1) S) :
    QuasiSymmetricStructure (formData S) (lineChain D) ((0:ℤ)-1) :=
  (linePairing D 0 M1 M2 0 _,
    fun s => match s with
      | 0 => linePairing D M2 0 0 0 _
      | _+1 => 0)

theorem aPairs_push {D E M1 M2 N1 N2 : Matrix (Fin 1) (Fin 1) S} (hD : D=E) (h1 : M1=N1) (h2 : M2=N2) :
    quasiSymmetricPush (formData S) (eqToHom (congrArg lineChain hD)) _ (aPairs D M1 M2)=aPairs E N1 N2 := by
  subst E N1 N2
  exact quasiSymmetricPush_id (formData S) _ _ _

end Transport

section Natural

variable {R S : Type} [CommRing R] [StarRing R] [CommRing S] [StarRing S] (f : R →+* S)
    (hf : ∀ x, f (star x)=star (f x))

omit [StarRing R] [StarRing S] in
theorem lineMap_map_eq {m n m' n' : ℕ} {D : Matrix (Fin m) (Fin n) R} {D' : Matrix (Fin m') (Fin n') R}
    (F0 : Matrix (Fin m) (Fin m') R) (F1 : Matrix (Fin n) (Fin n') R) (h : F0*D'=D*F1)
    {E : Matrix (Fin m) (Fin n) S} {E' : Matrix (Fin m') (Fin n') S} {G0 : Matrix (Fin m) (Fin m') S}
    {G1 : Matrix (Fin n) (Fin n') S} (hE : D.map f=E) (hE' : D'.map f=E') (hG0 : F0.map f=G0)
    (hG1 : F1.map f=G1) (h' : G0*E'=E*G1) :
    (projectiveChainMapFunctor (ringFunctor f)).map (lineMap F0 F1 h) ≫
        eqToHom ((lineChainMap_obj f D').trans (congrArg lineChain hE'))=
      eqToHom ((lineChainMap_obj f D).trans (congrArg lineChain hE)) ≫ lineMap G0 G1 h' := by
  subst E E' G0 G1
  rw [← lineChainMapIso_hom,← lineChainMapIso_hom]
  exact lineMap_map f F0 F1 h h'

include hf in
theorem mapped_line {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) {X : ProjectiveChain (C:=Mat_ (SingleObj R))}
    (hX : X=lineChain D) (k : ℤ) (p : QuasiSymmetricStructure (formData R) X k)
    (q : QuasiSymmetricStructure (formData R) (lineChain D) k) (hpq : HEq p q)
    {E : Matrix (Fin m) (Fin n) S} (hE : D.map f=E)
    (hobj : (projectiveChainMapFunctor (ringFunctor f)).obj X=lineChain E) :
    quasiSymmetricPush (formData S) (eqToHom hobj) k
        (mapQuasiSymmetric (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
          (ringFunctor_adjoint f hf) X k p)=
      quasiSymmetricPush (formData S)
        (eqToHom ((lineChainMap_obj f D).trans (congrArg lineChain hE))) k
        (mapQuasiSymmetric (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
          (ringFunctor_adjoint f hf) (lineChain D) k q) := by
  subst X
  obtain rfl := eq_of_heq hpq
  rfl

include hf in
theorem mapped_linePairing {m n : ℕ} (D : Matrix (Fin m) (Fin n) R)
    (M00 : Matrix (Fin m) (Fin m) R) (M01 : Matrix (Fin m) (Fin n) R)
    (M10 : Matrix (Fin n) (Fin m) R) (M11 : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    pushPairing (formData S) (lineChainMapIso f D).hom k
        (mapGradedPairing (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
          (ringFunctor_adjoint f hf) (lineChain D) k (linePairing D M00 M01 M10 M11 k))=
      linePairing (D.map f) (M00.map f) (M01.map f) (M10.map f) (M11.map f) k :=
  funext fun p => pushMap_linePair f hf D M00 M01 M10 M11 p.val.1 p.val.2

omit [StarRing R] [StarRing S] in
theorem map_base_matrix (z : R) : (!![1+z] : Matrix (Fin 1) (Fin 1) R).map f= !![1+f z] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem vertexDegree : (1:ℤ)-1-1= -(0+1) := by omega

abbrev atVertexDegree (P : SymmetricPoincareComplex (formData R) ((1:ℤ)-1-1)) :
    SymmetricPoincareComplex (formData R) (-(0+1)) :=
  cast (congrArg (SymmetricPoincareComplex (formData R)) vertexDegree) P

def aVertex (z ι : R) (hz : z*star z=1) (hι : star ι = -ι) (hι2 : ι*ι = -1) :
    stageAd (singleObjAdjointData R) (0+1) 0 :=
  projectiveAdOfVertexComplex (formData R) (0+1) (atVertexDegree (aForm z ι hz hι hι2))

theorem aVertex_obj (z ι : R) (hz : z*star z=1) (hι : star ι = -ι) (hι2 : ι*ι = -1)
    (E : CategoryTheory.Over (⟨0⟩ : SemiSimplexCategory)) :
    (aVertex z ι hz hι hι2).val.chain.obj E=lineChain !![1+z] :=
  (projectiveAdOfVertexComplex_chain (formData R) (0+1) _ E).trans
    (castPoincareComplex_chain (formData R) vertexDegree (aForm z ι hz hι hι2))

theorem aVertex_congr {z z' ι ι' : R} (h : z=z') (h' : ι=ι') (hz : z*star z=1) (hι : star ι = -ι)
    (hι2 : ι*ι = -1) (kz : z'*star z'=1) (kι : star ι' = -ι') (kι2 : ι'*ι' = -1) :
    aVertex z ι hz hι hι2=aVertex z' ι' kz kι kι2 := by
  subst z' ι'
  rfl

theorem map_aVertex (z ι : R) (hz : z*star z=1) (hι : star ι = -ι) (hι2 : ι*ι = -1)
    (kz : f z*star (f z)=1) (kι : star (f ι) = -f ι) (kι2 : f ι*f ι = -1) :
    mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint f hf) (aVertex z ι hz hι hι2).val=
      (aVertex (f z) (f ι) kz kι kι2).val := by
  have o := aVertex_obj z ι hz hι hι2 (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))
  have o' := aVertex_obj (f z) (f ι) kz kι kι2 (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))
  have hobj : (projectiveChainMapFunctor (ringFunctor f)).obj
      ((aVertex z ι hz hι hι2).val.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))=
        lineChain !![1+f z] :=
    (congrArg (projectiveChainMapFunctor (ringFunctor f)).obj o).trans
      ((lineChainMap_obj f _).trans (congrArg lineChain (map_base_matrix f z)))
  refine vertex_ext _ _ (lineChain !![1+f z]) hobj o' ?_
  have p : HEq ((aVertex z ι hz hι hι2).val.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))
      (aPairs !![1+z] !![ι*z] !![ι]) :=
    (projectiveAdOfVertexComplex_pairing_heq (formData R) (0+1) _ _).trans
      (castPoincareComplex_pairing (formData R) vertexDegree (aForm z ι hz hι hι2))
  have q : HEq ((aVertex (f z) (f ι) kz kι kι2).val.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))
      (aPairs !![1+f z] !![f ι*f z] !![f ι]) :=
    (projectiveAdOfVertexComplex_pairing_heq (formData S) (0+1) _ _).trans
      (castPoincareComplex_pairing (formData S) vertexDegree (aForm (f z) (f ι) kz kι kι2))
  have right := push_heq o' _ _ _ q (𝟙 (lineChain !![1+f z]))
  rw [Category.comp_id,quasiSymmetricPush_id] at right
  refine Eq.trans ?_ right.symm
  refine (mapped_line f hf !![1+z] o _ _ _ p (map_base_matrix f z) hobj).trans ?_
  rw [← eqToHom_trans (lineChainMap_obj f _) (congrArg lineChain (map_base_matrix f z)),
    ← lineChainMapIso_hom]
  refine (quasiSymmetricPush_comp (formData S) _ _ _ _).trans ?_
  have l : (!![ι*z] : Matrix (Fin 1) (Fin 1) R).map f= !![f ι*f z] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have r : (!![ι] : Matrix (Fin 1) (Fin 1) R).map f= !![f ι] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have mid : quasiSymmetricPush (formData S) (lineChainMapIso f !![1+z]).hom _
      (mapQuasiSymmetric (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint f hf) (lineChain !![1+z]) ((0:ℤ)-1) (aPairs !![1+z] !![ι*z] !![ι]))=
      aPairs ((!![1+z] : Matrix (Fin 1) (Fin 1) R).map f) ((!![ι*z] : Matrix (Fin 1) (Fin 1) R).map f)
        ((!![ι] : Matrix (Fin 1) (Fin 1) R).map f) := by
    refine Prod.ext ?_ (funext fun s => ?_)
    · have t := mapped_linePairing f hf !![1+z] 0 !![ι*z] !![ι] 0 ((0:ℤ)-1)
      simp only [Matrix.map_zero f (map_zero f)] at t
      exact t
    · cases s with
      | zero =>
        have t := mapped_linePairing f hf !![1+z] !![ι] 0 0 0 ((0:ℤ)-1+((0+1 : ℕ) : ℤ))
        simp only [Matrix.map_zero f (map_zero f)] at t
        exact t
      | succ s =>
        change pushPairing (formData S) _ _ (mapGradedPairing _ _ _ _ _ _ 0)=0
        rw [map_zero,map_zero]
  exact (congrArg (quasiSymmetricPush (formData S) (eqToHom (congrArg lineChain (map_base_matrix f z))) _)
    mid).trans (aPairs_push (map_base_matrix f z) l r)

end Natural

section Mapped

variable {R : Type} [CommRing R] [StarRing R] (f : R →+* ℂ) (hf : ∀ x, f (star x)=star (f x))

variable (z ι a w w' : R) (hz : z*star z=1) (hι : star ι = -ι) (hι2 : ι*ι = -1)
    (ha : a-star a=ι) (hwd : w=ι*z-(1+z)*a) (hw : w*w'=1)

def mapConeEdge : stageAd (singleObjAdjointData ℂ) (0+1) 1 :=
  ⟨mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData ℂ)
      (ringFunctor_adjoint f hf) (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val,
    strictProjectiveAdTransport (ringFunctor f) _ _ (ringFunctor_adjoint f hf)
      (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw)⟩

omit [StarRing R] in
theorem map_top_matrix (z1 : f z=1) : (!![1+z;1] : Matrix (Fin 2) (Fin 1) R).map f=topColumn := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [topColumn,z1,one_add_one_eq_two]

omit [StarRing R] in
theorem map_two_matrix (z1 : f z=1) : (!![1+z] : Matrix (Fin 1) (Fin 1) R).map f=baseColumn := by
  rw [map_base_matrix,z1,one_add_one_eq_two]
  rfl

theorem mapEdge_top (z1 : f z=1) :
    (mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      lineChain topColumn := by
  have h : (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      lineChain !![1+z;1] := edgeObjectChain_top (formData R) _ _ _
  exact (congrArg (projectiveChainMapFunctor (ringFunctor f)).obj h).trans
    ((lineChainMap_obj f _).trans (congrArg lineChain (map_top_matrix f z z1)))

theorem mapEdge_top_pairing (z1 : f z=1) :
    quasiSymmetricPush (formData ℂ) (eqToHom (mapEdge_top f hf z ι a w w' hz hι hι2 ha hwd hw z1)) _
        ((mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw).val.pairing (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))=
      (linePairing topColumn ((nPairing z a w).map f) 0 0 0 _,fun _ => 0) := by
  have h : (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      lineChain !![1+z;1] := edgeObjectChain_top (formData R) _ _ _
  have leading : (coneEdge z ι a w w' hz hι hι2 ha hwd hw).relativeStructure.leading=
      linePairing !![1+z;1] (nPairing z a w) 0 0 0 ((1:ℤ)-1) := rfl
  have higher : (coneEdge z ι a w w' hz hι hι2 ha hwd hw).relativeStructure.higher=fun _ => 0 := rfl
  have p : HEq ((coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.pairing (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))
      ((linePairing !![1+z;1] (nPairing z a w) 0 0 0 ((1:ℤ)-1),fun _ => 0) :
        QuasiSymmetricStructure (formData R) (lineChain !![1+z;1]) ((1:ℤ)-1)) :=
    (edgeDataPairing_top (formData R) _ _ (coneEdge z ι a w w' hz hι hι2 ha hwd hw)).trans
      (heq_of_eq (Prod.ext leading (funext fun s => by
        change orientationSign ((s+1 : ℕ) : ℤ) •
          (coneEdge z ι a w w' hz hι hι2 ha hwd hw).relativeStructure.higher s=0
        rw [higher]
        exact smul_zero _)))
  refine (mapped_line f hf !![1+z;1] h _ _ _ p (map_top_matrix f z z1) _).trans ?_
  rw [← eqToHom_trans (lineChainMap_obj f _) (congrArg lineChain (map_top_matrix f z z1)),
    ← lineChainMapIso_hom]
  have transport (E : Matrix (Fin 2) (Fin 1) ℂ) (hE : (!![1+z;1] : Matrix (Fin 2) (Fin 1) R).map f=E)
      (k : ℤ) (x : QuasiSymmetricStructure (formData ℂ) ((projectiveChainMapFunctor (ringFunctor f)).obj
        (lineChain !![1+z;1])) k)
      (hx : quasiSymmetricPush (formData ℂ) (lineChainMapIso f !![1+z;1]).hom k x=
        (linePairing _ ((nPairing z a w).map f) 0 0 0 k,fun _ => 0)) :
      quasiSymmetricPush (formData ℂ) ((lineChainMapIso f !![1+z;1]).hom ≫ eqToHom (congrArg lineChain hE)) k x=
        (linePairing E ((nPairing z a w).map f) 0 0 0 k,fun _ => 0) := by
    subst E
    rw [eqToHom_refl,Category.comp_id]
    exact hx
  refine transport topColumn (map_top_matrix f z z1) _ _ (Prod.ext ?_ (funext fun s => ?_))
  · have h := mapped_linePairing f hf !![1+z;1] (nPairing z a w) 0 0 0 ((1:ℤ)-1)
    simp only [Matrix.map_zero f (map_zero f)] at h
    exact h
  · change pushPairing (formData ℂ) _ _ (mapGradedPairing _ _ _ _ _ _ 0)=0
    rw [map_zero,map_zero]

theorem mapEdge_vertex (z1 : f z=1) :
    (mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (edgeFacet 0).obj=
      lineChain baseColumn := by
  have h : (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (edgeFacet 0).obj=
      lineChain !![1+z] :=
    (edgeObjectChain_facet (formData R) _ _ (coneEdge z ι a w w' hz hι hι2 ha hwd hw) 0).trans
      (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_zero (formData R) _ _))
  exact (congrArg (projectiveChainMapFunctor (ringFunctor f)).obj h).trans
    ((lineChainMap_obj f _).trans (congrArg lineChain (map_two_matrix f z z1)))

theorem mapEdge_inclusion (z1 : f z=1) :
    (mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw).val.chain.map
          (projectiveAdTopInclusion (edgeFacet 0).obj) ≫
        eqToHom (mapEdge_top f hf z ι a w w' hz hι hι2 ha hwd hw z1)=
      eqToHom (mapEdge_vertex f hf z ι a w w' hz hι hι2 ha hwd hw z1) ≫ inclusionMap := by
  have h0 : (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (edgeFacet 0).obj=
      lineChain !![1+z] :=
    (edgeObjectChain_facet (formData R) _ _ (coneEdge z ι a w w' hz hι hι2 ha hwd hw) 0).trans
      (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_zero (formData R) _ _))
  have h1 : (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      lineChain !![1+z;1] := edgeObjectChain_top (formData R) _ _ _
  have shape {X0 X1 B Y0 Y1 : ProjectiveChain (C:=Mat_ (SingleObj R))} (p : X0=B) (b : B ⟶ Y0)
      (j : Y0 ⟶ Y1) (q : Y1=X1) (l : B ⟶ Y1) (hl : b ≫ j=l) :
      (eqToHom p ≫ b) ≫ j ≫ eqToHom q=eqToHom p ≫ l ≫ eqToHom q := by
    rw [Category.assoc,← Category.assoc b,hl]
  have inc : (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.map
        (projectiveAdTopInclusion (edgeFacet 0).obj)=
      eqToHom h0 ≫ nInclusion z ≫ eqToHom h1.symm := by
    refine (edgeTopInclusion_map (formData R) _ _ _ (edgeFacet 0)).trans ?_
    rw [edgeBoundaryLeg_zero]
    exact shape _ _ _ _ _ (binaryChainInl_desc _ _)
  change (projectiveChainMapFunctor (ringFunctor f)).map
      ((coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val.chain.map
        (projectiveAdTopInclusion (edgeFacet 0).obj)) ≫ _=_
  rw [inc]
  have m := lineMap_map_eq f (D:=!![1+z]) (D':=!![1+z;1]) !![1,0] !![1]
    (by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply,Fin.sum_univ_two])
    (map_two_matrix f z z1) (map_top_matrix f z z1) (G0:=inclusionRow) (G1:=1)
    (by
      ext i j
      fin_cases i
      fin_cases j <;> simp [inclusionRow])
    (by
      ext i j
      fin_cases i
      fin_cases j
      simp)
    (by
      ext i j
      fin_cases i
      fin_cases j
      simp [inclusionRow,topColumn,baseColumn,Matrix.mul_apply,Fin.sum_univ_two])
  have glue (L : ProjectiveChain (C:=Mat_ (SingleObj R)) ⥤ ProjectiveChain (C:=Mat_ (SingleObj ℂ)))
      {X0 X1 A N : ProjectiveChain (C:=Mat_ (SingleObj R))} {LA LN : ProjectiveChain (C:=Mat_ (SingleObj ℂ))}
      (p : X0=A) (q : N=X1) (j : A ⟶ N) (u : L.obj A=LA) (v : L.obj N=LN) (k : LA ⟶ LN)
      (hk : L.map j ≫ eqToHom v=eqToHom u ≫ k) (s : L.obj X1=LN) (t : L.obj X0=LA) :
      L.map (eqToHom p ≫ j ≫ eqToHom q) ≫ eqToHom s=eqToHom t ≫ k := by
    subst X0 X1
    rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact hk
  exact glue (projectiveChainMapFunctor (ringFunctor f)) h0 h1.symm _ _ _ _ m _ _

theorem coneEdge_face_vertex :
    projectiveAdRestriction (formData R) (semiSimplexFace (0 : Fin 2)) (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw)=
      aVertex z ι hz hι hι2 :=
  projectiveAdOfEdgePair_vertex_zero (formData R) _ _ (coneEdge z ι a w w' hz hι hι2 ha hwd hw)

theorem coneEdge_face_zero :
    projectiveAdRestriction (formData R) (semiSimplexFace (1 : Fin 2)) (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw)=
      stageZero (singleObjAdjointData R) (0+1) 0 := by
  have h : projectiveAdRestriction (formData R) (semiSimplexFace (1 : Fin 2))
        (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw)=
      projectiveAdOfVertexComplex (formData R) (0+1) (atVertexDegree (zeroForm R)) :=
    projectiveAdOfEdgePair_vertex_one (formData R) _ _ (coneEdge z ι a w w' hz hι hι2 ha hwd hw)
  rw [h]
  refine Subtype.ext (vertex_ext _ _ (canonicalZeroProjectiveChain (SingleObj R))
    ((projectiveAdOfVertexComplex_chain (formData R) (0+1) _ _).trans
      (castPoincareComplex_chain (formData R) vertexDegree (zeroForm R))) rfl ?_)
  rw [zeroChain_structure _ (quasiSymmetricPush _ _ _ _),zeroChain_structure _ (quasiSymmetricPush _ _ _ _)]

theorem mapEdge_face_vertex (kz : f z*star (f z)=1) (kι : star (f ι) = -f ι) (kι2 : f ι*f ι = -1) :
    projectiveAdRestriction (formData ℂ) (semiSimplexFace (0 : Fin 2))
        (mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw)=aVertex (f z) (f ι) kz kι kι2 := by
  apply Subtype.ext
  change (mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData ℂ)
    (ringFunctor_adjoint f hf) (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val).restrict (formData ℂ)
      (semiSimplexFace (0 : Fin 2))=_
  rw [← mapProjectiveAdData_restrict]
  have h := congrArg Subtype.val (coneEdge_face_vertex z ι a w w' hz hι hι2 ha hwd hw)
  exact (congrArg (mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData ℂ)
    (ringFunctor_adjoint f hf)) h).trans (map_aVertex f hf z ι hz hι hι2 kz kι kι2)

theorem mapEdge_zero_face :
    projectiveAdRestriction (formData ℂ) (semiSimplexFace (1 : Fin 2))
        (mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw)=stageZero (singleObjAdjointData ℂ) (0+1) 0 := by
  apply Subtype.ext
  change (mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData ℂ)
    (ringFunctor_adjoint f hf) (coneEdgeAd z ι a w w' hz hι hι2 ha hwd hw).val).restrict (formData ℂ)
      (semiSimplexFace (1 : Fin 2))=_
  rw [← mapProjectiveAdData_restrict]
  have h := congrArg Subtype.val (coneEdge_face_zero z ι a w w' hz hι hι2 ha hwd hw)
  exact (congrArg (mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData ℂ)
    (ringFunctor_adjoint f hf)) h).trans
      (mapZeroProjectiveAdDataAt (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData ℂ)
        (ringFunctor_adjoint f hf) (0+1) _)

end Mapped

theorem face_zero_obj (e : stageAd (singleObjAdjointData ℂ) (0+1) 1)
    (face : projectiveAdRestriction (formData ℂ) (semiSimplexFace (1 : Fin 2)) e=
      stageZero (singleObjAdjointData ℂ) (0+1) 0) :
    e.val.chain.obj ((Over.map (semiSimplexFace (1 : Fin 2))).obj
        (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))=canonicalZeroProjectiveChain (SingleObj ℂ) :=
  congrArg (fun t : stageAd (singleObjAdjointData ℂ) (0+1) 0 =>
    t.val.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))) face

section Difference

local instance facetSingleObjLinear (T : Type) [Ring T] [Algebra ℂ T] :
    CategoryTheory.Linear ℂ (SingleObj T) where
  homModule _ _ := inferInstanceAs (Module ℂ T)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : T) (f : T)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : T) (f : T)

variable {R : Type} [CommRing R] [StarRing R] (f₀ f₁ : R →+* ℂ) (hf₀ : ∀ x, f₀ (star x)=star (f₀ x))
    (hf₁ : ∀ x, f₁ (star x)=star (f₁ x))
    (z ι a w w' : R) (hz : z*star z=1) (hι : star ι = -ι) (hι2 : ι*ι = -1)
    (ha : a-star a=ι) (hwd : w=ι*z-(1+z)*a) (hw : w*w'=1)

theorem mapEdge_common_face (z₀ : f₀ z=1) (z₁ : f₁ z=1) (same : f₀ ι=f₁ ι) :
    projectiveAdRestriction (formData ℂ) (semiSimplexFace (0 : Fin 2))
        (mapConeEdge f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw)=
      projectiveAdRestriction (formData ℂ) (semiSimplexFace (0 : Fin 2))
        (mapConeEdge f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw) := by
  have kz (f : R →+* ℂ) (z1 : f z=1) : f z*star (f z)=1 := by rw [z1,star_one,one_mul]
  have kι (f : R →+* ℂ) (hf : ∀ x, f (star x)=star (f x)) : star (f ι) = -f ι := by rw [← hf,hι,map_neg]
  have kι2 (f : R →+* ℂ) : f ι*f ι = -1 := by rw [← map_mul,hι2,map_neg,map_one]
  rw [mapEdge_face_vertex f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw (kz f₀ z₀) (kι f₀ hf₀) (kι2 f₀),
    mapEdge_face_vertex f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw (kz f₁ z₁) (kι f₁ hf₁) (kι2 f₁)]
  exact aVertex_congr (z₀.trans z₁.symm) same _ _ _ _ _ _

theorem coneEdge_not_homologous (z₀ : f₀ z=1) (z₁ : f₁ z=1) (same : f₀ ι=f₁ ι)
    (w₀ : f₀ w = -1) (w₁ : f₁ w=1)
    (y : (canonicalProjectiveStableData (singleObjAdjointData ℂ)).stableChains.X (-0+1))
    (hy : (canonicalProjectiveStableData (singleObjAdjointData ℂ)).stableChains.d (-0+1) (-0) y=
      (canonicalProjectiveStableData (singleObjAdjointData ℂ)).stableGenerator (0+1) 1 (-0) (by omega)
          (mapConeEdge f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw)-
        (canonicalProjectiveStableData (singleObjAdjointData ℂ)).stableGenerator (0+1) 1 (-0) (by omega)
          (mapConeEdge f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw)) : False := by
  obtain ⟨σ,B,s₀,s₁,s₂,torsion⟩ := stageEdge_difference_filling (singleObjAdjointData ℂ)
    karoubiComplexUniqueHalf (complexRingProjectiveImaginary ℂ) 0 _ _
    (mapEdge_common_face f₀ f₁ hf₀ hf₁ z ι a w w' hz hι hι2 ha hwd hw z₀ z₁ same)
    (mapEdge_zero_face f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw)
    (mapEdge_zero_face f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw) y hy
  have hsquare : semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (1 : Fin 3)=
      semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (0 : Fin 3) := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_comp,SemiSimplexCategory.homEquiv_comp]
    apply DFunLike.ext
    intro x
    change SemiSimplexCategory.homEquiv (semiSimplexFace (1 : Fin 3))
        (SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 2)) x)=
      SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 3))
        (SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 2)) x)
    rw [face_apply,face_apply,face_apply]
    obtain rfl : x=0 := Fin.fin_one_eq_zero x
    rfl
  have r₀ : σ.val.restrict (formData ℂ) (semiSimplexFace (0 : Fin 3))=
      (mapConeEdge f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw).val := congrArg Subtype.val s₀
  have r₁ : σ.val.restrict (formData ℂ) (semiSimplexFace (1 : Fin 3))=
      (mapConeEdge f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw).val := congrArg Subtype.val s₁
  have r₂ : σ.val.restrict (formData ℂ) (semiSimplexFace (2 : Fin 3))=
      coneAdDataAt (formData ℂ) (canonicalZeroProjectiveChain (SingleObj ℂ))
        (canonicalZeroProjectiveChain_isZero (SingleObj ℂ)) B.val := congrArg Subtype.val s₂
  have o (i : Fin 3) : (Over.map (semiSimplexFace i)).obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      faceObj i := congrArg CategoryTheory.Over.mk (Category.id_comp _)
  have v₀ : (Over.map (semiSimplexFace (0 : Fin 3))).obj (edgeFacet 0).obj=apexObj := rfl
  have v₁ : (Over.map (semiSimplexFace (1 : Fin 3))).obj (edgeFacet 0).obj=apexObj :=
    congrArg CategoryTheory.Over.mk hsquare
  have h₀ := (face_obj σ.val 0 _ r₀ (o 0)).trans (mapEdge_top f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw z₀)
  have h₁ := (face_obj σ.val 1 _ r₁ (o 1)).trans (mapEdge_top f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw z₁)
  have hV := (face_obj σ.val 0 _ r₀ v₀).trans (mapEdge_vertex f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw z₀)
  have m (i : Fin 3) (f : R →+* ℂ) (hf : ∀ x, f (star x)=star (f x)) (z1 : f z=1)
      (r : σ.val.restrict (formData ℂ) (semiSimplexFace i)=(mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw).val)
      (v : (Over.map (semiSimplexFace i)).obj (edgeFacet 0).obj=apexObj)
      (b : apexObj ⟶ faceObj i) :
      σ.val.chain.map b ≫ eqToHom ((face_obj σ.val i _ r (o i)).trans
          (mapEdge_top f hf z ι a w w' hz hι hι2 ha hwd hw z1))=
        eqToHom ((face_obj σ.val i _ r v).trans
          (mapEdge_vertex f hf z ι a w w' hz hι hι2 ha hwd hw z1)) ≫ inclusionMap :=
    hom_transport _ _ (face_map σ.val i _ r (projectiveAdTopInclusion (edgeFacet 0).obj) v (o i) b)
      (face_obj σ.val i _ r v) (face_obj σ.val i _ r (o i)) _ _ inclusionMap
      (mapEdge_inclusion f hf z ι a w w' hz hι hι2 ha hwd hw z1)
  have p (i : Fin 3) (f : R →+* ℂ) (hf : ∀ x, f (star x)=star (f x)) (z1 : f z=1)
      (r : σ.val.restrict (formData ℂ) (semiSimplexFace i)=(mapConeEdge f hf z ι a w w' hz hι hι2 ha hwd hw).val) :
      quasiSymmetricPush (formData ℂ) (eqToHom ((face_obj σ.val i _ r (o i)).trans
          (mapEdge_top f hf z ι a w w' hz hι hι2 ha hwd hw z1))) _ (σ.val.pairing (faceObj i))=
        (linePairing topColumn ((nPairing z a w).map f) 0 0 0 _,fun _ => 0) := by
    have q := push_heq (face_obj σ.val i _ r (o i)) _ _ _ (face_pairing σ.val i _ r (o i))
      (eqToHom (mapEdge_top f hf z ι a w w' hz hι hι2 ha hwd hw z1))
    rw [eqToHom_trans] at q
    exact q.trans (mapEdge_top_pairing f hf z ι a w w' hz hι hι2 ha hwd hw z1)
  have value (f : R →+* ℂ) (hf : ∀ x, f (star x)=star (f x)) (z1 : f z=1) :
      (nPairing z a w).map f 1 1 = -2*star (f w) := by
    change f (-(1+z)*star w)=_
    rw [map_mul,map_neg,map_add,map_one,z1,hf]
    ring
  have vertices (E : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)) (hE : E.left.len=0)
      (avoid : ∀ x, SemiSimplexCategory.homEquiv E.hom x ≠ 2) : IsZero (σ.val.chain.obj E) := by
    have zero (i : Fin 3) (e : stageAd (singleObjAdjointData ℂ) (0+1) 1)
        (r : σ.val.restrict (formData ℂ) (semiSimplexFace i)=e.val)
        (face : projectiveAdRestriction (formData ℂ) (semiSimplexFace (1 : Fin 2)) e=
          stageZero (singleObjAdjointData ℂ) (0+1) 0)
        (v : (Over.map (semiSimplexFace i)).obj (edgeFacet 1).obj=E) : IsZero (σ.val.chain.obj E) := by
      have o1 : (Over.map (semiSimplexFace (1 : Fin 2))).obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))=
          (edgeFacet 1).obj := congrArg CategoryTheory.Over.mk (Category.id_comp _)
      have hz0 := face_zero_obj e face
      rw [o1] at hz0
      rw [face_obj σ.val i _ r v,hz0]
      exact canonicalZeroProjectiveChain_isZero (SingleObj ℂ)
    rcases E with ⟨⟨n⟩,u,g⟩
    obtain rfl : n=0 := hE
    cases u
    have key (x : Fin 3) (hx : SemiSimplexCategory.homEquiv g (0 : Fin 1)=x) (i : Fin 3)
        (hi : i.succAbove 0=x) : semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace i=g := by
      apply SemiSimplexCategory.hom_ext
      rw [SemiSimplexCategory.homEquiv_comp]
      apply DFunLike.ext
      intro y
      change SemiSimplexCategory.homEquiv (semiSimplexFace i)
          (SemiSimplexCategory.homEquiv (semiSimplexFace (1 : Fin 2)) y)=SemiSimplexCategory.homEquiv g y
      rw [face_apply,face_apply]
      obtain rfl : y=0 := Fin.fin_one_eq_zero y
      exact hi.trans hx.symm
    have cases3 (x : Fin 3) (hx : x ≠ 2) : x=0 ∨ x=1 := by omega
    rcases cases3 _ (avoid (0 : Fin 1)) with h|h
    · exact zero 1 _ r₁ (mapEdge_zero_face f₁ hf₁ z ι a w w' hz hι hι2 ha hwd hw)
        (congrArg CategoryTheory.Over.mk (key 0 h 1 rfl))
    · exact zero 0 _ r₀ (mapEdge_zero_face f₀ hf₀ z ι a w w' hz hι hι2 ha hwd hw)
        (congrArg CategoryTheory.Over.mk (key 1 h 0 rfl))
  have top : projectiveAdTopPoincare (formData ℂ) σ.val := by
    have t := σ.property.2.2 (⟨2⟩ : SemiSimplexCategory) (𝟙 _)
    rwa [ProjectiveAdData.restrict_id] at t
  let Bc := projectiveAdVertexComplex (formData ℂ) 0 B
  have noProper (E : (properSimplexFaces (⟨0⟩ : SemiSimplexCategory)).FullSubcategory) :
      IsZero (B.val.chain.obj E.obj) := (Nat.not_lt_zero _ E.property).elim
  have degree : (((⟨0⟩ : SemiSimplexCategory).len : ℤ)-0)= -0 := rfl
  have Bchain : Bc.chain=B.val.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)) :=
    (castPoincareComplex_chain (formData ℂ) degree (projectiveAdClosedComplex (formData ℂ) B noProper)).trans
      (projectiveAdClosedComplex_chain (formData ℂ) B noProper)
  have Bpairing : HEq (quasiOfSymmetric (formData ℂ) Bc.structureData)
      (B.val.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))) :=
    (castPoincareComplex_pairing (formData ℂ) degree (projectiveAdClosedComplex (formData ℂ) B noProper)).trans
      (projectiveAdClosedComplex_pairing (formData ℂ) B noProper)
  have coneTop : (coneAdDataAt (formData ℂ) (canonicalZeroProjectiveChain (SingleObj ℂ))
        (canonicalZeroProjectiveChain_isZero (SingleObj ℂ)) B.val).chain.obj
          (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      B.val.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)) :=
    (coneAdChainAt_eq (formData ℂ) (canonicalZeroProjectiveChain (SingleObj ℂ))
      (canonicalZeroProjectiveChain_isZero (SingleObj ℂ)) B.val _
      (coneTop_property (⟨0⟩ : SemiSimplexCategory))).trans
      (congrArg B.val.chain.obj (coneTop_strip (⟨0⟩ : SemiSimplexCategory)))
  have hB : σ.val.chain.obj (faceObj 2)=Bc.chain :=
    (face_obj σ.val 2 _ r₂ (o 2)).trans (coneTop.trans Bchain.symm)
  have pB : HEq (σ.val.pairing (faceObj 2)) (quasiOfSymmetric (formData ℂ) Bc.structureData) :=
    (face_pairing σ.val 2 _ r₂ (o 2)).trans
      ((coneAdDataAt_topPairing_heq (formData ℂ) _ _ B.val).trans Bpairing.symm)
  have vanishing : integerScalarProjectiveLZeroEquiv (symmetricLClass (formData ℂ) Bc)=0 := by
    have h := congrArg (fun t => TensorProduct.rid ℤ ℚ (LinearMap.lTensor ℚ
      integerScalarProjectiveLZeroEquiv.toAddMonoidHom.toIntLinearMap t)) torsion
    simp only [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_zero,zsmul_eq_mul,mul_one,
      Int.cast_eq_zero] at h
    exact h
  refine triangle_false σ.val top (σ.property.1 _) vertices ((nPairing z a w).map f₀)
    ((nPairing z a w).map f₁) ?_ ?_ h₀ h₁ hV (m 0 f₀ hf₀ z₀ r₀ v₀) (m 1 f₁ hf₁ z₁ r₁ v₁)
    (p 0 f₀ hf₀ z₀ r₀) (p 1 f₁ hf₁ z₁ r₁) Bc hB pB vanishing
  · rw [value f₀ hf₀ z₀,w₀,star_neg,star_one]
    ring
  · rw [value f₁ hf₁ z₁,w₁,star_one]
    ring

end Difference

end Novikov.ConePair
