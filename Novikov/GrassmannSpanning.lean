module

public import Novikov.SpecialCharacteristic
public import Novikov.GaussMapClasses
public import Novikov.LinearClassifying
public import Novikov.ProjectivePontryaginNumbers

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Set HomologicalComplex Convexity
open scoped Simplicial DirectSum BigOperators

namespace Novikov

open PontryaginDef

section SmallBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
variable {ι : Type} (U : ι → Set F) (hinv : ∀ (g : G) (i : ι) (x : F), x ∈ U i → g • x ∈ U i)

def borelSmall : (borelSpace G F).Subcomplex where
  obj n := {z | ∃ i, ∀ t, z.2 t ∈ U i}
  map _ := by
    intro z hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,fun _ => hinv _ i _ (hi _)⟩

theorem borelSmall_fiber_value {q : SimplexCategoryᵒᵖ}
    (s : (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}).obj q) :
    ∃ i, ∀ t, borelValue (F := F) s.val t ∈ U i := by
  obtain ⟨i,hi⟩ := s.property
  exact ⟨i,fun t => hi ⟨t,rfl⟩⟩

theorem borelSmall_vertices [PathConnectedSpace F] (hU : ∀ i, IsOpen (U i))
    (hc : (univ : Set F) ⊆ ⋃ i,U i)
    (a b : (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}) _⦋0⦌) :
    ∃ c : (freeSimplicialComplex (smallSingularSubcomplex (TopCat.of F) U : SSet.{0})).X 1,
      (freeSimplicialComplex (smallSingularSubcomplex (TopCat.of F) U : SSet.{0})).d 1 0 c=
        (Finsupp.single a 1-Finsupp.single b 1 :
          freeSimplicialChain (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}) 0) := by
  let K : SSet.{0} := smallSingularSubcomplex (TopCat.of F) U
  let j : K ⟶ borelFiber F := (smallSingularSubcomplex (TopCat.of F) U).ι
  have : QuasiIso (freeSimplicialComplexMap j) := smallSingularSubcomplex_quasiIso (T := TopCat.of F) U hU hc
  have hj : Function.Injective (freeHomologyMap j 0) :=
    (asIso (homologyMap (freeSimplicialComplexMap j) 0)).toLinearEquiv.injective
  let x : simplicialCycles K 0 :=
    ⟨(Finsupp.single a 1 : freeSimplicialChain K 0),freeSimplicial_vertex_cycle _ _⟩
  let y : simplicialCycles K 0 :=
    ⟨(Finsupp.single b 1 : freeSimplicialChain K 0),freeSimplicial_vertex_cycle _ _⟩
  have h : chainClass (freeSimplicialComplex K) 0 x=chainClass (freeSimplicialComplex K) 0 y := by
    apply hj
    rw [←simplicialCycleMap_class,←simplicialCycleMap_class,chainClass_eq_iff_boundary]
    obtain ⟨c,hc'⟩ := borelFiber_vertices (F := F) (j.app _ a) (j.app _ b)
    refine ⟨c,hc'.trans ?_⟩
    change _=freeSimplicialMap j 0 (Finsupp.single a 1)-freeSimplicialMap j 0 (Finsupp.single b 1)
    rw [freeSimplicialMap_single,freeSimplicialMap_single]
  exact (chainClass_eq_iff_boundary _ _ x y).mp h

def borelSmallCoordinates (x : (monoidClassifying G).Elements) :
    fiberObject ((borelSmall U hinv).ι ≫ borelProjection G F) x ⟶
      simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop)
        (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}) where
  app q := TypeCat.ofHom fun w =>
    (SSet.stdSimplex.objEquiv.{0}.symm w.val.1,
      ⟨borelSimplex (borelTwist (borelChartTwist x.val w.val.1)⁻¹ w.val.2.val.2),by
        obtain ⟨i,hi⟩ := w.val.2.property
        refine ⟨i,?_⟩
        rintro y ⟨t,rfl⟩
        change borelValue (F := F) (borelSimplex (borelTwist (borelChartTwist x.val w.val.1)⁻¹ w.val.2.val.2)) t ∈ U i
        rw [borelValue_borelSimplex]
        exact hinv _ i _ (hi t)⟩)
  naturality q r g := by
    apply ConcreteCategory.hom_ext
    intro w
    refine Prod.ext rfl (Subtype.ext ?_)
    exact congrArg (fun z => z.2) (ConcreteCategory.congr_hom ((borelFiberCoordinates (F := F) x).naturality g)
      (⟨(w.val.1,w.val.2.val),w.property⟩ : (fiberObject (borelProjection G F) x).obj q))

def borelSmallInclude (a : SimplexCategory) :
    simplicialProduct (SSet.stdSimplex.{0}.obj a) (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}) ⟶
      borelProduct F a where
  app _ := TypeCat.ofHom fun z => (z.1,z.2.val)
  naturality _ _ _ := rfl

def borelSmallLift (x : (monoidClassifying G).Elements) :
    simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}) ⟶
      (borelSmall U hinv : SSet.{0}) :=
  Subfunctor.lift (borelSmallInclude U x.obj.unop ≫ borelChart (F := F) x.val) (by
    rintro q _ ⟨z,rfl⟩
    obtain ⟨i,hi⟩ := borelSmall_fiber_value U z.2
    exact ⟨i,fun t => hinv _ i _ (hi t)⟩)

def borelSmallChart (x : (monoidClassifying G).Elements) :
    simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop)
        (smallSingularSubcomplex (TopCat.of F) U : SSet.{0}) ⟶
      fiberObject ((borelSmall U hinv).ι ≫ borelProjection G F) x :=
  borelFiberLift ((borelSmall U hinv).ι ≫ borelProjection G F) x
    (fun _ z => SSet.stdSimplex.objEquiv.{0} z.1) (borelSmallLift U hinv x) (fun _ _ _ _ => rfl) (fun _ _ => rfl)

theorem borelSmallCoordinates_chart (x : (monoidClassifying G).Elements) :
    borelSmallCoordinates U hinv x ≫ borelSmallChart U hinv x=𝟙 _ := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro w
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (borelFiberCoordinates_chart (F := F) x) q)
    (⟨(w.val.1,w.val.2.val),w.property⟩ : (fiberObject (borelProjection G F) x).obj q)
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  exact congrArg (fun z => z.val.2) h

theorem borelSmall_homology_bijective [PathConnectedSpace F] (hU : ∀ i, IsOpen (U i))
    (hc : (univ : Set F) ⊆ ⋃ i,U i) (N n : ℕ) (hn : n<N)
    (hvan : ∀ j, j+1<N → Limits.IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1))) :
    Function.Bijective (freeHomologyMap ((borelSmall U hinv).ι ≫ borelProjection G F) n) := by
  let K : SSet.{0} := smallSingularSubcomplex (TopCat.of F) U
  let p : F := Classical.choice PathConnectedSpace.nonempty
  have hp : ∃ i, p ∈ U i := mem_iUnion.mp (hc (mem_univ p))
  let c₀ : K _⦋0⦌ := ⟨borelSimplex (ContinuousMap.const _ p),by
    obtain ⟨i,hi⟩ := hp
    refine ⟨i,?_⟩
    rintro y ⟨t,rfl⟩
    change borelValue (F := F) (borelSimplex (ContinuousMap.const _ p)) t ∈ U i
    rw [borelValue_borelSimplex]
    exact hi⟩
  refine freeHomologyMap_bijective_of_acyclic_fibers _ N n hn
    (fun x => (borelSmallChart U hinv x).app _
      (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋0⦌ x.obj.unop 0),c₀))
    (fun x a b => ?_) (fun x j hj w hw => ?_)
  · let P := simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) K
    let π := simplicialProductSnd (SSet.stdSimplex.{0}.obj x.obj.unop) K
    let u : P _⦋0⦌ := (borelSmallCoordinates U hinv x).app _ a
    let v : P _⦋0⦌ := (borelSmallCoordinates U hinv x).app _ b
    have hprod : ∃ c : (freeSimplicialComplex P).X 1, (freeSimplicialComplex P).d 1 0 c=
        (Finsupp.single u 1-Finsupp.single v 1 : freeSimplicialChain P 0) := by
      let y : simplicialCycles P 0 :=
        ⟨(Finsupp.single u 1 : freeSimplicialChain P 0),freeSimplicial_vertex_cycle _ _⟩
      let y' : simplicialCycles P 0 :=
        ⟨(Finsupp.single v 1 : freeSimplicialChain P 0),freeSimplicial_vertex_cycle _ _⟩
      have h : chainClass (freeSimplicialComplex P) 0 y=chainClass (freeSimplicialComplex P) 0 y' := by
        apply (simplicialProductSnd_homology_bijective K x.obj.unop 0).1
        rw [←simplicialCycleMap_class,←simplicialCycleMap_class,chainClass_eq_iff_boundary]
        obtain ⟨c,hc'⟩ := borelSmall_vertices U hU hc (π.app _ u) (π.app _ v)
        refine ⟨c,hc'.trans ?_⟩
        change _=freeSimplicialMap π 0 (Finsupp.single u 1)-freeSimplicialMap π 0 (Finsupp.single v 1)
        rw [freeSimplicialMap_single,freeSimplicialMap_single]
      exact (chainClass_eq_iff_boundary _ _ y y').mp h
    obtain ⟨c,hc'⟩ := hprod
    refine ⟨freeSimplicialMap (borelSmallChart U hinv x) 1 c,
      borel_boundary_retract _ _ (borelSmallCoordinates_chart U hinv x) 0 _ c (hc'.trans ?_)⟩
    change _=freeSimplicialMap (borelSmallCoordinates U hinv x) 0 (Finsupp.single a 1-Finsupp.single b 1)
    rw [map_sub,freeSimplicialMap_single,freeSimplicialMap_single]
  · let P := simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) K
    have hw' : (freeSimplicialComplex P).d (j+1) j
        (freeSimplicialMap (borelSmallCoordinates U hinv x) (j+1) w)=0 := by
      have h := ConcreteCategory.congr_hom
        ((freeSimplicialComplexMap (borelSmallCoordinates U hinv x)).comm (j+1) j) w
      change (freeSimplicialComplex P).d (j+1) j
          (freeSimplicialMap (borelSmallCoordinates U hinv x) (j+1) w)=
        freeSimplicialMap (borelSmallCoordinates U hinv x) j
          ((freeSimplicialComplex (fiberObject ((borelSmall U hinv).ι ≫ borelProjection G F) x)).d (j+1) j w) at h
      rw [h,hw]
      exact map_zero _
    have hK : Limits.IsZero ((freeSimplicialComplex K).homology (j+1)) :=
      Limits.IsZero.of_iso (hvan j hj) (smallSingularSubcomplexHomologyIso (T := TopCat.of F) U hU hc (j+1) ≪≫
        (freeSingularHomologyIso (TopCat.of F) (j+1)).symm)
    let y : simplicialCycles P (j+1) :=
      ⟨freeSimplicialMap (borelSmallCoordinates U hinv x) (j+1) w,LinearMap.mem_ker.mpr hw'⟩
    have hy : chainClass (freeSimplicialComplex P) (j+1) y=0 := by
      apply (simplicialProductSnd_homology_bijective K x.obj.unop (j+1)).1
      have : Subsingleton ((freeSimplicialComplex K).homology (j+1)) := ModuleCat.subsingleton_of_isZero hK
      exact Subsingleton.elim _ _
    obtain ⟨b,hb⟩ := (chainClass_zero_iff_boundary _ _ y).mp hy
    exact ⟨_,borel_boundary_retract _ _ (borelSmallCoordinates_chart U hinv x) (j+1) w b hb⟩

end SmallBorel

variable {q k d : ℕ}

def frameJoin (hq : q = k+d) (A : Matrix (Fin q) (Fin k) ℝ) (B : Matrix (Fin q) (Fin d) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (fromCols A B).submatrix id (finSumFinEquiv.trans (finCongr hq.symm)).symm

theorem frameJoin_mul_transpose (hq : q = k+d) (A : Matrix (Fin q) (Fin k) ℝ) (B : Matrix (Fin q) (Fin d) ℝ) :
    frameJoin hq A B*(frameJoin hq A B)ᵀ=A*Aᵀ+B*Bᵀ := by
  unfold frameJoin
  rw [transpose_submatrix,submatrix_mul_equiv,transpose_fromCols,fromCols_mul_fromRows,submatrix_id_id]

theorem frameJoin_orthogonal (hq : q = k+d) (A : Frame q k) (B : Frame q d) (h : A.valᵀ*B.val=0) :
    (frameJoin hq A.val B.val)ᵀ*frameJoin hq A.val B.val=1 := by
  have h' : B.valᵀ*A.val=0 := by
    have := congrArg Matrix.transpose h
    rwa [transpose_mul,transpose_transpose,transpose_zero] at this
  unfold frameJoin
  rw [transpose_submatrix,←submatrix_mul _ _ _ id _ Function.bijective_id,transpose_fromCols,
    fromRows_mul_fromCols,A.property,B.property,h,h',fromBlocks_one,submatrix_one_equiv]

theorem frameJoin_mul_right (hq : q = k+d) (A : Matrix (Fin q) (Fin k) ℝ) (B : Matrix (Fin q) (Fin d) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) (h : Matrix (Fin d) (Fin d) ℝ) :
    (frameJoin hq (A*g) (B*h)).det=(frameJoin hq A B).det*(g.det*h.det) := by
  let e : Fin k ⊕ Fin d ≃ Fin q := finSumFinEquiv.trans (finCongr hq.symm)
  have he : frameJoin hq (A*g) (B*h)=frameJoin hq A B*(fromBlocks g 0 0 h).submatrix e.symm e.symm := by
    change (fromCols (A*g) (B*h)).submatrix id e.symm=
      (fromCols A B).submatrix id e.symm*(fromBlocks g 0 0 h).submatrix e.symm e.symm
    rw [submatrix_mul_equiv,fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add]
  rw [he,det_mul,det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

abbrev FramePair (hq : q = k+d) :=
  {p : Frame q k × Frame q d // p.1.valᵀ*p.2.val=0 ∧ (frameJoin hq p.1.val p.2.val).det=1}

instance framePair_compact (hq : q = k+d) : CompactSpace (FramePair hq) := by
  refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
  have h₁ : Continuous fun p : Frame q k × Frame q d => p.1.val := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : Frame q k × Frame q d => p.2.val := continuous_subtype_val.comp continuous_snd
  refine (isClosed_eq (h₁.matrix_transpose.matrix_mul h₂) continuous_const).inter
    (isClosed_eq (Continuous.matrix_det ?_) continuous_const)
  refine continuous_matrix fun a b => ?_
  change Continuous fun p : Frame q k × Frame q d =>
    fromCols p.1.val p.2.val a ((finSumFinEquiv.trans (finCongr hq.symm)).symm b)
  cases (finSumFinEquiv.trans (finCongr hq.symm)).symm b with
  | inl j => exact h₁.matrix_elem a j
  | inr j => exact h₂.matrix_elem a j

theorem exists_framePair (hq : q = k+d) (hk : 0<k) (B : Frame q d) : ∃ p : FramePair hq, p.val.2=B := by
  obtain ⟨A,hA,hA'⟩ := exists_complementFrame (show q = d+k by omega)
    (Quotient.mk (frameSetoid q d) B)
  change A*Aᵀ=1-B.val*B.valᵀ at hA'
  have h₀ : Aᵀ*B.val=0 := by
    have h₁ : A*(Aᵀ*B.val)=0 := by
      rw [←Matrix.mul_assoc,hA',Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,B.property,Matrix.mul_one,
        sub_self]
    have h₂ := congrArg (Aᵀ*·) h₁
    simpa only [←Matrix.mul_assoc,hA,Matrix.one_mul,Matrix.mul_zero] using h₂
  have h₁ := frameJoin_orthogonal hq ⟨A,hA⟩ B h₀
  have h₂ : (frameJoin hq A B.val).det*(frameJoin hq A B.val).det=1 := by
    have := congrArg Matrix.det h₁
    rwa [det_mul,det_transpose,det_one] at this
  rcases mul_self_eq_one_iff.mp h₂ with h | h
  · exact ⟨⟨(⟨A,hA⟩,B),h₀,h⟩,rfl⟩
  let D : Matrix (Fin k) (Fin k) ℝ := diagonal (Function.update 1 ⟨0,hk⟩ (-1))
  have hD : Dᵀ*D=1 := by
    rw [diagonal_transpose,diagonal_mul_diagonal,←diagonal_one]
    refine congrArg diagonal (funext fun j => ?_)
    by_cases hj : j=⟨0,hk⟩
    · subst hj
      rw [Function.update_self,neg_mul_neg,one_mul]
    · rw [Function.update_of_ne hj,Pi.one_apply,one_mul]
  have hDdet : D.det=-1 := by
    rw [det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp only [Pi.one_apply,Finset.prod_const_one,mul_one]
  have hA₂ : (A*D)ᵀ*(A*D)=1 := by
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ,hA,Matrix.one_mul,hD]
  refine ⟨⟨(⟨A*D,hA₂⟩,B),?_,?_⟩,rfl⟩
  · change (A*D)ᵀ*B.val=0
    rw [transpose_mul,Matrix.mul_assoc,h₀,Matrix.mul_zero]
  · change (frameJoin hq (A*D) B.val).det=1
    have h₃ := frameJoin_mul_right hq A B.val D 1
    rw [Matrix.mul_one] at h₃
    rw [h₃,h,hDdet,det_one,mul_one,neg_mul_neg,one_mul]

theorem framePair_complement (hq : q = k+d) (p : FramePair hq) :
    p.val.1.val*p.val.1.valᵀ=1-p.val.2.val*p.val.2.valᵀ := by
  have h := mul_eq_one_comm.mp (frameJoin_orthogonal hq p.val.1 p.val.2 p.property.1)
  rw [frameJoin_mul_transpose] at h
  exact eq_sub_of_add_eq h

theorem framePair_plane (hq : q = k+d) (p p' : FramePair hq) (h : p.val.2=p'.val.2) :
    Quotient.mk (frameSetoid q k) p.val.1=Quotient.mk (frameSetoid q k) p'.val.1 := by
  obtain ⟨⟨A,B⟩,hAB,hdet⟩ := p
  obtain ⟨⟨A',B'⟩,hAB',hdet'⟩ := p'
  change B=B' at h
  subst h
  have h₁ : A.val*A.valᵀ=A'.val*A'.valᵀ :=
    (framePair_complement hq ⟨(A,B),hAB,hdet⟩).trans (framePair_complement hq ⟨(A',B),hAB',hdet'⟩).symm
  let g := A.valᵀ*A'.val
  have h₂ : A.val*g=A'.val := by
    change A.val*(A.valᵀ*A'.val)=A'.val
    rw [←Matrix.mul_assoc,h₁,Matrix.mul_assoc,A'.property,Matrix.mul_one]
  have h₃ : gᵀ*g=1 := by
    change (A.valᵀ*A'.val)ᵀ*(A.valᵀ*A'.val)=1
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    change A'.valᵀ*(A.val*g)=1
    rw [h₂,A'.property]
  have h₄ : g.det=1 := by
    have h₅ := frameJoin_mul_right hq A.val B.val g 1
    rw [Matrix.mul_one,h₂,hdet',hdet,det_one,mul_one,one_mul] at h₅
    exact h₅.symm
  exact Quotient.sound (s := frameSetoid q k)
    ⟨g,mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr h₃,h₄⟩,h₂.symm⟩

def framePairSecond (hq : q = k+d) : C(FramePair hq,Frame q d) :=
  ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩

theorem framePairSecond_quotient (hq : q = k+d) (hk : 0<k) : Topology.IsQuotientMap (framePairSecond hq) := by
  refine IsClosedMap.isQuotientMap (framePairSecond hq).continuous.isClosedMap
    (framePairSecond hq).continuous fun B => ?_
  exact exists_framePair hq hk B

def framePairFirst (hq : q = k+d) : C(FramePair hq,OrientedPlane q k) :=
  ⟨fun p => Quotient.mk (frameSetoid q k) p.val.1,
    continuous_quotient_mk'.comp (continuous_fst.comp continuous_subtype_val)⟩

def complementPlane (hq : q = k+d) (hk : 0<k) : C(Frame q d,OrientedPlane q k) :=
  (framePairSecond_quotient hq hk).lift (framePairFirst hq) fun p p' h => framePair_plane hq p p' h

theorem complementPlane_pair (hq : q = k+d) (hk : 0<k) (p : FramePair hq) :
    complementPlane hq hk p.val.2=Quotient.mk (frameSetoid q k) p.val.1 :=
  DFunLike.congr_fun ((framePairSecond_quotient hq hk).lift_comp (framePairFirst hq)
    fun p p' h => framePair_plane hq p p' h) p

theorem complementMatrix_complementPlane (hq : q = k+d) (hk : 0<k) (B : Frame q d) :
    complementMatrix (complementPlane hq hk B)=B.val*B.valᵀ := by
  obtain ⟨p,rfl⟩ := exists_framePair hq hk B
  rw [complementPlane_pair]
  change 1-p.val.1.val*p.val.1.valᵀ=_
  rw [framePair_complement,sub_sub_cancel]

theorem specialFrame_smul_val (g : specialMatrices d) (A : Frame q d) : (g • A).val=A.val*g.val.valᵀ := rfl

theorem special_transpose_mul (g : specialMatrices d) : g.val.valᵀ*g.val.val=1 :=
  (mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.val.property

theorem complementPlane_smul (hq : q = k+d) (hk : 0<k) (g : specialMatrices d) (B : Frame q d) :
    complementPlane hq hk (g • B)=complementPlane hq hk B := by
  obtain ⟨p,rfl⟩ := exists_framePair hq hk B
  have h₁ : p.val.1.valᵀ*(g • p.val.2).val=0 := by
    rw [specialFrame_smul_val,←Matrix.mul_assoc,p.property.1,Matrix.zero_mul]
  have h₂ : (frameJoin hq p.val.1.val (g • p.val.2).val).det=1 := by
    have h := frameJoin_mul_right hq p.val.1.val p.val.2.val 1 g.val.valᵀ
    rw [Matrix.mul_one] at h
    rw [specialFrame_smul_val,h,p.property.2,det_one,one_mul,one_mul,det_transpose]
    exact specialMatrices_det g
  rw [complementPlane_pair hq hk p]
  exact complementPlane_pair hq hk ⟨(p.val.1,g • p.val.2),h₁,h₂⟩

def complementCover (hq : q = k+d) (hk : 0<k) (w : OrientedPlane q k) : Set (Frame q d) :=
  complementPlane hq hk ⁻¹' planeCover w

theorem complementCover_invariant (hq : q = k+d) (hk : 0<k) (g : specialMatrices d) (w : OrientedPlane q k)
    (B : Frame q d) (h : B ∈ complementCover hq hk w) : g • B ∈ complementCover hq hk w := by
  change complementPlane hq hk (g • B) ∈ planeCover w
  rw [complementPlane_smul]
  exact h

abbrev planeBorel (hq : q = k+d) (hk : 0<k) : SSet.{0} :=
  borelSmall (G := specialMatrices d) (complementCover hq hk) (complementCover_invariant hq hk)

def planeBorelSmall (hq : q = k+d) (hk : 0<k) : planeBorel hq hk ⟶ (planeSmall q k : SSet.{0}) where
  app n := TypeCat.ofHom fun z =>
    ⟨((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n).symm ((complementPlane hq hk).comp z.val.2),by
      obtain ⟨w,hw⟩ := z.property
      refine ⟨w,?_⟩
      rw [Equiv.apply_symm_apply]
      rintro y ⟨t,rfl⟩
      exact hw t⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv m).injective
    apply ContinuousMap.ext
    intro t
    change (TopCat.of (OrientedPlane q k)).toSSetObjEquiv m
        (((TopCat.of (OrientedPlane q k)).toSSetObjEquiv m).symm
          ((complementPlane hq hk).comp ((borelSpace (specialMatrices d) (Frame q d)).map a z.val).2)) t=
      (TopCat.of (OrientedPlane q k)).toSSetObjEquiv m
        ((TopCat.toSSet.obj (TopCat.of (OrientedPlane q k))).map a
          (((TopCat.of (OrientedPlane q k)).toSSetObjEquiv n).symm ((complementPlane hq hk).comp z.val.2))) t
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (TopCat.toSSetObjEquiv_naturality_apply a.unop _ t).symm
    rw [Equiv.apply_symm_apply]
    exact complementPlane_smul hq hk _ _

theorem borelTarget_val {n : SimplexCategoryᵒᵖ} (y : (borelSpace (specialMatrices d) (Frame q d)).obj n)
    (i : Fin (n.unop.len+1)) (x : Weight n.unop) :
    (borelTarget y i x).val=(y.2 x).val*(barArrow (A := specialMatrices d) y.1 0 i (Fin.zero_le _) x).val.valᵀ :=
  rfl

theorem borelTarget_gram {n : SimplexCategoryᵒᵖ} (y : (borelSpace (specialMatrices d) (Frame q d)).obj n)
    (i : Fin (n.unop.len+1)) (x : Weight n.unop) :
    (borelTarget y i x).val*leftInverse (borelTarget y i x).val=(y.2 x).val*(y.2 x).valᵀ := by
  have h : leftInverse (borelTarget y i x).val=(borelTarget y i x).valᵀ := by
    rw [leftInverse,(borelTarget y i x).property,inv_one,Matrix.one_mul]
  rw [h,borelTarget_val,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ←Matrix.mul_assoc _ (barArrow (A := specialMatrices d) y.1 0 i (Fin.zero_le _) x).val.val,
    special_transpose_mul,Matrix.one_mul]

def borelFrameSimplex {n : SimplexCategoryᵒᵖ} (y : (borelSpace (specialMatrices d) (Frame q d)).obj n) :
    FrameSimplex q d n.unop where
  frame i := ⟨fun x => (borelTarget y i x).val,continuous_subtype_val.comp (borelTarget y i).continuous⟩
  independent i x := by
    change ((borelTarget y i x).valᵀ*(borelTarget y i x).val).det≠0
    rw [(borelTarget y i x).property,det_one]
    exact one_ne_zero
  spans i j x := (borelTarget_gram y i x).trans (borelTarget_gram y j x).symm

def planeBorelFrames (hq : q = k+d) (hk : 0<k) : planeBorel hq hk ⟶ frameNerve q d where
  app n := TypeCat.ofHom fun z => borelFrameSimplex (n := n) z.val
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro z
    apply FrameSimplex.extensionality
    funext i
    ext1 x
    exact congrArg Subtype.val (DFunLike.congr_fun (borelTarget_map a z.val i) x)

def specialSubtype (d : ℕ) : specialMatrices d →ₜ* OrthogonalMatrices d where
  toFun a := a.val
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val

def specialToLinear (d : ℕ) : specialMatrices d →ₜ* LinearGroup d :=
  (orthogonalToLinear d).comp (specialSubtype d)

theorem borelFrameSimplex_cocycle {n : SimplexCategoryᵒᵖ}
    (y : (borelSpace (specialMatrices d) (Frame q d)).obj n) :
    (borelFrameSimplex y).cocycle=
      linearMatrices (n:=n.unop) ((monoidClassifyingMap (specialToLinear d)).app n y.1) := by
  funext i j
  apply ContinuousMap.ext
  intro x
  let gi := barArrow (A := specialMatrices d) y.1 0 i (Fin.zero_le _) x
  let gj := barArrow (A := specialMatrices d) y.1 0 j (Fin.zero_le _) x
  have h : leftInverse (borelTarget y j x).val=(borelTarget y j x).valᵀ := by
    rw [leftInverse,(borelTarget y j x).property,inv_one,Matrix.one_mul]
  change leftInverse (borelTarget y j x).val*(borelTarget y i x).val=gj.val.val*gi.val.valᵀ
  rw [h,borelTarget_val,borelTarget_val,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ←Matrix.mul_assoc (y.2 x).valᵀ,(y.2 x).property,Matrix.one_mul]

def planeBorelBase (hq : q = k+d) (hk : 0<k) : planeBorel hq hk ⟶ monoidClassifying (specialMatrices d) :=
  (borelSmall (G := specialMatrices d) (complementCover hq hk) (complementCover_invariant hq hk)).ι ≫
    borelProjection (specialMatrices d) (Frame q d)

def planeBorelHomotopy (hq : q = k+d) (hk : 0<k) :
    SSet.Homotopy (planeBorelFrames hq hk) (planeBorelSmall hq hk ≫ planeFrames hq) :=
  frameHomotopy _ _ fun n z i j x => by
    refine (borelTarget_gram (n := n) z.val i x).trans ?_
    refine Eq.trans ?_ (planeFrameSimplex_projector hq ((planeBorelSmall hq hk).app n z) j x).symm
    have h : (TopCat.of (OrientedPlane q k)).toSSetObjEquiv n ((planeBorelSmall hq hk).app n z).val=
        (complementPlane hq hk).comp z.val.2 :=
      Equiv.apply_symm_apply _ _
    refine (complementMatrix_complementPlane hq hk (z.val.2 x)).symm.trans ?_
    exact (congrArg complementMatrix (DFunLike.congr_fun h x)).symm

def planeBorelSingular (hq : q = k+d) (hk : 0<k) :
    planeBorel hq hk ⟶ TopCat.toSSet.obj (TopCat.of (OrientedPlane q k)) :=
  planeBorelSmall hq hk ≫ (planeSmall q k).ι

def universalClass {j : ℕ} (c : LinearStableCochain j) (d : ℕ) :
    simplicialFreeCohomology (monoidClassifying (specialMatrices d)) j :=
  simplicialClassPullback (monoidClassifyingMap (specialToLinear d)) j
    (simplicialFreeCohomologyClass (linearCocycle c d))

theorem planeTangentClass_borel (hq : q = k+d) (hk : 0<k) {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) :
    simplicialClassPullback (planeBorelSingular hq hk) j
        ((freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) j).toLinearEquiv.dualMap
          (planeTangentClass hq c))=
      simplicialClassPullback (planeBorelBase hq hk) j (universalClass c d) := by
  refine LinearMap.ext fun z => ?_
  rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology,
    LinearEquiv.dualMap_apply]
  unfold universalClass
  rw [simplicialClassPullback_apply_homology]
  let E := (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
    isOpen_planeCover univ_subset_iUnion_planeCover j).toLinearEquiv
  have h₁ : (freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) j).toLinearEquiv
      (freeHomologyMap (planeBorelSingular hq hk) j z)=E (freeHomologyMap (planeBorelSmall hq hk) j z) := by
    rw [planeBorelSingular,freeHomologyMap_comp_apply]
    rfl
  refine (congrArg (planeTangentClass hq c) h₁).trans ?_
  change simplicialClassPullback (planeFrames hq) j (simplicialFreeCohomologyClass (frameCochain c))
    (E.symm (E (freeHomologyMap (planeBorelSmall hq hk) j z)))=_
  rw [E.symm_apply_apply,simplicialClassPullback_apply_homology]
  have h₂ : freeHomologyMap (planeFrames hq) j (freeHomologyMap (planeBorelSmall hq hk) j z)=
      freeHomologyMap (planeBorelFrames hq hk) j z := by
    refine (freeHomologyMap_comp_apply _ _ _ _).symm.trans ?_
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (freeSimplicialHomologyMap_homotopy (planeBorelHomotopy hq hk) j)) z).symm
  refine (congrArg (simplicialFreeCohomologyClass (frameCochain c)) h₂).trans ?_
  have h₃ : simplicialClassPullback (planeBorelFrames hq hk) j (simplicialFreeCohomologyClass (frameCochain c))=
      simplicialClassPullback (planeBorelBase hq hk ≫ monoidClassifyingMap (specialToLinear d)) j
        (simplicialFreeCohomologyClass (linearCocycle c d)) := by
    rw [simplicialClassPullback_classes _ _ (frameCochain_closed hc),
      simplicialClassPullback_classes _ _ (linearCocycle_closed hc _)]
    refine congrArg simplicialFreeCohomologyClass (funext fun s => ?_)
    exact congrArg (c d) (borelFrameSimplex_cocycle (n := op ⦋j⦌) s.val)
  have h₄ := LinearMap.congr_fun h₃ z
  rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at h₄
  exact h₄.trans (congrArg (simplicialFreeCohomologyClass (linearCocycle c d))
    (freeHomologyMap_comp_apply _ _ _ _))

theorem universalClass_stabilize {j : ℕ} {c : LinearStableCochain j} (hc : IsLinearStableCocycle c) (d : ℕ) :
    simplicialClassPullback (monoidClassifyingMap (specialStabilize d)) j (universalClass c (d+1))=
      universalClass c d := by
  have h₁ : monoidClassifyingMap (specialStabilize d) ≫ monoidClassifyingMap (specialToLinear (d+1))=
      monoidClassifyingMap (specialToLinear d) ≫ monoidClassifyingMap (linearStabilize d) := by
    have h : (specialToLinear (d+1)).comp (specialStabilize d)=(linearStabilize d).comp (specialToLinear d) :=
      ContinuousMonoidHom.ext fun a => DFunLike.congr_fun (orthogonalToLinear_stabilize d) a.val
    rw [←monoidClassifyingMap_comp,←monoidClassifyingMap_comp,h]
  have h₂ : simplicialClassPullback (monoidClassifyingMap (linearStabilize d)) j
      (simplicialFreeCohomologyClass (linearCocycle c (d+1)))=simplicialFreeCohomologyClass (linearCocycle c d) := by
    rw [simplicialClassPullback_classes _ _ (linearCocycle_closed hc _),linearCocycle_stabilize hc]
  unfold universalClass
  rw [simplicialClassPullback_comp,h₁,←simplicialClassPullback_comp,h₂]

theorem universalClass_include {j a N : ℕ} {c : LinearStableCochain j} (hc : IsLinearStableCocycle c)
    (h : a ≤ N) :
    simplicialClassPullback (monoidClassifyingMap (specialInclude h)) j (universalClass c N)=
      universalClass c a := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [specialInclude_self]
    have h₁ : monoidClassifyingMap (ContinuousMonoidHom.id (specialMatrices a))=𝟙 _ :=
      monoidClassifyingMap_id
    rw [h₁,simplicialClassPullback_identity]
  | succ N h ih =>
    have h₁ : monoidClassifyingMap (specialInclude (h.trans (Nat.le_succ N)))=
        monoidClassifyingMap (specialInclude h) ≫ monoidClassifyingMap (specialStabilize N) := by
      rw [←monoidClassifyingMap_comp,←specialInclude_succ,specialInclude_comp]
    rw [h₁,←simplicialClassPullback_comp,universalClass_stabilize hc]
    exact ih

theorem universalClass_torus (r N : ℕ) (hr : 2*r≤N) (j : ℕ) {c : LinearStableCochain (4*(j+1))}
    (hc : IsLinearStableCocycle c) (hn : LinearNormalizedPontryagin j c) :
    simplicialClassPullback (torusSpecialClassifying r N hr) (4*(j+1)) (universalClass c N)=
      simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r (j+1)) := by
  have h₁ : torusSpecialClassifying r N hr=
      (torusDiagonalClassifying r ≫ monoidClassifyingMap (specialRealification r)) ≫
        monoidClassifyingMap (specialInclude hr) := by
    unfold torusSpecialClassifying
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun f => torusDiagonalClassifying r ≫ f) (monoidClassifyingMap_comp _ _)
  rw [h₁,←simplicialClassPullback_comp,universalClass_include hc]
  unfold universalClass
  rw [simplicialClassPullback_comp]
  have h₂ : (torusDiagonalClassifying r ≫ monoidClassifyingMap (specialRealification r)) ≫
      monoidClassifyingMap (specialToLinear (2*r))=
      torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r)) := by
    have h : (specialToLinear (2*r)).comp (specialRealification r)=
        (orthogonalToLinear (2*r)).comp (unitaryRealificationHom r) :=
      ContinuousMonoidHom.ext fun _ => rfl
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun f => torusDiagonalClassifying r ≫ f) ?_
    exact (monoidClassifyingMap_comp _ _).symm.trans
      ((congrArg monoidClassifyingMap h).trans (monoidClassifyingMap_comp _ _))
  rw [h₂]
  exact linearCocycle_torus j hc hn r

def IsEvenGrade (S : SSet.{0}) (n : ℕ) (x : simplicialEvenCohomologyRing S) : Prop :=
  ∃ a : simplicialEvenCohomology S n, x=DirectSum.of (simplicialEvenCohomology S) n a

theorem isEvenGrade_one (S : SSet.{0}) : IsEvenGrade S 0 1 := ⟨_,rfl⟩

theorem IsEvenGrade.mul {S : SSet.{0}} {n m : ℕ} {x y : simplicialEvenCohomologyRing S}
    (hx : IsEvenGrade S n x) (hy : IsEvenGrade S m y) : IsEvenGrade S (n+m) (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨_,DirectSum.of_mul_of _ _⟩

theorem IsEvenGrade.pow {S : SSet.{0}} {n : ℕ} {x : simplicialEvenCohomologyRing S}
    (hx : IsEvenGrade S n x) (m : ℕ) : IsEvenGrade S (m*n) (x^m) := by
  induction m with
  | zero => rw [Nat.zero_mul,pow_zero]; exact isEvenGrade_one S
  | succ m ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul hx

theorem isEvenGrade_prod {S : SSet.{0}} {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (x : ι → simplicialEvenCohomologyRing S) (h : ∀ l ∈ s, IsEvenGrade S (n l) (x l)) :
    IsEvenGrade S (∑ l ∈ s,n l) (∏ l ∈ s,x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact isEvenGrade_one S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

def squareElementary (i m : ℕ) : MvPolynomial (Fin i) ℕ :=
  ∑ s ∈ (Finset.univ : Finset (Fin i)).powersetCard m,∏ l ∈ s,(MvPolynomial.X l)^2

theorem isHomogeneous_squareElementary (i m : ℕ) : (squareElementary i m).IsHomogeneous (2*m) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have h := MvPolynomial.IsHomogeneous.prod s (fun l => (MvPolynomial.X l : MvPolynomial (Fin i) ℕ)^2)
    (fun _ => 2) fun l _ => by
      simpa using (MvPolynomial.isHomogeneous_X ℕ l).pow 2
  rwa [Finset.sum_const,(Finset.mem_powersetCard.mp hs).2,smul_eq_mul,mul_comm] at h

theorem map_squareElementary (i m : ℕ) :
    MvPolynomial.map (Nat.castRingHom ℚ) (squareElementary i m)=
      MvPolynomial.expand 2 (MvPolynomial.esymm (Fin i) ℚ m) := by
  unfold squareElementary MvPolynomial.esymm
  simp only [map_sum,map_prod,map_pow,MvPolynomial.map_X,MvPolynomial.expand_X]

def torusRootHom (i : ℕ) :
    MvPolynomial (Fin i) ℕ →+* simplicialEvenCohomologyRing (torusClassifyingSimplicialSet i) :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _) (torusChernRingRoot i)

def exponentIndex {i n : ℕ} (e : Fin i →₀ ℕ) (h : ∑ l,e l=n) : torusMonomialIndex i n := ⟨e,h⟩

theorem torusRootHom_homogeneous (i n : ℕ) (R : MvPolynomial (Fin i) ℕ)
    (h : ∀ e ∈ R.support, ∑ l,e l=n) :
    torusRootHom i R=DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet i)) n
      (∑ e ∈ R.support.attach,R.coeff e.val • torusMonomialClass i n (exponentIndex e.val (h e.val e.property))) := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum,map_sum,←Finset.sum_attach R.support]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_nsmul,torusRootHom,MvPolynomial.eval₂Hom_monomial,eq_natCast,nsmul_eq_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),torusMonomialClass_ringProduct]
  rfl

def squareProduct (i : ℕ) (e : Fin i →₀ ℕ) : MvPolynomial (Fin i) ℕ :=
  ∏ j,squareElementary i (j.val+1)^e j

theorem squareWeight {i : ℕ} {P : MvPolynomial (Fin i) ℚ}
    (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i) {e : Fin i →₀ ℕ} (he : e ∈ P.support) :
    ∑ j,e j*(2*(j.val+1))=2*i := by
  have h₁ := hP (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_eq_sum] at h₁
  have h₂ : ∑ j,e j*(2*(j.val+1))=2*∑ j,e j • (j.val+1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring
  rw [h₂,h₁]

theorem isHomogeneous_squareProduct {i : ℕ} (e : Fin i →₀ ℕ) (he : ∑ j,e j*(2*(j.val+1))=2*i) :
    (squareProduct i e).IsHomogeneous (2*i) := by
  have h₁ := MvPolynomial.IsHomogeneous.prod Finset.univ (fun j : Fin i => squareElementary i (j.val+1)^e j)
    (fun j => (2*(j.val+1))*e j) fun j _ => (isHomogeneous_squareElementary i (j.val+1)).pow (e j)
  have h₂ : ∑ j : Fin i,(2*(j.val+1))*e j=2*i := (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans he
  rwa [h₂] at h₁

theorem squareProduct_support {i : ℕ} (e : Fin i →₀ ℕ) (he : ∑ j,e j*(2*(j.val+1))=2*i)
    (a : Fin i →₀ ℕ) (ha : a ∈ (squareProduct i e).support) : ∑ l,a l=2*i := by
  have h₁ := isHomogeneous_squareProduct e he (MvPolynomial.mem_support_iff.mp ha)
  rw [Finsupp.weight_eq_sum] at h₁
  simpa using h₁

theorem eq_zero_of_squareProduct {i : ℕ} (P : MvPolynomial (Fin i) ℚ)
    (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i)
    (h : ∀ a : Fin i →₀ ℕ, ∑ l,a l=2*i →
      ∑ e ∈ P.support,P.coeff e*(((squareProduct i e).coeff a : ℕ) : ℚ)=0) : P=0 := by
  have hsum : ∑ e ∈ P.support,MvPolynomial.C (P.coeff e)*
      MvPolynomial.map (Nat.castRingHom ℚ) (squareProduct i e)=0 := by
    refine MvPolynomial.ext _ _ fun a => ?_
    rw [MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    simp only [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,eq_natCast]
    by_cases ha : ∑ l,a l=2*i
    · exact h a ha
    refine Finset.sum_eq_zero fun e he => ?_
    have h₁ : (squareProduct i e).coeff a=0 := by
      refine (isHomogeneous_squareProduct e (squareWeight hP he)).coeff_eq_zero ?_
      rw [Finsupp.degree_eq_sum]
      exact ha
    rw [h₁,Nat.cast_zero,mul_zero]
  have hexp : MvPolynomial.expand 2 (MvPolynomial.aeval (fun j : Fin i => MvPolynomial.esymm (Fin i) ℚ (j.val+1)) P)=0 := by
    rw [←hsum]
    conv_lhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod]
    simp only [squareProduct,map_prod,map_pow,map_squareElementary]
    rw [MvPolynomial.algebraMap_eq,MvPolynomial.expand_C]
  have haeval : MvPolynomial.aeval (fun j : Fin i => MvPolynomial.esymm (Fin i) ℚ (j.val+1)) P=0 :=
    MvPolynomial.expand_injective two_pos (hexp.trans (map_zero _).symm)
  refine MvPolynomial.esymmAlgHom_injective (σ := Fin i) ℚ (n := i) (by rw [Fintype.card_fin]) ?_
  rw [map_zero]
  exact Subtype.ext (by rw [MvPolynomial.esymmAlgHom_apply,haeval]; rfl)

theorem torusClass_detecting {i n : ℕ} (R : MvPolynomial (Fin i) ℕ) (h : ∀ a ∈ R.support, ∑ l,a l=n)
    (f : torusMonomialIndex i n) :
    (∑ a ∈ R.support.attach,R.coeff a.val • torusMonomialClass i n (exponentIndex a.val (h a.val a.property)))
        (torusDetecting i n f)=
      ((R.coeff (Finsupp.equivFunOnFinite.symm f.val) : ℕ) : ℚ)*(∏ l,((f.val l).factorial : ℚ)) := by
  classical
  have h₁ (a : {a // a ∈ R.support}) :
      (R.coeff a.val • torusMonomialClass i n (exponentIndex a.val (h a.val a.property))) (torusDetecting i n f)=
        if a.val=Finsupp.equivFunOnFinite.symm f.val then
          ((R.coeff a.val : ℕ) : ℚ)*(∏ l,((f.val l).factorial : ℚ)) else 0 := by
    rw [LinearMap.smul_apply,nsmul_eq_mul,torusDetecting_eval]
    have h₂ : (exponentIndex a.val (h a.val a.property) : torusMonomialIndex i n)=f ↔
        a.val=Finsupp.equivFunOnFinite.symm f.val := by
      rw [←Finsupp.equivFunOnFinite.apply_eq_iff_eq,Equiv.apply_symm_apply]
      exact Subtype.ext_iff
    by_cases h₃ : a.val=Finsupp.equivFunOnFinite.symm f.val
    · rw [ite_eq_left (congrArg Subtype.val (h₂.mpr h₃)),ite_eq_left h₃]
    · rw [ite_eq_right fun e => h₃ (h₂.mp (Subtype.ext e)),ite_eq_right h₃,mul_zero]
  rw [LinearMap.sum_apply,Finset.sum_congr rfl fun a _ => h₁ a,
    Finset.sum_attach R.support fun a => if a=Finsupp.equivFunOnFinite.symm f.val then
      ((R.coeff a : ℕ) : ℚ)*(∏ l,((f.val l).factorial : ℚ)) else 0,
    Finset.sum_ite_eq']
  split_ifs with h₄
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h₄,Nat.cast_zero,zero_mul]

theorem planeBorelBase_surjective (hq : q = k+d) (hk : 0<k) (n : ℕ) (hn : n<k) :
    Function.Surjective (freeHomologyMap (planeBorelBase hq hk) n) := by
  have : PathConnectedSpace (Frame q d) := frame_pathConnected q d (by omega)
  exact (borelSmall_homology_bijective (G := specialMatrices d) (complementCover hq hk)
    (complementCover_invariant hq hk) (fun w => (isOpen_planeCover w).preimage
      (complementPlane hq hk).continuous) (fun B _ => mem_iUnion.mpr
      ⟨complementPlane hq hk B,mem_planeCover _⟩) k n hn
    (fun j hj => frame_homology_vanishing q d j (by omega))).surjective

def universalEvenClass (j : ℕ) (c : LinearStableCochain (4*(j+1))) (d : ℕ) :
    simplicialEvenCohomology (monoidClassifying (specialMatrices d)) (2*(j+1)) :=
  show simplicialFreeCohomology (monoidClassifying (specialMatrices d)) (2*(2*(j+1))) from
    (show 4*(j+1)=2*(2*(j+1)) by omega) ▸ universalClass c d

theorem planeBorel_evenClass (hq : q = k+d) (hk : 0<k) (j : ℕ) {c : LinearStableCochain (4*(j+1))}
    (hc : IsLinearStableCocycle c) :
    simplicialEvenPullback (planeBorelSingular hq hk)
        (evenClass (TopCat.of (OrientedPlane q k)) (planeTangentClass hq c))=
      simplicialEvenPullback (planeBorelBase hq hk)
        (DirectSum.of (simplicialEvenCohomology (monoidClassifying (specialMatrices d))) (2*(j+1))
          (universalEvenClass j c d)) := by
  have hdeg : 4*(j+1)=2*(2*(j+1)) := by omega
  have htransport (a b : ℕ) (e : a=b)
      (x : rationalCohomology (TopCat.of (OrientedPlane q k)) a)
      (y : simplicialFreeCohomology (monoidClassifying (specialMatrices d)) a)
      (hxy : simplicialClassPullback (planeBorelSingular hq hk) a
          ((freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) a).toLinearEquiv.dualMap x)=
        simplicialClassPullback (planeBorelBase hq hk) a y) :
      simplicialClassPullback (planeBorelSingular hq hk) b
          ((freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) b).toLinearEquiv.dualMap (e ▸ x))=
        simplicialClassPullback (planeBorelBase hq hk) b (e ▸ y) := by
    subst e
    exact hxy
  rw [evenClass_of _ hdeg,rationalEvenClass,simplicialEvenPullback_of,
    simplicialEvenPullback_of]
  exact congrArg _ (htransport _ _ hdeg _ _ (planeTangentClass_borel hq hk hc))

theorem universalEvenClass_torus (i d j : ℕ) (hd : 2*i≤d) {c : LinearStableCochain (4*(j+1))}
    (hc : IsLinearStableCocycle c) (hn : LinearNormalizedPontryagin j c) :
    simplicialEvenPullback (torusSpecialClassifying i d hd)
        (DirectSum.of (simplicialEvenCohomology (monoidClassifying (specialMatrices d))) (2*(j+1))
          (universalEvenClass j c d))=
      torusRootHom i (squareElementary i (j+1)) := by
  have hdeg : 4*(j+1)=2*(2*(j+1)) := by omega
  have h₁ : simplicialClassPullback (torusSpecialClassifying i d hd) (2*(2*(j+1))) (universalEvenClass j c d)=
      simplicialFreeCohomologyClass (hdeg ▸ torusElementaryPontryaginCochain i (j+1) :
        simplicialCochains (torusClassifyingSimplicialSet i) (2*(2*(j+1)))) := by
    have key : ∀ (a b : ℕ) (e : a=b) (x : simplicialFreeCohomology (monoidClassifying (specialMatrices d)) a)
        (y : simplicialCochains (torusClassifyingSimplicialSet i) a),
        simplicialClassPullback (torusSpecialClassifying i d hd) a x=simplicialFreeCohomologyClass y →
          simplicialClassPullback (torusSpecialClassifying i d hd) b (e ▸ x)=
            simplicialFreeCohomologyClass (e ▸ y) := by
      intro a b e x y hxy
      subst e
      exact hxy
    exact key _ _ hdeg _ _ (universalClass_torus i d hd j hc hn)
  rw [simplicialEvenPullback_of,h₁,torusElementaryPontryagin_ring_eq i (j+1) hdeg]
  unfold squareElementary torusRootHom
  simp only [map_sum,map_prod,map_pow,MvPolynomial.eval₂Hom_X']

theorem planeTangentClass_independent (hq : q = k+d) (i : ℕ) (hk : 4*i<k) (hd : 4*i<d)
    (c : ∀ j : Fin i, LinearStableCochain (4*(j.val+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j : Fin i, LinearNormalizedPontryagin j.val (c j))
    (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i)
    (h : characteristicClassOfPolynomial (TopCat.of (OrientedPlane q k)) i i P hP
      (fun j => planeTangentClass hq (c j))=0) : P=0 := by
  classical
  have hk0 : 0<k := by omega
  let X : TopCat.{0} := TopCat.of (OrientedPlane q k)
  let S := monoidClassifying (specialMatrices d)
  let g := planeBorelSingular hq hk0
  let pr := planeBorelBase hq hk0
  let p (j : Fin i) : rationalCohomology X (4*(j.val+1)) := planeTangentClass hq (c j)
  let u (j : Fin i) : simplicialEvenCohomologyRing S :=
    DirectSum.of (simplicialEvenCohomology S) (2*(j.val+1)) (universalEvenClass j.val (c j) d)
  have hclass (j : Fin i) : simplicialEvenPullback g (evenClass X (p j))=
      simplicialEvenPullback pr (u j) :=
    planeBorel_evenClass hq hk0 j.val (hc j)
  have hM (e : Fin i →₀ ℕ) (he : e ∈ P.support) : IsEvenGrade S (2*i) (∏ j,u j^e j) := by
    rw [←squareWeight hP he]
    exact isEvenGrade_prod _ _ _ fun j _ => IsEvenGrade.pow ⟨_,rfl⟩ _
  have hB (e : Fin i →₀ ℕ) (he : e ∈ P.support) : IsEvenGrade (TopCat.toSSet.obj X) (2*i)
      (∏ j,evenClass X (p j)^e j) := by
    rw [←squareWeight hP he]
    refine isEvenGrade_prod _ _ _ fun j _ => IsEvenGrade.pow ?_ _
    exact ⟨_,evenClass_of X (show 4*(j.val+1)=2*(2*(j.val+1)) by omega) (p j)⟩
  choose m hm using hM
  choose b hb using hB
  let m' (e : Fin i →₀ ℕ) (he : e ∈ P.support) : simplicialFreeCohomology S (2*(2*i)) := m e he
  have hbm (e : Fin i →₀ ℕ) (he : e ∈ P.support) :
      simplicialClassPullback g (2*(2*i)) (b e he)=simplicialClassPullback pr (2*(2*i)) (m e he) := by
    apply DirectSum.of_injective (β := simplicialEvenCohomology (planeBorel hq hk0)) (2*i)
    rw [←simplicialEvenPullback_of,←simplicialEvenPullback_of,←hb e he,←hm e he,map_prod,map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_pow,map_pow,hclass]
  have hzero : ∑ e ∈ P.support.attach,P.coeff e.val • m' e.val e.property=0 := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨z,rfl⟩ := planeBorelBase_surjective hq hk0 (2*(2*i)) (by omega) w
    let E := (freeSingularHomologyIso X (2*(2*i))).toLinearEquiv
    have key : ∀ (n : ℕ) (e : 4*i=n) (x : rationalHomology X n),
        ∃ y : rationalHomology X (4*i), (e ▸ y : rationalHomology X n)=x := by
      intro n e x
      subst e
      exact ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := key (2*(2*i)) (by omega) (E (freeHomologyMap g (2*(2*i)) z))
    have h₀ := LinearMap.congr_fun h y
    rw [characteristicClassOfPolynomial_eval,LinearMap.zero_apply,
      ←Finset.sum_attach P.support] at h₀
    rw [LinearMap.sum_apply,LinearMap.zero_apply,←h₀]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.smul_apply,smul_eq_mul]
    refine congrArg _ ?_
    change m' e.val e.property (freeHomologyMap (planeBorelBase hq hk0) (2*(2*i)) z)=_
    have h₁ := LinearMap.congr_fun (hbm e.val e.property) z
    rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at h₁
    refine h₁.symm.trans ?_
    have h₂ : evenEvaluation X (2*i) (E (freeHomologyMap g (2*(2*i)) z))
        (∏ j,evenClass X (p j)^e.val j)=
          b e.val e.property (freeHomologyMap g (2*(2*i)) z) := by
      rw [hb e.val e.property]
      change (DirectSum.of (simplicialEvenCohomology (TopCat.toSSet.obj X)) (2*i) (b e.val e.property)) (2*i)
        (E.symm (E (freeHomologyMap g (2*(2*i)) z)))=_
      rw [E.symm_apply_apply,DirectSum.of_eq_same]
    refine h₂.symm.trans ?_
    rw [←hy]
  let τ := torusSpecialClassifying i d (show 2*i≤d by omega)
  have hτ (e : Fin i →₀ ℕ) (he : e ∈ P.support) :
      simplicialClassPullback τ (2*(2*i)) (m' e he)=
        ∑ a ∈ (squareProduct i e).support.attach,(squareProduct i e).coeff a.val •
          torusMonomialClass i (2*i)
            (exponentIndex a.val (squareProduct_support e (squareWeight hP he) a.val a.property)) := by
    apply DirectSum.of_injective (β := simplicialEvenCohomology (torusClassifyingSimplicialSet i)) (2*i)
    rw [←simplicialEvenPullback_of,←hm e he,←torusRootHom_homogeneous i (2*i) (squareProduct i e)
      (squareProduct_support e (squareWeight hP he))]
    unfold squareProduct
    rw [map_prod,map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow,map_pow]
    exact congrArg (· ^ e j) (universalEvenClass_torus i d j.val _ (hc j) (hn j))
  refine eq_zero_of_squareProduct P hP fun a ha => ?_
  let f : torusMonomialIndex i (2*i) := ⟨a,ha⟩
  have h₂ := LinearMap.congr_fun hzero (freeHomologyMap τ (2*(2*i)) (torusDetecting i (2*i) f))
  rw [LinearMap.sum_apply,LinearMap.zero_apply] at h₂
  have h₃ (e : {e // e ∈ P.support}) :
      (P.coeff e.val • m' e.val e.property) (freeHomologyMap τ (2*(2*i)) (torusDetecting i (2*i) f))=
        (P.coeff e.val*(((squareProduct i e.val).coeff a : ℕ) : ℚ))*(∏ l,((a l).factorial : ℚ)) := by
    rw [LinearMap.smul_apply,smul_eq_mul,mul_assoc]
    refine congrArg _ ?_
    refine (simplicialClassPullback_apply_homology τ (2*(2*i)) (m' e.val e.property) _).symm.trans ?_
    rw [hτ e.val e.property,torusClass_detecting]
    have h₄ : Finsupp.equivFunOnFinite.symm f.val=a := Finsupp.equivFunOnFinite.symm_apply_apply a
    rw [h₄]
  rw [Finset.sum_congr rfl fun e _ => h₃ e,←Finset.sum_mul] at h₂
  have h₅ := (mul_eq_zero.mp h₂).resolve_right (Finset.prod_ne_zero_iff.mpr fun l _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (Finset.sum_attach P.support fun e => P.coeff e*(((squareProduct i e).coeff a : ℕ) : ℚ)).symm.trans h₅

def partitionExponent (i : ℕ) (K : Nat.Partition i) : Fin i →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => K.parts.count (j.val+1)

theorem monomialParts_partitionExponent (i : ℕ) (K : Nat.Partition i) :
    PontryaginNumbers.monomialParts (partitionExponent i K)=K.parts := by
  refine Multiset.ext.mpr fun m => ?_
  by_cases hm : 0 < m ∧ m ≤ i
  · have h₁ := PontryaginNumbers.count_monomialParts (partitionExponent i K) ⟨m-1,by omega⟩
    have h₂ : (⟨m-1,by omega⟩ : Fin i).val+1=m := by
      change m-1+1=m
      omega
    rw [h₂] at h₁
    rw [h₁]
    change K.parts.count (m-1+1)=_
    rw [show m-1+1=m by omega]
  have h₁ : K.parts.count m=0 := by
    refine Multiset.count_eq_zero.mpr fun h => hm ⟨K.parts_pos h,?_⟩
    exact (Multiset.le_sum_of_mem h).trans_eq K.parts_sum
  rw [h₁,Multiset.count_eq_zero]
  intro h
  obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp h
  have h₂ := Multiset.eq_of_mem_replicate hj
  have := j.isLt
  omega

theorem weight_partitionExponent (i : ℕ) (K : Nat.Partition i) :
    Finsupp.weight (fun j : Fin i => j.val+1) (partitionExponent i K)=i := by
  rw [←PontryaginNumbers.sum_monomialParts,monomialParts_partitionExponent,K.parts_sum]

theorem partitionExponent_injective (i : ℕ) : Function.Injective (partitionExponent i) := by
  intro K L h
  refine Nat.Partition.ext ?_
  rw [←monomialParts_partitionExponent i K,←monomialParts_partitionExponent i L,h]

def partitionPolynomial (i : ℕ) : (Nat.Partition i → ℚ) →ₗ[ℚ] MvPolynomial (Fin i) ℚ :=
  ∑ K,(MvPolynomial.monomial (partitionExponent i K)).comp (LinearMap.proj K)

theorem partitionPolynomial_apply (i : ℕ) (f : Nat.Partition i → ℚ) :
    partitionPolynomial i f=∑ K,MvPolynomial.monomial (partitionExponent i K) (f K) := by
  rw [partitionPolynomial,LinearMap.sum_apply]
  rfl

theorem isWeightedHomogeneous_partitionPolynomial (i : ℕ) (f : Nat.Partition i → ℚ) :
    (partitionPolynomial i f).IsWeightedHomogeneous (fun j : Fin i => j.val+1) i := by
  rw [partitionPolynomial_apply]
  exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun K _ =>
    MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (weight_partitionExponent i K)

theorem coeff_partitionPolynomial (i : ℕ) (f : Nat.Partition i → ℚ) (K : Nat.Partition i) :
    (partitionPolynomial i f).coeff (partitionExponent i K)=f K := by
  classical
  rw [partitionPolynomial_apply,MvPolynomial.coeff_sum,Finset.sum_eq_single K]
  · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro L _ hL
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    exact fun h => hL (partitionExponent_injective i h)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem characteristicClass_partitionPolynomial (X : TopCat.{0}) (i : ℕ)
    (p : ∀ j : Fin i, rationalCohomology X (4*(j.val+1))) (f : Nat.Partition i → ℚ)
    (z : rationalHomology X (4*i)) :
    characteristicClassOfPolynomial X i i (partitionPolynomial i f)
        (isWeightedHomogeneous_partitionPolynomial i f) p z=
      ∑ K,f K*evenEvaluation X (2*i) ((show 4*i=2*(2*i) by omega) ▸ z)
        (∏ j,evenClass X (p j)^partitionExponent i K j) := by
  classical
  have hsub : (partitionPolynomial i f).support ⊆ Finset.univ.image (partitionExponent i) := by
    intro m hm
    rw [partitionPolynomial_apply] at hm
    obtain ⟨K,_,hK⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    exact Finset.mem_image.mpr ⟨K,Finset.mem_univ K,
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hK)).symm⟩
  rw [characteristicClassOfPolynomial_eval,Finset.sum_subset hsub (fun m _ h => by
      rw [MvPolynomial.notMem_support_iff.mp h,zero_mul]),
    Finset.sum_image (partitionExponent_injective i).injOn]
  exact Finset.sum_congr rfl fun K _ => by rw [coeff_partitionPolynomial]

theorem surjective_of_injective_into_dual {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (Φ : (ι → ℚ) →ₗ[ℚ] Module.Dual ℚ V) (h : Function.Injective Φ)
    (hd : Module.finrank ℚ V ≤ Fintype.card ι) : Function.Surjective Φ := by
  have hrank : Module.finrank ℚ (ι → ℚ)=Module.finrank ℚ (Module.Dual ℚ V) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective h) ?_
    rw [Module.finrank_pi,Subspace.dual_finrank_eq]
    exact hd
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp h

def partitionClass (X : TopCat.{0}) (i : ℕ) (p : ∀ j : Fin i, rationalCohomology X (4*(j.val+1))) :
    (Nat.Partition i → ℚ) →ₗ[ℚ] rationalCohomology X (4*i) where
  toFun f := characteristicClassOfPolynomial X i i (partitionPolynomial i f)
    (isWeightedHomogeneous_partitionPolynomial i f) p
  map_add' f f' := LinearMap.ext fun z => by
    rw [LinearMap.add_apply,characteristicClass_partitionPolynomial,
      characteristicClass_partitionPolynomial,characteristicClass_partitionPolynomial,
      ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ => by rw [Pi.add_apply,add_mul]
  map_smul' r f := LinearMap.ext fun z => by
    rw [RingHom.id_apply,LinearMap.smul_apply,characteristicClass_partitionPolynomial,
      characteristicClass_partitionPolynomial,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => by rw [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem partitionClass_apply (X : TopCat.{0}) (i : ℕ) (p : ∀ j : Fin i, rationalCohomology X (4*(j.val+1)))
    (f : Nat.Partition i → ℚ) :
    partitionClass X i p f=characteristicClassOfPolynomial X i i (partitionPolynomial i f)
      (isWeightedHomogeneous_partitionPolynomial i f) p := by
  unfold partitionClass
  rw [LinearMap.coe_mk,AddHom.coe_mk]

theorem partitionClass_injective (X : TopCat.{0}) (i : ℕ)
    (p : ∀ j : Fin i, rationalCohomology X (4*(j.val+1)))
    (hind : ∀ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
      characteristicClassOfPolynomial X i i P hP p=0 → P=0) : Function.Injective (partitionClass X i p) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => funext fun K => ?_
  rw [partitionClass_apply] at hf
  have h := hind (partitionPolynomial i f) (isWeightedHomogeneous_partitionPolynomial i f) hf
  rw [←coeff_partitionPolynomial i f K,h,Pi.zero_apply]
  rfl

theorem characteristicClass_generates (X : TopCat.{0}) (i : ℕ)
    (p : ∀ j : Fin i, rationalCohomology X (4*(j.val+1)))
    (hind : ∀ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
      characteristicClassOfPolynomial X i i P hP p=0 → P=0)
    [Module.Finite ℚ (rationalHomology X (4*i))]
    (hdim : Module.finrank ℚ (rationalHomology X (4*i)) ≤ Fintype.card (Nat.Partition i))
    (a : rationalCohomology X (4*i)) :
    ∃ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
      a=characteristicClassOfPolynomial X i i P hP p := by
  obtain ⟨f,hf⟩ := surjective_of_injective_into_dual (V := rationalHomology X (4*i))
    (partitionClass X i p) (partitionClass_injective X i p hind) hdim a
  rw [partitionClass_apply] at hf
  exact ⟨partitionPolynomial i f,isWeightedHomogeneous_partitionPolynomial i f,hf.symm⟩

theorem planeTangentClass_generates (hq : q = k+d) (i : ℕ) (hk : 4*i<k) (hd : 4*i<d)
    (c : ∀ j : Fin i, LinearStableCochain (4*(j.val+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j : Fin i, LinearNormalizedPontryagin j.val (c j))
    (a : rationalCohomology (TopCat.of (OrientedPlane q k)) (4*i)) :
    ∃ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
      a=characteristicClassOfPolynomial (TopCat.of (OrientedPlane q k)) i i P hP
        (fun j => planeTangentClass hq (c j)) := by
  obtain ⟨h₁,h₂⟩ := orientedPlane_homology_finrank q k i hk (by omega)
  have : Module.Finite ℚ (rationalHomology (TopCat.of (OrientedPlane q k)) (4*i)) := h₁
  exact characteristicClass_generates (TopCat.of (OrientedPlane q k)) i (fun j => planeTangentClass hq (c j))
    (fun P hP h => planeTangentClass_independent hq i hk hd c hc hn P hP h) h₂ a

end Novikov
