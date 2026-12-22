module

public import Novikov.AssemblyConeCylinderMap
public import Novikov.AssemblyConeShift
public import Novikov.AssemblyConeNatural
public import Novikov.AssemblyConeOddShift
public import Novikov.LFormationHermitianTorus
public import Novikov.StableHurewiczBottom

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite HomologicalComplex Matrix
open scoped Classical Simplicial ZeroObject Matrix TensorProduct

namespace Novikov.ConeClass

open AdditiveAdjoint ProjectiveLFunctor ConePair ConeLag LTheory Banach RationalStableSemiSimplicialData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Chains

universe u

theorem chainClass_map {K L : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : K ⟶ L) (n : ℤ) (v : K.X n)
    (hv : K.d n (n-1) v=0) (hw : L.d n (n-1) (f.f n v)=0) :
    homologyMap f n (Banach.chainClass K n v hv)=Banach.chainClass L n (f.f n v) hw := by
  unfold Banach.chainClass
  refine (ConcreteCategory.congr_hom (homologyπ_naturality f n) _).trans ?_
  refine congrArg (L.homologyπ n) ?_
  apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
  rw [iCycles_lift L n _ hw]
  exact (ConcreteCategory.congr_hom (cyclesMap_i f n) _).trans (congrArg (f.f n) (iCycles_lift K n v hv))

theorem chainClass_congr (K : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) (v w : K.X n) (h : v=w)
    (hv : K.d n (n-1) v=0) (hw : K.d n (n-1) w=0) : Banach.chainClass K n v hv=Banach.chainClass K n w hw := by
  subst w
  rfl

theorem vertexHurewicz_chainClass (P : RationalStableSemiSimplicialData.{u}) (k : ℤ)
    (x : (P.level k).obj (op ⦋0⦌ₛ))
    (hv : P.stableChains.d (-k) (-k-1) (P.stableGenerator k 0 (-k) (by omega) x)=0) :
    P.stableVertexHurewicz k x=Banach.chainClass P.stableChains (-k) (P.stableGenerator k 0 (-k) (by omega) x) hv := by
  unfold stableVertexHurewicz
  apply (ConcreteCategory.bijective_of_isIso (P.stableVertexDegreeHomologyIso k).hom).1
  refine (ConcreteCategory.congr_hom (P.stableVertexDegreeHomologyIso k).inv_hom_id _).trans ?_
  change P.stableVertexHomologyClass k x=(P.stableVertexDegreeHomologyIso k).hom _
  let K := P.stableChains
  let g := P.stableGenerator k 0 (-k) (by omega) x
  let φ := K.isoSc' (1-k) (-k) (-k-1) (by simp only [ChainComplex.prev]; omega) (by simp)
  let c := K.liftCycles (elementHom g) (-k-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree (-k)))
    (elementHom_cycle K (-k) g hv) (ULift.up 1)
  have hc : K.iCycles (-k) c=g := iCycles_lift K (-k) g hv
  change _=ShortComplex.homologyMap φ.hom ((K.sc (-k)).homologyπ c)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ.hom) c).symm
  unfold stableVertexHomologyClass ShortComplex.cycleClass
  refine congrArg (P.stableVertexShortComplex k).homologyπ ?_
  apply (ModuleCat.mono_iff_injective (P.stableVertexShortComplex k).iCycles).mp inferInstance
  have l := ConcreteCategory.congr_hom (P.stableVertexShortComplex k).moduleCatCyclesIso_inv_iCycles
    (⟨g,P.stableGenerator_boundary_vertex k (-k) (by omega) x⟩ :
      LinearMap.ker (P.stableVertexShortComplex k).g.hom)
  have r := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ.hom) c
  have t : φ.hom.τ₂ (K.iCycles (-k) c)=g := by
    rw [hc]
    change g=g
    rfl
  exact l.trans (t.symm.trans r.symm)

end Chains

section Forms

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {ι κ : Type} [Fintype ι] [Fintype κ]

def scaleForm (r : ℂ) (hr : r≠0) (hs : star r=r) (a : HermitianFormData R ι) : HermitianFormData R ι where
  projection := a.projection
  gram := r • a.gram
  inverse := r⁻¹ • a.inverse
  projection_sq := a.projection_sq
  gram_corner := by rw [Matrix.mul_smul,Matrix.smul_mul,a.gram_corner]
  gram_selfAdjoint := by rw [conjTranspose_smul,a.gram_selfAdjoint,hs]
  inverse_corner := by rw [Matrix.mul_smul,Matrix.smul_mul,a.inverse_corner]
  inverse_gram := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hr,one_smul,a.inverse_gram]
  gram_inverse := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hr,one_smul,a.gram_inverse]

def doubledForm (a : HermitianFormData R ι) : HermitianFormData R ι :=
  scaleForm (1/2) (by norm_num) (by simp) a

def diagonalForm (b c : HermitianFormData R ι) : HermitianFormData R (ι ⊕ ι) :=
  (doubledForm b).negative.orthogonalSum (doubledForm c)

theorem diagonalForm_projection (b c : HermitianFormData R ι) :
    (diagonalForm b c).projection=(b.orthogonalSum c).projection := rfl

theorem doubledForm_inverse (a : HermitianFormData R ι) :
    (doubledForm a).inverse=a.inverse+a.inverse := by
  change (1/2 : ℂ)⁻¹ • a.inverse=a.inverse+a.inverse
  rw [one_div,inv_inv,two_smul]

theorem diagonalForm_inverse (b c : HermitianFormData R ι) :
    (diagonalForm b c).inverse=fromBlocks (-(b.inverse+b.inverse)) 0 0 (c.inverse+c.inverse) := by
  change fromBlocks (-(doubledForm b).inverse) 0 0 (doubledForm c).inverse=_
  rw [doubledForm_inverse,doubledForm_inverse]

omit [StarRing R] [StarModule ℂ R] [Fintype ι] [Fintype κ] in
theorem scaled_map {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] (g : R →ₐ[ℂ] S) (r : ℂ)
    (M : Matrix κ ι R) : (r • M).map g=r • M.map g := by
  ext i j
  exact map_smul g r (M i j)

def halvedForm (a : HermitianFormData R ι) : HermitianFormData R ι :=
  scaleForm 2 two_ne_zero (star_ofNat 2) a

theorem doubled_halved (a : HermitianFormData R ι) : doubledForm (halvedForm a)=a := by
  apply HermitianFormData.ext'
  · rfl
  · change (1/2 : ℂ) • ((2 : ℂ) • a.gram)=a.gram
    rw [smul_smul]
    norm_num
  · change (1/2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • a.inverse)=a.inverse
    rw [smul_smul]
    norm_num

theorem halved_map {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S] (g : R →⋆ₐ[ℂ] S)
    (a : HermitianFormData R ι) :
    (halvedForm a).map (NonUnitalStarRingHom.ofClass g)=halvedForm (a.map (NonUnitalStarRingHom.ofClass g)) := by
  apply HermitianFormData.ext'
  · rfl
  · exact scaled_map g.toAlgHom _ _
  · exact scaled_map g.toAlgHom _ _

theorem witt_halved (a : HermitianFormData R ι) : Witt.ofData (halvedForm a)=Witt.ofData a := by
  let c : ℂ := (Real.sqrt 2 : ℝ)
  have hc : c*c=2 := by
    change ((Real.sqrt 2 : ℝ) : ℂ)*((Real.sqrt 2 : ℝ) : ℂ)=2
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hc0 : c≠0 := by
    intro h
    rw [h,zero_mul] at hc
    exact two_ne_zero hc.symm
  have hs : star c=c := Complex.conj_ofReal _
  have pp := a.projection_sq
  refine Witt.ofData_isometry _ _ {
    forward := c • a.projection
    backward := c⁻¹ • a.projection
    forward_corner := ?_
    backward_corner := ?_
    backward_forward := ?_
    forward_backward := ?_
    preserves_gram := ?_ }
  · change a.projection*(c • a.projection)*a.projection=c • a.projection
    rw [Matrix.mul_smul,Matrix.smul_mul,pp,pp]
  · change a.projection*(c⁻¹ • a.projection)*a.projection=c⁻¹ • a.projection
    rw [Matrix.mul_smul,Matrix.smul_mul,pp,pp]
  · change (c⁻¹ • a.projection)*(c • a.projection)=a.projection
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc0,one_smul,pp]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc0,one_smul,pp]
  · change (c • a.projection)ᴴ*a.gram*(c • a.projection)=(2 : ℂ) • a.gram
    rw [conjTranspose_smul,hs,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,a.gram_corner]

theorem witt_diagonal [Algebra ℝ R] [StarModule ℝ R] (b c : HermitianFormData R ι) :
    Witt.ofData (diagonalForm b c)=Witt.ofData (doubledForm c)-Witt.ofData (doubledForm b) := by
  rw [diagonalForm,Witt.ofData_sum,Witt.ofData_negative,neg_add_eq_sub]

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
theorem matrix_add (M N : Matrix κ ι R) :
    matrixAsMorphism (M+N)=matrixAsMorphism M+matrixAsMorphism N := rfl

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
theorem matrix_neg (M : Matrix κ ι R) : matrixAsMorphism (-M)= -matrixAsMorphism M := rfl

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
theorem matrix_sub (M N : Matrix κ ι R) :
    matrixAsMorphism (M-N)=matrixAsMorphism M-matrixAsMorphism N := by
  rw [sub_eq_add_neg,sub_eq_add_neg,matrix_add,matrix_neg]

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem inverse_mul_adjoint (a : HermitianFormData R ι) : a.inverse*a.projectionᴴ=a.inverse := by
  have h : a.projectionᴴ*a.projectionᴴ=a.projectionᴴ := by
    rw [← conjTranspose_mul,a.projection_sq]
  calc
    _ = (a.projection*a.inverse*a.projectionᴴ)*a.projectionᴴ := by rw [a.inverse_corner]
    _ = a.projection*a.inverse*a.projectionᴴ := by rw [Matrix.mul_assoc,h]
    _ = _ := a.inverse_corner

def sumBicone (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    BinaryBicone (hermitianProjective a) (hermitianProjective b) where
  pt := hermitianProjective (a.orthogonalSum b)
  fst := hermitianSumFst a b
  snd := hermitianSumSnd a b
  inl := hermitianSumInl a b
  inr := hermitianSumInr a b
  inl_fst := by
    apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows a.projection 0) ≫ matrixAsMorphism (fromCols a.projection 0) =
      matrixAsMorphism a.projection
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,a.projection_sq,Matrix.zero_mul,add_zero]
  inr_snd := by
    apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows 0 b.projection) ≫ matrixAsMorphism (fromCols 0 b.projection) =
      matrixAsMorphism b.projection
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,b.projection_sq,Matrix.zero_mul,zero_add]
  inl_snd := by
    apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows a.projection 0) ≫ matrixAsMorphism (fromCols 0 b.projection) =
      matrixAsMorphism (0 : Matrix κ ι R)
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,add_zero]
  inr_fst := by
    apply Karoubi.hom_ext
    change matrixAsMorphism (fromRows 0 b.projection) ≫ matrixAsMorphism (fromCols a.projection 0) =
      matrixAsMorphism (0 : Matrix ι κ R)
    rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero]

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem sumBicone_total (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    (sumBicone a b).fst ≫ (sumBicone a b).inl+(sumBicone a b).snd ≫ (sumBicone a b).inr=
      𝟙 (sumBicone a b).pt := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromCols a.projection 0) ≫ matrixAsMorphism (fromRows a.projection 0) +
    matrixAsMorphism (fromCols 0 b.projection) ≫ matrixAsMorphism (fromRows 0 b.projection) =
    matrixAsMorphism (fromBlocks a.projection 0 0 b.projection)
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
  change matrixAsMorphism ((fromRows a.projection 0)*(fromCols a.projection 0) +
    (fromRows 0 b.projection)*(fromCols 0 b.projection)) = _
  simp only [fromRows_mul_fromCols,a.projection_sq,b.projection_sq,Matrix.mul_zero,Matrix.zero_mul]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [fromBlocks]

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem dualForm_symmetric (a : HermitianFormData R ι) :
    (singleObjAdjointData R).matrixAdjointData.pairingTranspose (hermitianDegreeZeroIso a).hom=
      (hermitianDegreeZeroIso a).hom := by
  apply Karoubi.hom_ext
  change matrixAsMorphism a.inverseᴴ = matrixAsMorphism a.inverse
  rw [a.inverse_selfAdjoint]

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem isometry_dualForm {a : HermitianFormData R ι} {b : HermitianFormData R κ} (h : a.Isometry b) :
    (singleObjAdjointData R).matrixAdjointData.projectiveAdjoint (hermitianProjectiveIso h).hom ≫
      (hermitianDegreeZeroIso a).hom ≫ (hermitianProjectiveIso h).hom=(hermitianDegreeZeroIso b).hom := by
  apply Karoubi.hom_ext
  change matrixAsMorphism h.forwardᴴ ≫ matrixAsMorphism a.inverse ≫ matrixAsMorphism h.forward =
    matrixAsMorphism b.inverse
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp,h.preserves_inverse]

theorem formHom_diagonal (b c : HermitianFormData R ι) :
    ConeLag.formHom (singleObjAdjointData R).matrixAdjointData (sumBicone b c)
      (hermitianDegreeZeroIso b) (hermitianDegreeZeroIso c)=
    (hermitianDegreeZeroIso (diagonalForm b c)).hom := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows b.projection 0)ᴴ ≫ (-(matrixAsMorphism b.inverse+matrixAsMorphism b.inverse)) ≫
      matrixAsMorphism (fromRows b.projection 0) +
    matrixAsMorphism (fromRows 0 c.projection)ᴴ ≫ (matrixAsMorphism c.inverse+matrixAsMorphism c.inverse) ≫
      matrixAsMorphism (fromRows 0 c.projection)=matrixAsMorphism (diagonalForm b c).inverse
  rw [← matrix_add,← matrix_add,← matrix_neg,matrixAsMorphism_comp,matrixAsMorphism_comp,
    matrixAsMorphism_comp,matrixAsMorphism_comp,diagonalForm_inverse]
  refine (matrix_add _ _).symm.trans (congrArg matrixAsMorphism ?_)
  have corner (a : HermitianFormData R ι) : a.projection*a.inverse*a.projectionᴴ=a.inverse :=
    a.inverse_corner
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_zero,fromRows_mul,
    Matrix.zero_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,mul_fromCols,
    Matrix.mul_zero,corner]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks]

end Forms

section Map

variable {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S] (g : R →+* S)
  (hg : ∀ x, g (star x)=star (g x)) {ι κ : Type} [Fintype ι] [Fintype κ]

def starHom : R →⋆ₙ+* S := { g.toNonUnitalRingHom with map_star' := hg }

omit [StarRing R] [StarRing S] in
theorem functor_matrix (M : Matrix κ ι R) :
    (ringFunctor g).mapMat_.map (matrixAsMorphism M)=matrixAsMorphism (M.map g) := rfl

theorem functor_form (a : HermitianFormData R ι) :
    (completedProjectiveFunctor (ringFunctor g)).obj (hermitianProjective a)=
      hermitianProjective (a.map (starHom g hg)) := rfl

theorem mapped_eqToHom (a : HermitianFormData R ι) (z : HermitianFormData S ι) (h : a.map (starHom g hg)=z)
    (p : (completedProjectiveFunctor (ringFunctor g)).obj (hermitianProjective a)=hermitianProjective z) :
    (eqToHom p).f=matrixAsMorphism z.projection := by
  subst z
  rfl

theorem form_natural (a : HermitianFormData R ι) (z : HermitianFormData S ι) (h : a.map (starHom g hg)=z)
    (p : (completedProjectiveFunctor (ringFunctor g)).obj (hermitianProjective a)=hermitianProjective z) :
    (singleObjAdjointData S).matrixAdjointData.projectiveAdjoint (eqToHom p) ≫
      mapProjectivePairing (ringFunctor g) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringCompatible g hg) (hermitianDegreeZeroIso a).hom ≫ eqToHom p=
      (hermitianDegreeZeroIso z).hom := by
  subst z
  rw [show eqToHom p=𝟙 (hermitianProjective (a.map (starHom g hg))) from rfl]
  refine (congrArg (· ≫ _) (projectiveAdjoint_id _ _)).trans ((Category.id_comp _).trans
    ((Category.comp_id _).trans ?_))
  apply Karoubi.hom_ext
  rw [mapProjectivePairing_f]
  rfl

theorem orthogonalSum_map (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    (a.orthogonalSum b).map (starHom g hg)=(a.map (starHom g hg)).orthogonalSum (b.map (starHom g hg)) := by
  have z (m n : Type) : (0 : Matrix m n R).map (starHom g hg)=0 := by
    ext i j
    exact map_zero g
  apply HermitianFormData.ext' <;>
    simp only [HermitianFormData.map,HermitianFormData.orthogonalSum,fromBlocks_map,z]

end Map

section Matrices

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {ι : Type} [Fintype ι]
  (x y : HermitianFormData R ι) (V : x.Isometry y)

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem lagI_matrix : (lagI (sumBicone x y) (hermitianProjectiveIso V)).f=
    matrixAsMorphism (fromRows x.projection 0+fromRows 0 y.projection*V.forward) := by
  change matrixAsMorphism (fromRows x.projection 0)+
    matrixAsMorphism V.forward ≫ matrixAsMorphism (fromRows 0 y.projection)=_
  rw [matrixAsMorphism_comp]
  exact (matrix_add _ _).symm

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem lagBottom_matrix : (lagBottom (singleObjAdjointData R).matrixAdjointData (sumBicone x y)
      (hermitianDegreeZeroIso x) (hermitianProjectiveIso V)).f=
    matrixAsMorphism (-((fromRows x.projection 0-fromRows 0 y.projection*V.forward)*x.inverse)) := by
  let f (P Q : Karoubi (Mat_ (SingleObj R))) : (P ⟶ Q) →+ (P.X ⟶ Q.X) :=
    { toFun := fun a => a.f
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have neg (P Q : Karoubi (Mat_ (SingleObj R))) (a : P ⟶ Q) : (-a).f= -a.f := map_neg (f P Q) a
  have sub (P Q : Karoubi (Mat_ (SingleObj R))) (a b : P ⟶ Q) : (a-b).f=a.f-b.f := map_sub (f P Q) a b
  unfold lagBottom lagI'
  rw [neg,Karoubi.comp_f,sub,Karoubi.comp_f]
  have inner : matrixAsMorphism (fromRows x.projection 0)-
      matrixAsMorphism V.forward ≫ matrixAsMorphism (fromRows 0 y.projection)=
      matrixAsMorphism (fromRows x.projection 0-fromRows 0 y.projection*V.forward) := by
    rw [matrixAsMorphism_comp]
    exact (matrix_sub _ _).symm
  refine (congrArg (fun t => -(matrixAsMorphism x.inverse ≫ t)) inner).trans ?_
  rw [matrixAsMorphism_comp]
  exact (matrix_neg _).symm

end Matrices

section EqToHom

universe u v

variable {C : Type u} [Category.{v} C]

theorem isEq_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ∃ h, f=eqToHom h) (hg : ∃ h, g=eqToHom h) :
    ∃ h, f ≫ g=eqToHom h := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  subst ha hb
  exact ⟨a.trans b,eqToHom_trans _ _⟩

theorem isEq_map {D : Type*} [Category D] (F : C ⥤ D) {X Y : C} {f : X ⟶ Y} (hf : ∃ h, f=eqToHom h) :
    ∃ h, F.map f=eqToHom h := by
  obtain ⟨a,ha⟩ := hf
  subst ha
  exact ⟨congrArg F.obj a,eqToHom_map F a⟩

theorem heq_of_zero [Preadditive C] {X X' Y : ChainComplex C ℤ} (p : X=X') (f : X ⟶ Y) (g : X' ⟶ Y)
    (hY : ∀ i : ℤ, i≠0 → IsZero (Y.X i)) (hf : ∃ h, f.f 0=eqToHom h) (hg : ∃ h, g.f 0=eqToHom h) :
    HEq f g := by
  subst X'
  apply heq_of_eq
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0
  · subst i
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    rw [ha,hb]
  · exact (hY i hi).eq_of_tgt _ _

theorem face_refl [Preadditive C] [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]
    (e : AdditiveAdjoint C) {P : Karoubi C} (B : BinaryBicone P P) (J : projectiveDualObj e P ≅ P)
    (V : P ≅ P) (h : V=Iso.refl P) {E : e.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory)}
    (F : CylinderFace e B J V E) : ∃ F' : CylinderFace e B J (Iso.refl P) E, F'.apex=F.apex := by
  subst h
  exact ⟨F,rfl⟩

theorem degreeZero_congr [Preadditive C] [HasZeroObject (Karoubi C)] (e : AdditiveAdjoint C) (P : Karoubi C)
    (b b' : projectiveDualObj e P ≅ P) (h : b=b') (hb : pairingTranspose e b.hom=b.hom)
    (hb' : pairingTranspose e b'.hom=b'.hom) :
    degreeZeroPoincareComplex e P b hb=degreeZeroPoincareComplex e P b' hb' := by
  subst h
  rfl

end EqToHom

section Face

variable {S T : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S] [Ring T] [StarRing T]
  [Algebra ℂ T] [StarModule ℂ T] (g : S →+* T) (hg : ∀ x, g (star x)=star (g x))
  {ι : Type} [Fintype ι]

def mapSumFace (x1 y1 : HermitianFormData S ι) (V : x1.Isometry y1) (x : HermitianFormData T ι)
    (U : x.Isometry x) (h1 : x1.map (starHom g hg)=x) (h2 : y1.map (starHom g hg)=x)
    (hV : V.forward.map g=U.forward)
    (E : (singleObjAdjointData S).matrixAdjointData.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
    (F₀ : CylinderFace (singleObjAdjointData S).matrixAdjointData (sumBicone x1 y1)
      (hermitianDegreeZeroIso x1) (hermitianProjectiveIso V) E) :
    CylinderFace (singleObjAdjointData T).matrixAdjointData (sumBicone x x) (hermitianDegreeZeroIso x)
      (hermitianProjectiveIso U)
      (mapProjectiveAdData (ringFunctor g) (singleObjAdjointData S) (singleObjAdjointData T)
        (ringCompatible g hg) E) := by
  have hsum : (x1.orthogonalSum y1).map (starHom g hg)=x.orthogonalSum x := by
    rw [orthogonalSum_map,h1,h2]
  have ha : (completedProjectiveFunctor (ringFunctor g)).obj (hermitianProjective x1)=
      hermitianProjective x := congrArg hermitianProjective h1
  have hθ : (completedProjectiveFunctor (ringFunctor g)).obj (sumBicone x1 y1).pt=
      (sumBicone x x).pt := congrArg hermitianProjective hsum
  have p1 : x1.projection.map g=x.projection := congrArg HermitianFormData.projection h1
  have p2 : y1.projection.map g=x.projection := congrArg HermitianFormData.projection h2
  have i1 : x1.inverse.map g=x.inverse := congrArg HermitianFormData.inverse h1
  have Up : x.projection*U.forward=U.forward := U.projection_forward
  have pU : U.forward*x.projection=U.forward := U.forward_projection
  have zr (M : Matrix ι ι T) (N : Matrix ι ι T) :
      (fromRows (0 : Matrix ι ι T) M)*N=fromRows 0 (M*N) := by
    rw [fromRows_mul,Matrix.zero_mul]
  refine mapCylinderFace (ringFunctor g) (singleObjAdjointData S) (singleObjAdjointData T)
    (ringCompatible g hg) (sumBicone x1 y1) (hermitianDegreeZeroIso x1) (hermitianProjectiveIso V)
    (sumBicone x x) (hermitianDegreeZeroIso x) (hermitianProjectiveIso U) (eqToIso ha) (eqToIso hθ)
    ?_ ?_ E F₀
  · apply Karoubi.hom_ext
    have fa : (eqToIso ha).hom.f=matrixAsMorphism x.projection := mapped_eqToHom g hg _ _ h1 ha
    have fθ : (eqToIso hθ).hom.f=matrixAsMorphism (x.orthogonalSum x).projection :=
      mapped_eqToHom g hg _ _ hsum hθ
    have f1 := lagI_matrix x1 y1 V
    have f0 := lagI_matrix x x U
    change (ringFunctor g).mapMat_.map (lagI (sumBicone x1 y1) (hermitianProjectiveIso V)).f ≫ (eqToIso hθ).hom.f=
      (eqToIso ha).hom.f ≫ (lagI (sumBicone x x) (hermitianProjectiveIso U)).f
    rw [f1,f0,fa,fθ]
    change matrixAsMorphism ((fromRows x1.projection 0+fromRows 0 y1.projection*V.forward).map g) ≫
      matrixAsMorphism (fromBlocks x.projection 0 0 x.projection)=
      matrixAsMorphism x.projection ≫
        matrixAsMorphism (fromRows x.projection 0+fromRows 0 x.projection*U.forward)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    congr 1
    have m : (fromRows x1.projection 0+fromRows 0 y1.projection*V.forward).map g=
        fromRows x.projection U.forward := by
      rw [Matrix.map_add g (map_add g),Matrix.map_mul,fromRows_map,fromRows_map,p1,p2,hV,
        Matrix.map_zero g (map_zero g),zr,Up]
      ext (i|i) j <;> simp
    have n : fromRows x.projection 0+fromRows 0 x.projection*U.forward=fromRows x.projection U.forward := by
      rw [zr,Up]
      ext (i|i) j <;> simp
    rw [m,n,fromBlocks_mul_fromRows,fromRows_mul,x.projection_sq,pU]
    simp only [Matrix.zero_mul,add_zero,zero_add,Up]
  · apply Karoubi.hom_ext
    have fa : (eqToIso ha).hom.f=matrixAsMorphism x.projection := mapped_eqToHom g hg _ _ h1 ha
    have fθ : (eqToIso hθ).hom.f=matrixAsMorphism (x.orthogonalSum x).projection :=
      mapped_eqToHom g hg _ _ hsum hθ
    have fadj : ((singleObjAdjointData T).matrixAdjointData.projectiveAdjoint (eqToIso ha).hom).f=
        matrixAsMorphism x.projectionᴴ := by
      change (singleObjAdjointData T).matrixAdjointData.adj _ _ (eqToIso ha).hom.f=_
      rw [fa]
      rfl
    have f1 := lagBottom_matrix x1 y1 V
    have f0 := lagBottom_matrix x x U
    change ((singleObjAdjointData T).matrixAdjointData.projectiveAdjoint (eqToIso ha).hom).f ≫
        (mapProjectivePairing (ringFunctor g) (singleObjAdjointData S) (singleObjAdjointData T)
          (ringCompatible g hg) (lagBottom (singleObjAdjointData S).matrixAdjointData (sumBicone x1 y1)
            (hermitianDegreeZeroIso x1) (hermitianProjectiveIso V))).f ≫ (eqToIso hθ).hom.f=
      (lagBottom (singleObjAdjointData T).matrixAdjointData (sumBicone x x) (hermitianDegreeZeroIso x)
        (hermitianProjectiveIso U)).f
    rw [mapProjectivePairing_f,f1,f0,fθ,fadj]
    change matrixAsMorphism x.projectionᴴ ≫
        matrixAsMorphism ((-((fromRows x1.projection 0-fromRows 0 y1.projection*V.forward)*x1.inverse)).map g) ≫
        matrixAsMorphism (fromBlocks x.projection 0 0 x.projection)=
      matrixAsMorphism (-((fromRows x.projection 0-fromRows 0 x.projection*U.forward)*x.inverse))
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    congr 1
    have m : (-((fromRows x1.projection 0-fromRows 0 y1.projection*V.forward)*x1.inverse)).map g=
        -(fromRows x.projection (-U.forward)*x.inverse) := by
      have e : (fromRows x1.projection 0-fromRows 0 y1.projection*V.forward).map g=
          fromRows x.projection (-U.forward) := by
        rw [Matrix.map_sub g (map_sub g),Matrix.map_mul,fromRows_map,fromRows_map,p1,p2,hV,
          Matrix.map_zero g (map_zero g),zr,Up]
        ext (i|i) j <;> simp
      rw [Matrix.map_neg g (map_neg g),Matrix.map_mul,e,i1]
    have n : fromRows x.projection 0-fromRows 0 x.projection*U.forward=
        fromRows x.projection (-U.forward) := by
      rw [zr,Up]
      ext (i|i) j <;> simp
    have c : fromBlocks x.projection 0 0 x.projection*fromRows x.projection (-U.forward)=
        fromRows x.projection (-U.forward) := by
      rw [fromBlocks_mul_fromRows,x.projection_sq]
      simp only [Matrix.zero_mul,add_zero,zero_add,Matrix.mul_neg,neg_zero,Up]
    rw [m,n,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,c,Matrix.mul_assoc,inverse_mul_adjoint]

omit [Algebra ℂ S] [StarModule ℂ S] [Algebra ℂ T] [StarModule ℂ T] in
theorem mapSumFace_isEq (x1 y1 : HermitianFormData S ι) (V1 : x1.Isometry y1) (x : HermitianFormData T ι)
    (U : x.Isometry x) (h1 : x1.map (starHom g hg)=x) (h2 : y1.map (starHom g hg)=x)
    (hV : V1.forward.map g=U.forward)
    (E : (singleObjAdjointData S).matrixAdjointData.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
    (F₀ : CylinderFace (singleObjAdjointData S).matrixAdjointData (sumBicone x1 y1)
      (hermitianDegreeZeroIso x1) (hermitianProjectiveIso V1) E)
    (h : ∃ p, F₀.apex.hom.f 0=eqToHom p) :
    ∃ p, (mapSumFace g hg x1 y1 V1 x U h1 h2 hV E F₀).apex.hom.f 0=eqToHom p := by
  have hsum : (x1.orthogonalSum y1).map (starHom g hg)=x.orthogonalSum x := by
    rw [orthogonalSum_map,h1,h2]
  have hθ : (completedProjectiveFunctor (ringFunctor g)).obj (sumBicone x1 y1).pt=
      (sumBicone x x).pt := congrArg hermitianProjective hsum
  change ∃ p, (((projectiveChainMapFunctor (ringFunctor g)).mapIso F₀.apex ≪≫
    mapZeroDegreeIso (ringFunctor g) (sumBicone x1 y1).pt (eqToIso hθ)).hom.f 0)=eqToHom p
  refine isEq_comp (isEq_map (completedProjectiveFunctor (ringFunctor g)) h) ?_
  exact ⟨hθ,mapZeroDegreeIso_zero (ringFunctor g) _ _⟩

end Face

section Stage

variable {R S T : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [Ring S] [StarRing S]
  [Algebra ℂ S] [StarModule ℂ S] [Ring T] [StarRing T] [Algebra ℂ T] [StarModule ℂ T]

omit [StarModule ℂ R] [StarModule ℂ S] [StarModule ℂ T] in
theorem mapStage_comp (f : R →⋆ₐ[ℂ] S) (g : S →⋆ₐ[ℂ] T) (k : ℤ) (n : ℕ)
    (x : stageAd (singleObjAdjointData R) k n) :
    mapStage g k n (mapStage f k n x)=mapStage (g.comp f) k n x :=
  Subtype.ext (mapProjectiveAdData_comp (ringFunctor f.toRingHom) (singleObjAdjointData R)
    (singleObjAdjointData S) (ringCompatible f.toRingHom (map_star f)) (ringFunctor g.toRingHom)
    (singleObjAdjointData T) (ringCompatible g.toRingHom (map_star g)) x.val).symm

omit [StarModule ℂ R] [StarModule ℂ S] in
theorem mapStage_restrict (f : R →⋆ₐ[ℂ] S) (k : ℤ) (m n : ℕ) (a : (⟨m⟩ : SemiSimplexCategory) ⟶ ⟨n⟩)
    (x : stageAd (singleObjAdjointData R) k n) :
    projectiveAdRestriction (singleObjAdjointData S).matrixAdjointData a (mapStage f k n x)=
      mapStage f k m (projectiveAdRestriction (singleObjAdjointData R).matrixAdjointData a x) :=
  Subtype.ext (mapProjectiveAdData_restrict (ringFunctor f.toRingHom) (singleObjAdjointData R)
    (singleObjAdjointData S) (ringCompatible f.toRingHom (map_star f)) a x.val).symm

omit [StarModule ℂ R] [StarModule ℂ S] in
theorem mapStage_zero (f : R →⋆ₐ[ℂ] S) (k : ℤ) (n : ℕ) :
    mapStage f k n (stageZero (singleObjAdjointData R) k n)=stageZero (singleObjAdjointData S) k n :=
  Subtype.ext (mapZeroProjectiveAdDataAt (ringFunctor f.toRingHom) (singleObjAdjointData R)
    (singleObjAdjointData S) (ringCompatible f.toRingHom (map_star f)) k ⦋n⦌ₛ)

end Stage

section Zero

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]
  (e : AdditiveAdjoint C) (z : ProjectiveChain (C:=C)) (hz : IsZero z)

def zeroPoincare (n : ℤ) : SymmetricPoincareComplex e n where
  chain := z
  bounded := explicitZeroChain_bounded z hz
  structureData := {
    leading := 0
    higher := fun _ => 0
    leadingCycle := map_zero _
    firstBoundary := fun q => by
      have h : IsZero (z.X q.val.2) := (HomologicalComplex.eval _ _ _).map_isZero hz
      exact h.eq_of_tgt _ _
    higherBoundary := fun _ q => by
      have h : IsZero (z.X q.val.2) := (HomologicalComplex.eval _ _ _).map_isZero hz
      exact h.eq_of_tgt _ _ }
  homotopyInverse := 0
  formInv := Homotopy.ofEq ((projectiveDualChain_isZero_of_components e z n
    (fun _ => (HomologicalComplex.eval _ _ _).map_isZero hz)).eq_of_src _ _)
  invForm := Homotopy.ofEq (hz.eq_of_src _ _)

theorem zeroPoincare_vertex (k : ℤ) :
    projectiveAdOfVertexComplex e k (zeroPoincare e z hz (-k))=zeroProjectiveAdAt e z hz k ⦋0⦌ₛ := by
  apply Subtype.ext
  refine vertex_data_ext e _ _ z
    (projectiveAdOfVertexComplex_chain e k _ (projectiveAdTop ⦋0⦌ₛ)) rfl ?_
  have hn : ((⦋0⦌ₛ.len : ℤ)-k)= -k := by change (0:ℤ)-k= -k; omega
  have zeros (m n : ℤ) (h : m=n) : HEq (0 : e.QuasiSymmetricStructure z m) (0 : e.QuasiSymmetricStructure z n) := by
    subst h
    rfl
  have left := push_eqToHom_heq e (projectiveAdOfVertexComplex_chain e k (zeroPoincare e z hz (-k))
      (projectiveAdTop ⦋0⦌ₛ)) hn _ 0 ((projectiveAdOfVertexComplex_pairing_heq e k
        (zeroPoincare e z hz (-k)) (projectiveAdTop ⦋0⦌ₛ)).trans (heq_of_eq
          (show e.quasiOfSymmetric (zeroPoincare e z hz (-k)).structureData=0 from rfl)))
  refine eq_of_heq (left.trans ((zeros _ _ hn.symm).trans (heq_of_eq ?_)))
  exact (map_zero _).symm

end Zero

section Cylinder

variable {R S T : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [Ring S] [StarRing S]
  [Algebra ℂ S] [StarModule ℂ S] [Ring T] [StarRing T] [Algebra ℂ T] [StarModule ℂ T]

theorem vertex_class {ι : Type} [Fintype ι] (b c : HermitianFormData R ι) :
    projectiveAdVertexClass (singleObjAdjointData R).matrixAdjointData 0
      (projectiveAdOfVertexComplex (singleObjAdjointData R).matrixAdjointData 0
        (ConeLag.lagVertex (singleObjAdjointData R).matrixAdjointData (complexRingUniqueHalf R)
          (sumBicone b c) (sumBicone_total b c) (hermitianDegreeZeroIso b) (hermitianDegreeZeroIso c)
          (dualForm_symmetric b) (dualForm_symmetric c)))=
      wittToSymmetricL (Witt.ofData (diagonalForm b c)) := by
  let e := (singleObjAdjointData R).matrixAdjointData
  let L := ConeLag.lagVertex e (complexRingUniqueHalf R) (sumBicone b c) (sumBicone_total b c)
    (hermitianDegreeZeroIso b) (hermitianDegreeZeroIso c) (dualForm_symmetric b) (dualForm_symmetric c)
  have h₁ : symmetricLClass e (projectiveAdVertexComplex e 0 (projectiveAdOfVertexComplex e 0 L))=
      symmetricLClass e L := by
    refine eq_of_heq (symmetricLClass_heq_of_heq e (show (-(0:ℤ))=0 from rfl) _ _ ?_ ?_)
    · exact (projectiveAdVertexComplex_chain e 0 _).trans
        (projectiveAdOfVertexComplex_chain e 0 L (projectiveAdTop ⦋0⦌ₛ))
    · exact (projectiveAdVertexComplex_pairing_heq e 0 _).trans
        (projectiveAdOfVertexComplex_pairing_heq e 0 L (projectiveAdTop ⦋0⦌ₛ))
  have h₂ : L=hermitianPoincareComplex (diagonalForm b c) :=
    degreeZero_congr e _ _ _ (Iso.ext (formHom_diagonal b c)) _ _
  refine h₁.trans ((congrArg (symmetricLClass e) h₂).trans ?_)
  refine (symmetricLClass_equivalent e _ _ (hermitianPoincareComplex_isometry
    ((diagonalForm b c).reindexIsometry (Fintype.equivFin _)))).trans ?_
  exact (wittToSymmetricL_of (diagonalForm b c).toFin).symm

variable (i : R →⋆ₐ[ℂ] S) (q : S →⋆ₐ[ℂ] T) (sT : T →⋆ₐ[ℂ] T) (hs : sT.comp (q.comp i)=q.comp i)
  {ι : Type} [Fintype ι] (b c : HermitianFormData R ι)
  (W : (b.map (NonUnitalStarRingHom.ofClass i)).Isometry (c.map (NonUnitalStarRingHom.ofClass i)))
  (d : HermitianFormData T ι)
  (h1 : (b.map (NonUnitalStarRingHom.ofClass i)).map (NonUnitalStarRingHom.ofClass q)=d)
  (h2 : (c.map (NonUnitalStarRingHom.ofClass i)).map (NonUnitalStarRingHom.ofClass q)=d)
  (U : d.Isometry d) (hU : W.forward.map q=U.forward) (hW : U.forward.map sT=d.projection)

include hs h1 h2 hU hW in
theorem cylinder_class :
    ∃ (V : stageAd (singleObjAdjointData R) 0 0) (E : stageAd (singleObjAdjointData S) 0 1),
      (stableRingChains S).d 1 0 ((ringData S).stableGenerator 0 1 1 rfl E)=
        (stableRingChainMap i.toRingHom (map_star i)).f 0 ((ringData R).stableGenerator 0 0 0 rfl V) ∧
      (∃ hv, Banach.chainClass (stableRingChains R) 0 ((ringData R).stableGenerator 0 0 0 rfl V) hv=
        ringHurewiczEquiv R 0 (1 ⊗ₜ[ℤ] wittToSymmetricL (Witt.ofData (diagonalForm b c)))) ∧
      ∀ HT : ProjectiveHomUniqueHalf (C:=RingFree T), ∃ hv, Banach.chainClass (stableRingChains T) 1
        ((stableRingChainMap q.toRingHom (map_star q)).f 1 ((ringData S).stableGenerator 0 1 1 rfl E)-
          (stableRingChainMap sT.toRingHom (map_star sT)).f 1
            ((stableRingChainMap q.toRingHom (map_star q)).f 1 ((ringData S).stableGenerator 0 1 1 rfl E))) hv=
        ringHurewiczEquiv T 1 (1 ⊗ₜ[ℤ] hermitianTorusClass d U HT) := by
  let dR := singleObjAdjointData R
  let dS := singleObjAdjointData S
  let dT := singleObjAdjointData T
  let eR := dR.matrixAdjointData
  let eS := dS.matrixAdjointData
  let eT := dT.matrixAdjointData
  let bS := b.map (NonUnitalStarRingHom.ofClass i)
  let cS := c.map (NonUnitalStarRingHom.ofClass i)
  have hsum : (b.orthogonalSum c).map (starHom i.toRingHom (map_star i))=bS.orthogonalSum cS :=
    orthogonalSum_map i.toRingHom (map_star i) b c
  have hθ : (completedProjectiveFunctor (ringFunctor i.toRingHom)).obj (sumBicone b c).pt=
      (sumBicone bS cS).pt := congrArg hermitianProjective hsum
  let lagR := ConeLag.lagVertex eR (complexRingUniqueHalf R) (sumBicone b c) (sumBicone_total b c)
    (hermitianDegreeZeroIso b) (hermitianDegreeZeroIso c) (dualForm_symmetric b) (dualForm_symmetric c)
  let lagS := ConeLag.lagVertex eS (complexRingUniqueHalf S) (sumBicone bS cS) (sumBicone_total bS cS)
    (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS) (dualForm_symmetric bS) (dualForm_symmetric cS)
  let WR := mapSymmetricPoincareComplex (ringFunctor i.toRingHom) dR dS
    (ringCompatible i.toRingHom (map_star i)) lagR
  let κ := mapZeroDegreeChainIso (ringFunctor i.toRingHom) (eqToIso hθ)
  have hdiag : (diagonalForm b c).map (starHom i.toRingHom (map_star i))=diagonalForm bS cS := by
    have hn (a : HermitianFormData R ι) : (doubledForm a).map (starHom i.toRingHom (map_star i))=
        doubledForm (a.map (NonUnitalStarRingHom.ofClass i)) := by
      apply HermitianFormData.ext'
      · rfl
      · exact scaled_map i.toAlgHom _ _
      · exact scaled_map i.toAlgHom _ _
    have hm (a : HermitianFormData R ι) : a.negative.map (starHom i.toRingHom (map_star i))=
        (a.map (starHom i.toRingHom (map_star i))).negative := by
      apply HermitianFormData.ext'
      · rfl
      · exact Matrix.map_neg i (map_neg i) _
      · exact Matrix.map_neg i (map_neg i) _
    refine (orthogonalSum_map i.toRingHom (map_star i) _ _).trans ?_
    rw [hm,hn,hn]
    rfl
  have hκ : pushSymmetricStructure eS κ.hom WR.structureData=lagS.structureData := by
    have hp : (completedProjectiveFunctor (ringFunctor i.toRingHom)).obj (hermitianProjective (diagonalForm b c))=
        hermitianProjective (diagonalForm bS cS) := congrArg hermitianProjective hdiag
    have he : eS.projectiveAdjoint (eqToIso hθ).hom ≫
        mapProjectivePairing (ringFunctor i.toRingHom) dR dS (ringCompatible i.toRingHom (map_star i))
          (ConeLag.formHom eR (sumBicone b c) (hermitianDegreeZeroIso b) (hermitianDegreeZeroIso c)) ≫
        (eqToIso hθ).hom=
          ConeLag.formHom eS (sumBicone bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS) := by
      rw [formHom_diagonal,formHom_diagonal]
      exact form_natural i.toRingHom (map_star i) (diagonalForm b c) (diagonalForm bS cS) hdiag hp
    refine Novikov.AdditiveAdjoint.symmetricStructure_eq (d:=eS) ?_ ?_
    · exact mapDegreeZeroPairing_push (ringFunctor i.toRingHom) dR dS (ringCompatible i.toRingHom (map_star i))
        (eqToIso hθ) _ _ he
    · funext s
      change pushPairing eS κ.hom _ (mapGradedPairing (ringFunctor i.toRingHom) dR dS
        (ringCompatible i.toRingHom (map_star i)) (zeroDegreeChain (sumBicone b c).pt) _ 0)=0
      rw [map_zero,map_zero]
  let z := canonicalZeroProjectiveChain (SingleObj S)
  have hz : IsZero z := canonicalZeroProjectiveChain_isZero _
  let Z := zeroPoincare eS z hz 0
  have hZ : ∀ j, IsZero (Z.chain.X j) := fun j => (HomologicalComplex.eval _ _ j).map_isZero hz
  let E : stageAd dS 0 1 := ConeLag.cylinderEdgeAlong eS (complexRingUniqueHalf S) (sumBicone bS cS)
    (sumBicone_total bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS)
    (dualForm_symmetric bS) (dualForm_symmetric cS) Z hZ (hermitianProjectiveIso W) (isometry_dualForm W)
    WR κ hκ
  let FE : CylinderFace eS (sumBicone bS cS) (hermitianDegreeZeroIso bS) (hermitianProjectiveIso W) E.val :=
    ConeLag.cylinderEdgeAlong_face eS (complexRingUniqueHalf S) (sumBicone bS cS)
      (sumBicone_total bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS)
      (dualForm_symmetric bS) (dualForm_symmetric cS) Z hZ (hermitianProjectiveIso W) (isometry_dualForm W)
      WR κ hκ
  let V : stageAd dR 0 0 := projectiveAdOfVertexComplex eR 0 lagR
  have face0 : projectiveAdRestriction eS (semiSimplexFace (0 : Fin 2)) E=mapStage i 0 0 V := by
    refine (ConeLag.cylinderEdgeAlong_vertex_zero eS (complexRingUniqueHalf S) (sumBicone bS cS)
      (sumBicone_total bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS)
      (dualForm_symmetric bS) (dualForm_symmetric cS) Z hZ (hermitianProjectiveIso W) (isometry_dualForm W)
      WR κ hκ).trans ?_
    exact Subtype.ext (map_vertexAd (ringFunctor i.toRingHom) dR dS
      (ringCompatible i.toRingHom (map_star i)) 0 lagR).symm
  have face1 : projectiveAdRestriction eS (semiSimplexFace (1 : Fin 2)) E=stageZero dS 0 0 := by
    refine (ConeLag.cylinderEdgeAlong_vertex_one eS (complexRingUniqueHalf S) (sumBicone bS cS)
      (sumBicone_total bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS)
      (dualForm_symmetric bS) (dualForm_symmetric cS) Z hZ (hermitianProjectiveIso W) (isometry_dualForm W)
      WR κ hκ).trans ?_
    exact zeroPoincare_vertex eS z hz 0
  refine ⟨V,E,?_,?_,?_⟩
  · have hb := (ringData S).stableGenerator_boundary_succ 0 0 1 0 rfl rfl E
    refine hb.trans ?_
    rw [Fin.sum_univ_two]
    change ((-1:ℤ)^0) • (ringData S).stableGenerator 0 0 0 rfl
        (projectiveAdRestriction eS (semiSimplexFace (0 : Fin 2)) E)+
      ((-1:ℤ)^1) • (ringData S).stableGenerator 0 0 0 rfl
        (projectiveAdRestriction eS (semiSimplexFace (1 : Fin 2)) E)=_
    rw [face0,face1,(ringData S).stableGenerator_zero 0 0 0 rfl (stageZero dS 0 0) rfl,
      smul_zero,add_zero,pow_zero,one_smul]
    exact (mapStage_generator i 0 0 0 rfl V).symm
  · have hv := (ringData R).stableGenerator_boundary_vertex 0 0 rfl V
    refine ⟨hv,?_⟩
    have h := canonicalStableRationalHurewicz_tmul_vertex dR (complexRingUniqueHalf R)
      (complexRingProjectiveImaginary R) 0 1 V
    rw [one_smul] at h
    refine (vertexHurewicz_chainClass (ringData R) 0 V hv).symm.trans (h.symm.trans ?_)
    exact congrArg (fun t => canonicalStableRationalHurewicz dR (complexRingUniqueHalf R)
      (complexRingProjectiveImaginary R) 0 (1 ⊗ₜ[ℤ] t)) (vertex_class b c)
  intro HT
  let e₀ : stageAd dT 0 1 := mapStage q 0 1 E
  let e₁ : stageAd dT 0 1 := mapStage sT 0 1 e₀
  have hcomp : sT.comp (q.comp i)=q.comp i := hs
  have m0 : projectiveAdRestriction eT (semiSimplexFace (0 : Fin 2)) e₀=mapStage (q.comp i) 0 0 V := by
    refine (mapStage_restrict q 0 0 1 (semiSimplexFace (0 : Fin 2)) E).trans ?_
    rw [face0]
    exact mapStage_comp i q 0 0 V
  have m1 : projectiveAdRestriction eT (semiSimplexFace (1 : Fin 2)) e₀=stageZero dT 0 0 := by
    refine (mapStage_restrict q 0 0 1 (semiSimplexFace (1 : Fin 2)) E).trans ?_
    rw [face1]
    exact mapStage_zero q 0 0
  have h₀ : projectiveAdRestriction eT (semiSimplexFace (0 : Fin 2)) e₀=
      projectiveAdRestriction eT (semiSimplexFace (0 : Fin 2)) e₁ := by
    have r := mapStage_restrict sT 0 0 1 (semiSimplexFace (0 : Fin 2)) e₀
    refine Eq.trans ?_ r.symm
    rw [m0,mapStage_comp,hcomp]
  have h₂ : projectiveAdRestriction eT (semiSimplexFace (1 : Fin 2)) e₁=stageZero dT 0 0 := by
    refine (mapStage_restrict sT 0 0 1 (semiSimplexFace (1 : Fin 2)) e₀).trans ?_
    rw [m1]
    exact mapStage_zero sT 0 0
  obtain ⟨σ,s₀,s₁,f0,f1⟩ := cylinder_filling dT e₀ e₁ h₀ m1 h₂
  let f : stageAd dT 0 1 := projectiveAdRestriction eT (semiSimplexFace (2 : Fin 3)) σ
  have cb : AdditiveAdjoint.coneBase ⦋0⦌ₛ=semiSimplexFace (1 : Fin 2) := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro x
    obtain rfl : x=0 := Fin.fin_one_eq_zero x
    rfl
  have ca : AdditiveAdjoint.coneApex ⦋0⦌ₛ=semiSimplexFace (0 : Fin 2) := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro x
    obtain rfl : x=0 := Fin.fin_one_eq_zero x
    rfl
  let zT := canonicalZeroProjectiveChain (SingleObj T)
  have hzT : IsZero zT := canonicalZeroProjectiveChain_isZero _
  obtain ⟨B,cc,cp,A,hA,hAv⟩ := cone_face_data eT 0 (-1) (by omega) zT hzT f
    (by rw [cb]; exact f1) (by rw [ca]; exact f0)
  have hAf : (A : stageAd dT 0 1)=f := eq_of_heq hA
  have genf : (ringData T).stableGenerator 0 1 1 rfl f=(ringData T).stableGenerator (-1) 0 1 rfl B := by
    rw [← hAf]
    exact (ringData T).stableGenerator_suspension (-1) 0 1 rfl B A hAv
  let Bc := projectiveAdVertexComplex eT (-1) B
  have ho : (CategoryTheory.Over.map (semiSimplexFace (2 : Fin 3))).obj
      (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=faceObj 2 :=
    congrArg CategoryTheory.Over.mk (Category.id_comp _)
  have hBc : σ.val.chain.obj (faceObj 2)=Bc.chain :=
    (restrictFace_obj eT σ.val 2 f.val rfl ho).trans
      (cc.trans (projectiveAdVertexComplex_chain eT (-1) B).symm)
  have pB : HEq (σ.val.pairing (faceObj 2)) (quasiOfSymmetric eT Bc.structureData) :=
    (restrictFace_pairing eT σ.val 2 f.val rfl ho).trans
      (cp.trans (projectiveAdVertexComplex_pairing_heq eT (-1) B).symm)
  have q1 : (bS.map (starHom q.toRingHom (map_star q)))=d := h1
  have q2 : (cS.map (starHom q.toRingHom (map_star q)))=d := h2
  have dfix : d.map (starHom sT.toRingHom (map_star sT))=d := by
    have h : (b.map (NonUnitalStarRingHom.ofClass (q.comp i))).map (starHom sT.toRingHom (map_star sT))=
        b.map (NonUnitalStarRingHom.ofClass (sT.comp (q.comp i))) := rfl
    rw [hcomp] at h
    have hd : b.map (NonUnitalStarRingHom.ofClass (q.comp i))=d := h1
    rwa [hd] at h
  let F₀ := mapSumFace q.toRingHom (map_star q) bS cS W d U q1 q2 hU E.val FE
  have hr : U.forward.map sT.toRingHom=(HermitianFormData.Isometry.refl d).forward := hW
  let F' := mapSumFace sT.toRingHom (map_star sT) d d U d (HermitianFormData.Isometry.refl d) dfix dfix hr
    e₀.val F₀
  have hrefl : hermitianProjectiveIso (HermitianFormData.Isometry.refl d)=Iso.refl (hermitianProjective d) := by
    apply Iso.ext
    apply Karoubi.hom_ext
    rfl
  obtain ⟨F₁,hF₁⟩ := face_refl eT (sumBicone d d) (hermitianDegreeZeroIso d) _ hrefl F'
  have zE : ∃ h, FE.apex.hom.f 0=eqToHom h := by
    refine isEq_comp ⟨_,HomologicalComplex.eqToHom_f (cylinderEdgeAlong_apex eS (complexRingUniqueHalf S)
      (sumBicone bS cS) (sumBicone_total bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS)
      (dualForm_symmetric bS) (dualForm_symmetric cS) Z hZ (hermitianProjectiveIso W) (isometry_dualForm W)
      WR κ hκ) 0⟩ ?_
    exact ⟨hθ,rfl⟩
  have z0 : ∃ h, F₀.apex.hom.f 0=eqToHom h :=
    mapSumFace_isEq q.toRingHom (map_star q) bS cS W d U q1 q2 hU E.val FE zE
  have z1 : ∃ h, F₁.apex.hom.f 0=eqToHom h := by
    rw [hF₁]
    exact mapSumFace_isEq sT.toRingHom (map_star sT) d d U d (HermitianFormData.Isometry.refl d) dfix dfix hr
      e₀.val F₀ z0
  have hX : E.val.chain.obj (edgeFacet 0).obj=
      (projectiveChainMapFunctor (ringFunctor i.toRingHom)).obj (zeroDegreeChain (sumBicone b c).pt) :=
    cylinderEdgeAlong_apex eS (complexRingUniqueHalf S)
      (sumBicone bS cS) (sumBicone_total bS cS) (hermitianDegreeZeroIso bS) (hermitianDegreeZeroIso cS)
      (dualForm_symmetric bS) (dualForm_symmetric cS) Z hZ (hermitianProjectiveIso W) (isometry_dualForm W)
      WR κ hκ
  have hring : sT.toRingHom.comp (q.toRingHom.comp i.toRingHom)=q.toRingHom.comp i.toRingHom :=
    RingHom.ext (fun x => DFunLike.congr_fun hcomp x)
  have p : e₀.val.chain.obj (edgeFacet 0).obj=e₁.val.chain.obj (edgeFacet 0).obj := by
    change (projectiveChainMapFunctor (ringFunctor q.toRingHom)).obj (E.val.chain.obj (edgeFacet 0).obj)=
      (projectiveChainMapFunctor (ringFunctor sT.toRingHom)).obj
        ((projectiveChainMapFunctor (ringFunctor q.toRingHom)).obj (E.val.chain.obj (edgeFacet 0).obj))
    rw [hX]
    change (projectiveChainMapFunctor (ringFunctor (q.toRingHom.comp i.toRingHom))).obj
        (zeroDegreeChain (sumBicone b c).pt)=
      (projectiveChainMapFunctor (ringFunctor (sT.toRingHom.comp (q.toRingHom.comp i.toRingHom)))).obj
        (zeroDegreeChain (sumBicone b c).pt)
    rw [hring]
  have ha : HEq F₀.apex.hom F₁.apex.hom :=
    heq_of_zero p _ _ (fun j hj => zeroDegreeChain_isZero _ hj) z0 z1
  have union := cylinderUnion_class eT HT (sumBicone d d) (sumBicone_total d d) (hermitianDegreeZeroIso d)
    (dualForm_symmetric d) (hermitianProjectiveIso U) (isometry_dualForm U) σ Bc hBc pB e₀.val e₁.val
    (congrArg Subtype.val s₀) (congrArg Subtype.val s₁) F₀ F₁ ha
  have torus : hermitianTorusClass d U HT= -symmetricLClass eT Bc := eq_neg_of_add_eq_zero_left union
  have bσ : (stableRingChains T).d 2 1 ((ringData T).stableGenerator 0 2 2 rfl σ)=
      (ringData T).stableGenerator 0 1 1 rfl e₀-(ringData T).stableGenerator 0 1 1 rfl e₁+
        (ringData T).stableGenerator (-1) 0 1 rfl B := by
    have hb := (ringData T).stableGenerator_boundary_succ 0 1 2 1 rfl rfl σ
    refine hb.trans ?_
    rw [Fin.sum_univ_three]
    change ((-1:ℤ)^0) • (ringData T).stableGenerator 0 1 1 rfl
        (projectiveAdRestriction eT (semiSimplexFace (0 : Fin 3)) σ)+
      ((-1:ℤ)^1) • (ringData T).stableGenerator 0 1 1 rfl
        (projectiveAdRestriction eT (semiSimplexFace (1 : Fin 3)) σ)+
      ((-1:ℤ)^2) • (ringData T).stableGenerator 0 1 1 rfl f=_
    rw [s₀,s₁,genf,pow_zero,one_smul,pow_one,neg_one_zsmul,neg_one_sq,one_smul,← sub_eq_add_neg]
  have eq0 : (stableRingChainMap q.toRingHom (map_star q)).f 1 ((ringData S).stableGenerator 0 1 1 rfl E)=
      (ringData T).stableGenerator 0 1 1 rfl e₀ := mapStage_generator q 0 1 1 rfl E
  have eq1 : (stableRingChainMap sT.toRingHom (map_star sT)).f 1
      ((ringData T).stableGenerator 0 1 1 rfl e₀)=(ringData T).stableGenerator 0 1 1 rfl e₁ :=
    mapStage_generator sT 0 1 1 rfl e₀
  rw [eq0,eq1]
  have hvB : (stableRingChains T).d 1 (1-1) ((ringData T).stableGenerator (-1) 0 1 rfl B)=0 :=
    (ringData T).stableGenerator_boundary_vertex (-1) 1 rfl B
  have dd : (stableRingChains T).d 1 (1-1) ((stableRingChains T).d 2 1
      ((ringData T).stableGenerator 0 2 2 rfl σ))=0 :=
    by
      rw [← ConcreteCategory.comp_apply,(stableRingChains T).d_comp_d]
      rfl
  have hv : (stableRingChains T).d 1 (1-1) ((ringData T).stableGenerator 0 1 1 rfl e₀-
      (ringData T).stableGenerator 0 1 1 rfl e₁)=0 := by
    rw [bσ,map_add,hvB,add_zero] at dd
    exact dd
  refine ⟨hv,?_⟩
  have hsum : (stableRingChains T).d 1 (1-1) ((ringData T).stableGenerator 0 1 1 rfl e₀-
      (ringData T).stableGenerator 0 1 1 rfl e₁+(ringData T).stableGenerator (-1) 0 1 rfl B)=0 := by
    rw [map_add,hv,hvB,add_zero]
  have zero := Banach.chainClass_of_boundary (stableRingChains T) 1 _ hsum
    ((ringData T).stableGenerator 0 2 2 rfl σ) bσ
  rw [Banach.chainClass_add (stableRingChains T) 1 _ _ hv hvB] at zero
  have hB := canonicalStableRationalHurewicz_tmul_vertex dT (complexRingUniqueHalf T)
    (complexRingProjectiveImaginary T) (-1) 1 B
  rw [one_smul] at hB
  have classB : Banach.chainClass (stableRingChains T) 1 ((ringData T).stableGenerator (-1) 0 1 rfl B) hvB=
      ringHurewiczEquiv T 1 (1 ⊗ₜ[ℤ] symmetricLClass eT Bc) :=
    (vertexHurewicz_chainClass (ringData T) (-1) B hvB).symm.trans hB.symm
  rw [eq_neg_of_add_eq_zero_left zero,classB,torus]
  exact ((ringHurewiczEquiv T 1).map_neg _).symm.trans
    (congrArg (ringHurewiczEquiv T 1) (TensorProduct.tmul_neg 1 _).symm)

end Cylinder

end Novikov.ConeClass
