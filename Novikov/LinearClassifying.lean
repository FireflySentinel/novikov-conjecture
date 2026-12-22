module

public import NovikovDefinitions.SmoothHirzebruchClass
public import Novikov.PontryaginUnitary
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

theorem exists_continuous_matrix_root {X : Type} [TopologicalSpace X] {d : ℕ}
    (P : C(X,Matrix (Fin d) (Fin d) ℝ)) (hP : ∀ x, (P x).PosDef) :
    ∃ S : X → Matrix (Fin d) (Fin d) ℝ, Continuous S ∧ ∀ x, S x*(S x)ᵀ=P x ∧ (S x).det≠0 := by
  let ι : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℂ := fun A => A.map Complex.ofRealHom
  have hQ (x : X) : 0 ≤ ι (P x) := by
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.PosSemidef.nonneg (hP x).posSemidef)
    have h : ι (P x)=(ι B)ᴴ*ι B := by
      have h₁ : (ι B)ᴴ=ι (star B) := by
        ext i j
        simp [ι,Matrix.star_eq_conjTranspose]
      rw [h₁,hB]
      exact Matrix.map_mul
    rw [h]
    exact Matrix.PosSemidef.nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
  let R (x : X) := CFC.sqrt (ι (P x))
  have hRc : Continuous R := by
    have hc : Continuous fun x => ι (P x) := P.continuous.matrix_map Complex.continuous_ofReal
    exact CFC.continuousOn_sqrt.comp_continuous hc hQ
  have hR (x : X) : (R x).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hsq (x : X) : R x*R x=ι (P x) := CFC.sqrt_mul_sqrt_self _ (hQ x)
  have hT (x : X) : (R x)ᵀ=R x := by
    have h₁ : (R x)ᵀ*(R x)ᵀ=ι (P x) := by
      rw [←Matrix.transpose_mul,hsq]
      have h₂ : (P x)ᵀ=P x := by
        have h := (hP x).isHermitian
        rwa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] at h
      change ((P x).map Complex.ofRealHom)ᵀ=(P x).map Complex.ofRealHom
      rw [←Matrix.transpose_map,h₂]
    exact (CFC.sqrt_unique h₁ (Matrix.PosSemidef.nonneg (hR x).transpose)).symm
  let S (x : X) : Matrix (Fin d) (Fin d) ℝ := (R x).map Complex.re
  have hS (x : X) : ι (S x)=R x := by
    ext i j
    have h₁ : conj (R x i j)=R x i j := by
      have h := congrFun (congrFun (hR x).isHermitian j) i
      have h₂ : R x j i=R x i j := congrFun (congrFun (hT x) i) j
      exact h.trans h₂
    exact Complex.conj_eq_iff_re.mp h₁
  refine ⟨S,hRc.matrix_map Complex.continuous_re,fun x => ?_⟩
  have h₁ : S x*(S x)ᵀ=P x := by
    apply Matrix.map_injective Complex.ofReal_injective
    change (S x*(S x)ᵀ).map Complex.ofRealHom=(P x).map Complex.ofRealHom
    rw [Matrix.map_mul,Matrix.transpose_map]
    change ι (S x)*(ι (S x))ᵀ=ι (P x)
    rw [hS,hT,hsq]
  refine ⟨h₁,fun h₂ => ?_⟩
  have h₃ := congrArg Matrix.det h₁
  rw [Matrix.det_mul,h₂,zero_mul] at h₃
  exact (hP x).det_pos.ne h₃

abbrev LinearGroup (d : ℕ) := Matrix.GeneralLinearGroup (Fin d) ℝ

abbrev PositiveForms (d : ℕ) := {P : Matrix (Fin d) (Fin d) ℝ // P.PosDef}

theorem positiveForms_action_mem {d : ℕ} (g : LinearGroup d) (P : PositiveForms d) :
    (g.val*P.val*g.valᵀ).PosDef := by
  have h := P.property.mul_mul_conjTranspose_same (B := g.val) (Matrix.vecMul_injective_of_isUnit g.isUnit)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

instance positiveFormsAction (d : ℕ) : MulAction (LinearGroup d) (PositiveForms d) where
  smul g P := ⟨g.val*P.val*g.valᵀ,positiveForms_action_mem g P⟩
  one_smul P := Subtype.ext (by
    change (1 : Matrix (Fin d) (Fin d) ℝ)*P.val*(1 : Matrix (Fin d) (Fin d) ℝ)ᵀ=P.val
    rw [Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one])
  mul_smul g h P := Subtype.ext (by
    change (g.val*h.val)*P.val*(g.val*h.val)ᵀ=g.val*(h.val*P.val*h.valᵀ)*g.valᵀ
    simp only [Matrix.transpose_mul,Matrix.mul_assoc])

instance positiveForms_continuousSMul (d : ℕ) : ContinuousSMul (LinearGroup d) (PositiveForms d) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  have h : Continuous fun p : LinearGroup d × PositiveForms d => p.1.val := Units.continuous_val.comp continuous_fst
  exact (h.mul (continuous_subtype_val.comp continuous_snd)).mul h.matrix_transpose

instance positiveForms_contractible (d : ℕ) : ContractibleSpace (PositiveForms d) := by
  have h : Convex ℝ (Set.ofPred fun P : Matrix (Fin d) (Fin d) ℝ => P.PosDef) := by
    intro P hP Q hQ a b ha hb hab
    rcases ha.lt_or_eq with ha' | ha'
    · have h₁ : (a • P).PosDef := Matrix.PosDef.smul hP ha'
      exact h₁.add_posSemidef (Matrix.PosSemidef.smul (Matrix.PosDef.posSemidef hQ) hb)
    · have hb' : b=1 := by rw [←ha',zero_add] at hab; exact hab
      change (a • P+b • Q).PosDef
      rw [←ha',hb',zero_smul,one_smul,zero_add]
      exact hQ
  exact h.contractibleSpace ⟨1,Matrix.PosDef.one⟩

def positiveFormsBase (d : ℕ) : PositiveForms d := ⟨1,Matrix.PosDef.one⟩

theorem positiveForms_lift (d k : ℕ) (T : C(SimplexWeight ⦋k⦌,PositiveForms d)) :
    ∃ a : C(SimplexWeight ⦋k⦌,LinearGroup d), ∀ t, a t • positiveFormsBase d=T t := by
  obtain ⟨S,hSc,hS⟩ := exists_continuous_matrix_root
    (⟨fun t => (T t).val,continuous_subtype_val.comp T.continuous⟩ : C(SimplexWeight ⦋k⦌,Matrix (Fin d) (Fin d) ℝ))
    (fun t => (T t).property)
  let a (t : SimplexWeight ⦋k⦌) : LinearGroup d := Matrix.GeneralLinearGroup.mkOfDetNeZero (S t) (hS t).2
  have ha : Continuous a := by
    refine Units.continuous_iff.mpr ⟨hSc,?_⟩
    have h : (fun t => ((a t)⁻¹ : LinearGroup d).val)=fun t => (S t)⁻¹ := by
      funext t
      exact Matrix.coe_units_inv (a t)
    change Continuous fun t => ((a t)⁻¹ : LinearGroup d).val
    rw [h]
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (continuousAt_matrix_inv (S t) ?_).comp hSc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hS t).2
  refine ⟨⟨a,ha⟩,fun t => Subtype.ext ?_⟩
  change S t*(1 : Matrix (Fin d) (Fin d) ℝ)*(S t)ᵀ=(T t).val
  rw [Matrix.mul_one]
  exact (hS t).1

def orthogonalToLinear (d : ℕ) : OrthogonalMatrices d →ₜ* LinearGroup d where
  toFun a := ⟨a.val,a.valᵀ,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp a.property,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp a.property⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_subtype_val,continuous_subtype_val.matrix_transpose⟩

theorem linearStabilizer_orthogonal {d : ℕ} (g : MulAction.stabilizer (LinearGroup d) (positiveFormsBase d)) :
    g.val.val ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
  have h : g.val.val*(1 : Matrix (Fin d) (Fin d) ℝ)*g.val.valᵀ=1 := congrArg Subtype.val g.property
  rwa [Matrix.mul_one] at h

def orthogonalToStabilizer (d : ℕ) :
    OrthogonalMatrices d →ₜ* MulAction.stabilizer (LinearGroup d) (positiveFormsBase d) where
  toFun a := ⟨orthogonalToLinear d a,Subtype.ext (by
    change a.val*(1 : Matrix (Fin d) (Fin d) ℝ)*a.valᵀ=1
    rw [Matrix.mul_one]
    exact (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp a.property)⟩
  map_one' := Subtype.ext (map_one (orthogonalToLinear d))
  map_mul' a b := Subtype.ext (map_mul (orthogonalToLinear d) a b)
  continuous_toFun := (orthogonalToLinear d).continuous.subtype_mk _

def stabilizerToOrthogonal (d : ℕ) :
    MulAction.stabilizer (LinearGroup d) (positiveFormsBase d) →ₜ* OrthogonalMatrices d where
  toFun g := ⟨g.val.val,linearStabilizer_orthogonal g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

theorem orthogonalToLinear_homology_bijective (d n : ℕ) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap (orthogonalToLinear d)) n) := by
  have h₁ : Function.Bijective (freeHomologyMap (monoidClassifyingMap (orthogonalToStabilizer d)) n) := by
    refine ⟨fun a b h => ?_,monoidClassifyingMap_retract_surjective _ (stabilizerToOrthogonal d)
      (ContinuousMonoidHom.ext fun _ => Subtype.ext (Units.ext rfl)) n⟩
    have h' := congrArg (freeHomologyMap (monoidClassifyingMap (stabilizerToOrthogonal d)) n) h
    have h₀ : (stabilizerToOrthogonal d).comp (orthogonalToStabilizer d)=
        ContinuousMonoidHom.id (OrthogonalMatrices d) := rfl
    rwa [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,h₀,
      monoidClassifyingMap_id,freeHomologyMap_id_apply,freeHomologyMap_id_apply] at h'
  have h₂ := borelStabilizerMap_homology_bijective (G := LinearGroup d) (positiveFormsBase d)
    (positiveForms_lift d) n
  have h₃ := borelProjection_homology_bijective (G := LinearGroup d) (F := PositiveForms d) (n+1) n
    (Nat.lt_succ_self n) (fun j _ => contractibleFreeSingularHomologyIsZero (TopCat.of (PositiveForms d)) j)
  have he : monoidClassifyingMap (orthogonalToLinear d)=
      monoidClassifyingMap (orthogonalToStabilizer d) ≫
        borelStabilizerMap (G := LinearGroup d) (positiveFormsBase d) ≫
          borelProjection (LinearGroup d) (PositiveForms d) := by
    rw [borelStabilizerMap_projection,←monoidClassifyingMap_comp]
    rfl
  have h : ⇑(freeHomologyMap (monoidClassifyingMap (orthogonalToLinear d)) n)=
      freeHomologyMap (borelProjection (LinearGroup d) (PositiveForms d)) n ∘
        freeHomologyMap (borelStabilizerMap (G := LinearGroup d) (positiveFormsBase d)) n ∘
          freeHomologyMap (monoidClassifyingMap (orthogonalToStabilizer d)) n := by
    funext x
    rw [he,freeHomologyMap_comp_apply,freeHomologyMap_comp_apply]
    rfl
  rw [h]
  exact h₃.comp (h₂.comp h₁)

def blockOne {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i => Fin.lastCases (motive := fun _ => Fin (d+1) → ℝ) (Pi.single (Fin.last d) 1)
    (fun i => Fin.snoc (A i) 0) i

theorem blockOne_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin (d+1) → ℝ) :
    blockOne A *ᵥ v=Fin.snoc (A *ᵥ Fin.init v) (v (Fin.last d)) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change (fun j => blockOne A (Fin.last d) j) ⬝ᵥ v=_
    have h : (fun j => blockOne A (Fin.last d) j)=Pi.single (Fin.last d) 1 := by
      funext j
      simp [blockOne]
    rw [h,single_dotProduct,one_mul]
  | cast i =>
    rw [Fin.snoc_castSucc]
    change (fun j => blockOne A i.castSucc j) ⬝ᵥ v=(fun j => A i j) ⬝ᵥ Fin.init v
    have h : (fun j => blockOne A i.castSucc j)=Fin.snoc (A i) 0 := by
      funext j
      simp [blockOne]
    rw [h]
    unfold dotProduct
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero]
    rfl

theorem blockOne_one (d : ℕ) : blockOne (1 : Matrix (Fin d) (Fin d) ℝ)=1 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [blockOne_mulVec,Matrix.one_mulVec,Matrix.one_mulVec,Fin.snoc_init_self]

theorem blockOne_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : blockOne (A*B)=blockOne A*blockOne B := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [←Matrix.mulVec_mulVec,blockOne_mulVec,blockOne_mulVec,blockOne_mulVec,Fin.init_snoc,Fin.snoc_last,
    Matrix.mulVec_mulVec]

theorem blockOne_continuous (d : ℕ) : Continuous (blockOne (d := d)) := by
  refine continuous_matrix fun i j => ?_
  cases i using Fin.lastCases with
  | last =>
    have h : (fun A : Matrix (Fin d) (Fin d) ℝ => blockOne A (Fin.last d) j)=
        fun _ => (Pi.single (Fin.last d) 1 : Fin (d+1) → ℝ) j := by
      funext A
      simp [blockOne]
    rw [h]
    exact continuous_const
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      have h : (fun A : Matrix (Fin d) (Fin d) ℝ => blockOne A i.castSucc (Fin.last d))=fun _ => 0 := by
        funext A
        simp [blockOne]
      rw [h]
      exact continuous_const
    | cast j =>
      have h : (fun A : Matrix (Fin d) (Fin d) ℝ => blockOne A i.castSucc j.castSucc)=fun A => A i j := by
        funext A
        simp [blockOne]
      rw [h]
      exact continuous_id.matrix_elem i j

def linearStabilize (d : ℕ) : LinearGroup d →ₜ* LinearGroup (d+1) where
  toFun g := ⟨blockOne g.val,blockOne (g⁻¹ : LinearGroup d).val,
    by rw [←blockOne_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,blockOne_one],
    by rw [←blockOne_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,blockOne_one]⟩
  map_one' := Units.ext (blockOne_one d)
  map_mul' g h := Units.ext (blockOne_mul g.val h.val)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨(blockOne_continuous d).comp Units.continuous_val,(blockOne_continuous d).comp Units.continuous_coe_inv⟩

theorem orthogonalToLinear_stabilize (d : ℕ) :
    (orthogonalToLinear (d+1)).comp (orthogonalStabilize d)=(linearStabilize d).comp (orthogonalToLinear d) := by
  apply ContinuousMonoidHom.ext
  intro a
  apply Units.ext
  change (matrixBlockSum d 1 (a,1)).val=blockOne a.val
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [matrixBlockSum_one_mulVec,blockOne_mulVec]

def linearSimplexOf {d : ℕ} {n : SimplexCategory} (g : LinearBarSimplex d n) (hg : IsLinearBarSimplex g) :
    classifyingSimplex (LinearGroup d) n where
  obj _ := SingleObj.star _
  map {i j} _ := show C(SimplexWeight n,LinearGroup d) from
    ⟨fun x => ⟨g i j x,g j i x,by rw [←hg.2 j i j x,hg.1],by rw [←hg.2 i j i x,hg.1]⟩,
      Units.continuous_iff.mpr ⟨(g i j).continuous,(g j i).continuous⟩⟩
  map_id i := by
    change (_ : C(SimplexWeight n,LinearGroup d))=1
    exact ContinuousMap.ext fun x => Units.ext (hg.1 i x)
  map_comp {i j k} u v := by
    change (_ : C(SimplexWeight n,LinearGroup d))=_*_
    exact ContinuousMap.ext fun x => Units.ext (hg.2 i j k x)

def linearArrow {d : ℕ} {n : SimplexCategory} (s : classifyingSimplex (LinearGroup d) n) (i : Fin (n.len+1)) :
    C(SimplexWeight n,LinearGroup d) :=
  s.map (homOfLE (Fin.zero_le i))

def linearMatrices {d : ℕ} {n : SimplexCategory} (s : classifyingSimplex (LinearGroup d) n) :
    LinearBarSimplex d n := fun i j =>
  ⟨fun x => (linearArrow s j x*(linearArrow s i x)⁻¹).val,
    Units.continuous_val.comp ((linearArrow s j).continuous.mul (linearArrow s i).continuous.inv)⟩

theorem linearMatrices_valid {d : ℕ} {n : SimplexCategory} (s : classifyingSimplex (LinearGroup d) n) :
    IsLinearBarSimplex (linearMatrices s) := by
  refine ⟨fun i x => ?_,fun i j k x => ?_⟩
  · change (linearArrow s i x*(linearArrow s i x)⁻¹).val=1
    rw [mul_inv_cancel,Units.val_one]
  · change (linearArrow s k x*(linearArrow s i x)⁻¹).val=
      (linearArrow s k x*(linearArrow s j x)⁻¹).val*(linearArrow s j x*(linearArrow s i x)⁻¹).val
    rw [←Units.val_mul]
    exact congrArg Units.val (by group)

theorem linearSimplexOf_matrices {d : ℕ} {n : SimplexCategory} (s : classifyingSimplex (LinearGroup d) n) :
    linearSimplexOf (linearMatrices s) (linearMatrices_valid s)=s := by
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro x
  apply Units.ext
  change (linearArrow s j x*(linearArrow s i x)⁻¹).val=((show C(SimplexWeight n,LinearGroup d) from s.map u) x).val
  have h : (homOfLE (Fin.zero_le i)) ≫ u=homOfLE (Fin.zero_le j) := Subsingleton.elim _ _
  have h₁ : (show C(SimplexWeight n,LinearGroup d) from s.map (homOfLE (Fin.zero_le j)))=
      (show C(SimplexWeight n,LinearGroup d) from s.map u)*
        (show C(SimplexWeight n,LinearGroup d) from s.map (homOfLE (Fin.zero_le i))) := by
    rw [←h]
    exact s.map_comp _ _
  have h₂ : linearArrow s j x=((show C(SimplexWeight n,LinearGroup d) from s.map u) x)*linearArrow s i x :=
    congrArg (fun f : C(SimplexWeight n,LinearGroup d) => f x) h₁
  rw [h₂,mul_inv_cancel_right]

theorem exists_compatible_classes (m : ℕ) (hm : 1 ≤ m) :
    ∃ Q : ∀ d, simplicialFreeCohomology (monoidClassifying (LinearGroup d)) (2*(2*m)),
      (∀ d, simplicialClassPullback (monoidClassifyingMap (linearStabilize d)) (2*(2*m)) (Q (d+1))=Q d) ∧
      ∀ r, DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) (2*m)
          (simplicialClassPullback (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r)))
            (2*(2*m)) (Q (2*r)))=
        ∑ t ∈ (Finset.univ : Finset (Fin r)).powersetCard m,∏ j ∈ t,(torusChernRingRoot r j)^2 := by
  obtain ⟨q,hq,ht⟩ := exists_orthogonalPontryagin m hm
  let E (d : ℕ) := LinearEquiv.ofBijective _ (orthogonalToLinear_homology_bijective d (2*(2*m)))
  let Q (d : ℕ) : simplicialFreeCohomology (monoidClassifying (LinearGroup d)) (2*(2*m)) :=
    q d ∘ₗ (E d).symm.toLinearMap
  have hQ (d : ℕ) : simplicialClassPullback (monoidClassifyingMap (orthogonalToLinear d)) (2*(2*m)) (Q d)=q d := by
    refine LinearMap.ext fun x => ?_
    refine (simplicialClassPullback_apply_homology _ _ _ _).trans ?_
    exact congrArg (q d) ((E d).symm_apply_apply x)
  refine ⟨Q,fun d => ?_,fun r => ?_⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (E d).surjective y
    refine (simplicialClassPullback_apply_homology _ _ _ _).trans ?_
    have h : freeHomologyMap (monoidClassifyingMap (linearStabilize d)) (2*(2*m)) (E d x)=
        E (d+1) (freeHomologyMap (monoidClassifyingMap (orthogonalStabilize d)) (2*(2*m)) x) := by
      change freeHomologyMap (monoidClassifyingMap (linearStabilize d)) (2*(2*m))
          (freeHomologyMap (monoidClassifyingMap (orthogonalToLinear d)) (2*(2*m)) x)=
        freeHomologyMap (monoidClassifyingMap (orthogonalToLinear (d+1))) (2*(2*m))
          (freeHomologyMap (monoidClassifyingMap (orthogonalStabilize d)) (2*(2*m)) x)
      rw [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,
        ←monoidClassifyingMap_comp,orthogonalToLinear_stabilize]
    change Q (d+1) (freeHomologyMap (monoidClassifyingMap (linearStabilize d)) (2*(2*m)) (E d x))=Q d (E d x)
    rw [h]
    change q (d+1) ((E (d+1)).symm (E (d+1) _))=q d ((E d).symm (E d x))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact hq d x
  · rw [←simplicialClassPullback_comp,hQ]
    exact ht r

theorem simplicialCoboundary_twice {S : SSet.{0}} {n : ℕ} (a : simplicialCochains S n) :
    simplicialCoboundary (simplicialCoboundary a)=0 := by
  funext p
  have hz := simplicialFreeEval_single (simplicialCoboundary (simplicialCoboundary a)) p 1
  simp only [one_mul] at hz
  change _=(0:ℚ)
  rw [←hz,simplicialFreeEval_coboundary,simplicialFreeEval_coboundary,freeSimplicialBoundary_sq_zero,map_zero]

theorem simplicialCochain_extension {S : ℕ → SSet.{0}} (n : ℕ) (f : ∀ d, S d ⟶ S (d+1))
    (hf : ∀ d, Function.Injective (fun a : (S d) _⦋n⦌ => (f d).app _ a))
    (Q : ∀ d, simplicialFreeCohomology (S d) (n+1))
    (hQ : ∀ d, simplicialClassPullback (f d) (n+1) (Q (d+1))=Q d) :
    ∃ a : ∀ d, simplicialCochains (S d) (n+1),
      (∀ d, simplicialCoboundary (a d)=0 ∧ simplicialFreeCohomologyClass (a d)=Q d) ∧
      ∀ d, cochainPullback (f d) (a (d+1))=a d := by
  classical
  let P (d : ℕ) := {a : simplicialCochains (S d) (n+1) //
    simplicialCoboundary a=0 ∧ simplicialFreeCohomologyClass a=Q d}
  have step (d : ℕ) (a : P d) : ∃ a' : P (d+1), cochainPullback (f d) a'.val=a.val := by
    let b := simplicialCohomologyRepresentative (Q (d+1))
    have hb : simplicialCoboundary b=0 := simplicialCohomologyRepresentative_cocycle _
    have hbc : simplicialFreeCohomologyClass b=Q (d+1) := simplicialFreeCohomologyClass_representative _
    have he : simplicialFreeCohomologyClass (cochainPullback (f d) b)=simplicialFreeCohomologyClass a.val := by
      rw [←simplicialClassPullback_classes _ _ hb,hbc,hQ,a.property.2]
    obtain ⟨h,hh⟩ := exists_coboundary_of_equal_simplicialClass _ _ (cochainPullback_cocycle (f d) b hb)
      a.property.1 he
    let h' : simplicialCochains (S (d+1)) n := fun y =>
      if hy : ∃ x : (S d) _⦋n⦌, (f d).app _ x=y then h hy.choose else 0
    have hh' : cochainPullback (f d) h'=h := by
      funext x
      have hy : ∃ x' : (S d) _⦋n⦌, (f d).app _ x'=(f d).app _ x := ⟨x,rfl⟩
      change h' ((f d).app _ x)=h x
      simp only [h',dite_eq_left hy]
      exact congrArg h (hf d hy.choose_spec)
    have hc : simplicialCoboundary (b-simplicialCoboundary h')=0 := by
      have h₁ : simplicialCoboundary (b-simplicialCoboundary h')=
          simplicialCoboundary b-simplicialCoboundary (simplicialCoboundary h') := by
        funext x
        unfold simplicialCoboundary
        simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      rw [h₁,hb,simplicialCoboundary_twice,sub_zero]
    have hcl : simplicialFreeCohomologyClass (b-simplicialCoboundary h')=Q (d+1) := by
      rw [simplicialClass_sub,simplicialClass_coboundary,sub_zero,hbc]
    refine ⟨⟨_,hc,hcl⟩,?_⟩
    have h₂ : cochainPullback (f d) (b-simplicialCoboundary h')=
        cochainPullback (f d) b-simplicialCoboundary (cochainPullback (f d) h') := by
      funext x
      have h₃ := congrFun (simplicialCochainPullback_coboundary (f d) h') x
      change b ((f d).app _ x)-simplicialCoboundary h' ((f d).app _ x)=
        b ((f d).app _ x)-simplicialCoboundary (cochainPullback (f d) h') x
      rw [←h₃]
      rfl
    change cochainPullback (f d) (b-simplicialCoboundary h')=a.val
    rw [h₂,hh',←hh]
    abel
  choose next hnext using step
  have h₀ : P 0 := ⟨simplicialCohomologyRepresentative (Q 0),simplicialCohomologyRepresentative_cocycle _,
    simplicialFreeCohomologyClass_representative _⟩
  let v : ∀ d, P d := fun d => Nat.rec (motive := P) h₀ next d
  exact ⟨fun d => (v d).val,fun d => (v d).property,fun d => hnext d (v d)⟩

theorem simplicialCupAt_transport {S : SSet.{0}} {p q q' r r' : ℕ} (h : p+q=r) (h' : p+q'=r') (hq : q=q') (hr : r=r')
    (a : simplicialCochains S p) (b : simplicialCochains S q) :
    (hr ▸ simplicialCupAt h a b : simplicialCochains S r')=simplicialCupAt h' a (hq ▸ b) := by
  subst hq hr
  rfl

theorem simplicialCoboundary_transport_zero {S : SSet.{0}} {k l : ℕ} (h : k=l) (c : simplicialCochains S k)
    (hc : simplicialCoboundary c=0) : simplicialCoboundary (h ▸ c : simplicialCochains S l)=0 := by
  subst h
  exact hc

theorem simplicialCochain_transport_sum {S : SSet.{0}} {k l : ℕ} {ι : Type} (s : Finset ι) (h : k=l)
    (c : ι → simplicialCochains S k) :
    (h ▸ ∑ i ∈ s,c i : simplicialCochains S l)=∑ i ∈ s,(h ▸ c i : simplicialCochains S l) := by
  subst h
  rfl

theorem simplicialCochain_transport_transport {S : SSet.{0}} {j k l : ℕ} (h : j=k) (h' : k=l)
    (c : simplicialCochains S j) :
    (h' ▸ (h ▸ c : simplicialCochains S k) : simplicialCochains S l)=
      ((h.trans h') ▸ c : simplicialCochains S l) := by
  subst h h'
  rfl

theorem torusPontryaginRootProduct_ring_eq {r : ℕ} (l : List (Fin r)) (N : ℕ) (hN : 4*l.length=2*N) :
    DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) N
        (simplicialFreeCohomologyClass (hN ▸ torusPontryaginRootProductCochain l :
          simplicialCochains (torusClassifyingSimplicialSet r) (2*N)))=
      (l.map fun j => (torusChernRingRoot r j)^2).prod := by
  induction l generalizing N with
  | nil =>
    have h : N=0 := by simp only [List.length_nil] at hN; omega
    subst h
    rfl
  | cons i l ih =>
    have h : N=2+2*l.length := by simp only [List.length_cons] at hN; omega
    subst h
    have hl : 4*l.length=2*(2*l.length) := by omega
    let x := torusRootCochain (r := r) i
    have hx : simplicialCoboundary x=0 := firstChernRoot_cocycle r i
    let y : simplicialCochains (torusClassifyingSimplicialSet r) (2*(2*l.length)) :=
      hl ▸ torusPontryaginRootProductCochain l
    have hy : simplicialCoboundary y=0 :=
      simplicialCoboundary_transport_zero hl _ (torusPontryaginRootProductCochain_closed l)
    have he : (hN ▸ torusPontryaginRootProductCochain (i::l) :
          simplicialCochains (torusClassifyingSimplicialSet r) (2*(2+2*l.length)))=
        simplicialCupAt (show 2*2+2*(2*l.length)=2*(2+2*l.length) by omega)
          (simplicialCupAt (show 2+2=2*2 by omega) x x) y := by
      rw [torusPontryaginRootProductCochain_cons]
      have h₁ : ∀ (e : 4*(i::l).length=2*(2+2*l.length)) (e' : 4+4*l.length=4*(i::l).length),
          (e ▸ simplicialCupAt e' (simplicialCupAt rfl x x) (torusPontryaginRootProductCochain l) :
            simplicialCochains (torusClassifyingSimplicialSet r) (2*(2+2*l.length)))=
          simplicialCupAt (show 4+4*l.length=2*(2+2*l.length) by omega) (simplicialCupAt rfl x x)
            (torusPontryaginRootProductCochain l) := by
        intro e e'
        generalize 4*(i::l).length=k at e e' ⊢
        subst e
        rfl
      refine (h₁ _ _).trans ?_
      exact simplicialCupAt_transport (p := 4) _ _ hl rfl _ _
    rw [he,←simplicialClassCupAt_classes _ _ _ (simplicialCupAt_cocycle _ _ _ hx hx) hy,
      ←simplicialClassCupAt_classes _ _ _ hx hx,List.map_cons,List.prod_cons,←ih (2*l.length) hl]
    have hroot : torusChernRingRoot r i=DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) 1
        (simplicialFreeCohomologyClass x) := by
      have h₁ := torusChernRingRoot_pow r 1 i
      rw [pow_one] at h₁
      rw [h₁]
      refine congrArg _ ?_
      have h₂ : (torusRootPowerCochain r i 1 : simplicialCochains (torusClassifyingSimplicialSet r) 2)=
          torusChernRootCochain r i := by
        unfold torusRootPowerCochain
        rw [circleChernPowerCochain_one]
        rfl
      exact (congrArg simplicialFreeCohomologyClass h₂).trans (torusRootCochain_class i).symm
    rw [hroot,pow_two,DirectSum.of_mul_of,DirectSum.of_mul_of]
    rfl

theorem torusElementaryPontryagin_ring_eq (r m : ℕ) (h : 4*m=2*(2*m)) :
    DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) (2*m)
        (simplicialFreeCohomologyClass (h ▸ torusElementaryPontryaginCochain r m :
          simplicialCochains (torusClassifyingSimplicialSet r) (2*(2*m))))=
      ∑ t ∈ (Finset.univ : Finset (Fin r)).powersetCard m,∏ j ∈ t,(torusChernRingRoot r j)^2 := by
  have hlen (s : (Finset.univ : Finset (Fin r)).powersetCard m) : 4*s.val.sort.length=2*(2*m) := by
    rw [torusPontryaginSubset_length]
    exact h
  have he : (h ▸ torusElementaryPontryaginCochain r m :
        simplicialCochains (torusClassifyingSimplicialSet r) (2*(2*m)))=
      ∑ s : (Finset.univ : Finset (Fin r)).powersetCard m,
        (hlen s ▸ torusPontryaginRootProductCochain s.val.sort :
          simplicialCochains (torusClassifyingSimplicialSet r) (2*(2*m))) := by
    rw [torusElementaryPontryaginCochain_sum,simplicialCochain_transport_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact simplicialCochain_transport_transport _ _ _
  rw [he,simplicialClass_sum_cochain,map_sum,←Finset.sum_coe_sort ((Finset.univ : Finset (Fin r)).powersetCard m)
    (fun t => ∏ j ∈ t,(torusChernRingRoot r j)^2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine (torusPontryaginRootProduct_ring_eq _ (2*m) (hlen s)).trans ?_
  rw [←List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]

theorem unitaryRealifiedAction_diagonal (r : ℕ) (t : Fin r→RealCircle) (v : Fiber (2*r)) :
    unitaryRealifiedAction (torusUnitaryDiagonal r t) v=torusRotation t v := by
  funext k
  have h : ((torusUnitaryDiagonal r t).val *ᵥ (complexTorusRealHomeomorph r).symm v)
        ((complexPlaneCoordinates r).symm k).1=
      (realCircleHomeomorph (t ((complexPlaneCoordinates r).symm k).1) : ℂ)*
        planeComplexVector v ((complexPlaneCoordinates r).symm k).1 :=
    Matrix.mulVec_diagonal _ _ _
  change (if ((complexPlaneCoordinates r).symm k).2=0 then
      (((torusUnitaryDiagonal r t).val *ᵥ (complexTorusRealHomeomorph r).symm v)
        ((complexPlaneCoordinates r).symm k).1).re
    else (((torusUnitaryDiagonal r t).val *ᵥ (complexTorusRealHomeomorph r).symm v)
        ((complexPlaneCoordinates r).symm k).1).im)=_
  rw [h]
  rfl

theorem exists_linearNormalizedPontryagin (i : ℕ) :
    ∃ c : LinearStableCochain (4*(i+1)), IsLinearStableCocycle c ∧ LinearNormalizedPontryagin i c := by
  classical
  have main : ∀ N : ℕ, N+1=4*(i+1) → ∃ c : LinearStableCochain (N+1), IsLinearStableCocycle c ∧
      ∀ (hN : N+1=4*(i+1)) r, ∃ correction : TorusBarSimplex r ⦋N⦌ → ℚ,
        ∀ (p : TorusBarSimplex r ⦋N+1⦌) (g : LinearBarSimplex (2*r) ⦋N+1⦌),
          IsLinearBarSimplex g → IsLinearTorusRotation p g →
          c (2*r) g-(hN.symm ▸ torusElementaryPontryaginCochain r (i+1) :
            simplicialCochains (torusClassifyingSimplicialSet r) (N+1)) p.toAdditive=
            ∑ j : Fin (N+2),(-1 : ℚ)^j.val*correction (p.restrict (SimplexCategory.δ j)) := by
    intro N hN
    obtain ⟨Q,hQ,ht⟩ := exists_compatible_classes (i+1) (by omega)
    have hdeg : 2*(2*(i+1))=N+1 := by omega
    have hQ' : ∃ Q' : ∀ d, simplicialFreeCohomology (monoidClassifying (LinearGroup d)) (N+1),
        (∀ d, simplicialClassPullback (monoidClassifyingMap (linearStabilize d)) (N+1) (Q' (d+1))=Q' d) ∧
        ∀ r, simplicialClassPullback
            (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r))) (N+1) (Q' (2*r))=
          simplicialFreeCohomologyClass (hN.symm ▸ torusElementaryPontryaginCochain r (i+1) :
            simplicialCochains (torusClassifyingSimplicialSet r) (N+1)) := by
      have key : ∀ (M : ℕ) (e : 2*(2*(i+1))=M) (e' : 4*(i+1)=M),
          ∃ Q' : ∀ d, simplicialFreeCohomology (monoidClassifying (LinearGroup d)) M,
            (∀ d, simplicialClassPullback (monoidClassifyingMap (linearStabilize d)) M (Q' (d+1))=Q' d) ∧
            ∀ r, simplicialClassPullback
                (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r))) M (Q' (2*r))=
              simplicialFreeCohomologyClass (e' ▸ torusElementaryPontryaginCochain r (i+1) :
                simplicialCochains (torusClassifyingSimplicialSet r) M) := by
        intro M e e'
        subst e
        refine ⟨Q,hQ,fun r => ?_⟩
        exact DirectSum.of_injective (β := simplicialEvenCohomology (torusClassifyingSimplicialSet r)) (2*(i+1))
          ((ht r).trans (torusElementaryPontryagin_ring_eq r (i+1) e').symm)
      exact key (N+1) hdeg hN.symm
    obtain ⟨Q',hQ₁,hQ₂⟩ := hQ'
    have hinj (d : ℕ) : Function.Injective (fun a : (monoidClassifying (LinearGroup d)) _⦋N⦌ =>
        (monoidClassifyingMap (linearStabilize d)).app _ a) := by
      intro a b h
      let a' : classifyingSimplex (LinearGroup d) ⦋N⦌ := a
      let b' : classifyingSimplex (LinearGroup d) ⦋N⦌ := b
      refine singleObj_functor_ext (F := a') (F' := b') (fun k l u => ?_)
      apply ContinuousMap.ext
      intro x
      apply Units.ext
      have h₁ : blockOne ((show C(SimplexWeight ⦋N⦌,LinearGroup d) from a'.map u) x).val=
          blockOne ((show C(SimplexWeight ⦋N⦌,LinearGroup d) from b'.map u) x).val :=
        congrArg (fun c : (monoidClassifying (LinearGroup (d+1))) _⦋N⦌ =>
          ((show C(SimplexWeight ⦋N⦌,LinearGroup (d+1)) from
            (show classifyingSimplex (LinearGroup (d+1)) ⦋N⦌ from c).map u) x).val) h
      ext p q
      have h₂ := congrFun (congrFun h₁ p.castSucc) q.castSucc
      simpa [blockOne] using h₂
    obtain ⟨a,ha,hcompat⟩ := simplicialCochain_extension
      (S := fun d => monoidClassifying (LinearGroup d)) N (fun d => monoidClassifyingMap (linearStabilize d))
      hinj Q' hQ₁
    let c : LinearStableCochain (N+1) := fun d g =>
      if hg : IsLinearBarSimplex g then a d (linearSimplexOf g hg) else 0
    have hc (d : ℕ) (g : LinearBarSimplex d ⦋N+1⦌) (hg : IsLinearBarSimplex g) :
        c d g=a d (linearSimplexOf g hg) := dite_eq_left hg
    refine ⟨c,⟨fun d g h hg hh hs => ?_,fun d g faces hg hf hr => ?_⟩,fun _ r => ?_⟩
    · rw [hc d g hg,hc (d+1) h hh]
      have h₁ : (monoidClassifyingMap (linearStabilize d)).app _ (linearSimplexOf g hg)=linearSimplexOf h hh := by
        refine singleObj_functor_ext (fun k l u => ?_)
        apply ContinuousMap.ext
        intro x
        apply Units.ext
        change blockOne (g k l x)=h k l x
        refine Matrix.ext_of_mulVec_single fun j => ?_
        rw [blockOne_mulVec,hs]
      rw [←h₁]
      exact (congrFun (hcompat d) (linearSimplexOf g hg)).symm
    · let s : (monoidClassifying (LinearGroup d)) _⦋N+1+1⦌ := linearSimplexOf g hg
      have h₃ (j : Fin (N+1+2)) : c d (faces j)=a d ((monoidClassifying (LinearGroup d)).δ j s) := by
        rw [hc d (faces j) (hf j)]
        refine congrArg (a d) ?_
        refine singleObj_functor_ext (fun k l u => ?_)
        apply ContinuousMap.ext
        intro x
        apply Units.ext
        exact hr j k l x
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (congrFun (ha d).1 s)
      rw [h₃ j]
    · have h₁ : simplicialFreeCohomologyClass (cochainPullback
          (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r))) (a (2*r)))=
          simplicialFreeCohomologyClass (hN.symm ▸ torusElementaryPontryaginCochain r (i+1) :
            simplicialCochains (torusClassifyingSimplicialSet r) (N+1)) := by
        rw [←simplicialClassPullback_classes _ _ (ha (2*r)).1,(ha (2*r)).2]
        exact hQ₂ r
      obtain ⟨corr,hcorr⟩ := exists_coboundary_of_equal_simplicialClass _ _
        (cochainPullback_cocycle _ _ (ha (2*r)).1)
        (simplicialCoboundary_transport_zero _ _ (torusElementaryPontryaginCochain_closed r (i+1))) h₁
      refine ⟨fun p => corr p.toAdditive,fun p g hg hp => ?_⟩
      have h₂ : (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r))).app _
          p.toAdditive=linearSimplexOf g hg := by
        refine singleObj_functor_ext (fun k l u => ?_)
        apply ContinuousMap.ext
        intro x
        apply Units.ext
        change (unitaryRealificationMatrix r (torusUnitaryDiagonal r (p.vertices l x-p.vertices k x))).val=g k l x
        refine Matrix.ext_of_mulVec_single fun j => ?_
        rw [hp,unitaryRealificationMatrix_mulVec]
        exact unitaryRealifiedAction_diagonal _ _ _
      have h₃ := congrFun hcorr p.toAdditive
      rw [hc (2*r) g hg,←h₂]
      exact h₃
  obtain ⟨c,hc,hn⟩ := main (4*(i+1)-1) (by omega)
  refine ⟨c,hc,fun r => ?_⟩
  obtain ⟨corr,hcorr⟩ := hn (by omega) r
  exact ⟨corr,fun p g hg hp => hcorr p g hg hp⟩

end Novikov.PontryaginDef
