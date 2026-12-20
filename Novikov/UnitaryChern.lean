module

public import Novikov.BorelEuler
public import Novikov.UnitaryTorusDetection

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial Matrix ComplexConjugate

namespace Novikov.PontryaginDef

theorem unitComplexVector_dot {n : ℕ} (w : Fin n → ℂ) :
    ((∑ i,Complex.normSq (w i) : ℝ) : ℂ)=star w ⬝ᵥ w := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_conj_mul_self)

def unitarySphere {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) (v : UnitComplexVector n) :
    UnitComplexVector n :=
  ⟨g.val *ᵥ v.val,by
    apply Complex.ofReal_injective
    have hg : star g.val*g.val=1 := Matrix.UnitaryGroup.star_mul_self g
    rw [unitComplexVector_dot,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
      ←Matrix.star_eq_conjTranspose,hg,Matrix.vecMul_one,←unitComplexVector_dot,v.property]⟩

instance (priority := high) (n : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (UnitComplexVector n) where
  smul := unitarySphere
  one_smul v := Subtype.ext (Matrix.one_mulVec v.val)
  mul_smul g h v := Subtype.ext (Matrix.mulVec_mulVec v.val g.val h.val).symm

instance (n : ℕ) : ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (UnitComplexVector n) :=
  ⟨Continuous.subtype_mk (Continuous.matrix_mulVec (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)) _⟩

theorem exists_sphere_lift (m k : ℕ) (P : C(SimplexWeight ⦋k⦌,ComplexProjectiveSpace (m+1))) :
    ∃ b : C(SimplexWeight ⦋k⦌,UnitaryMatrices (m+1)), ∀ t,
      complexProjectiveProjection (m+1) (unitarySphere (b t) (projectiveBasisVector (Fin.last m)))=P t := by
  obtain ⟨b,hb⟩ := exists_unitary_simplex_lift (Fin.last m) P
  refine ⟨b,fun t => Subtype.ext (Eq.trans ?_ (hb t))⟩
  change Matrix.vecMulVec ((b t).val *ᵥ Pi.single (Fin.last m) 1)
      (star ((b t).val *ᵥ Pi.single (Fin.last m) 1))=
    (b t).val*Matrix.vecMulVec (Pi.single (Fin.last m) 1) (star (Pi.single (Fin.last m) 1))*star (b t).val
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,Matrix.star_eq_conjTranspose]

theorem exists_sphere_frame (m k : ℕ) (T : C(SimplexWeight ⦋k⦌,UnitComplexVector (m+1))) :
    ∃ a : C(SimplexWeight ⦋k⦌,UnitaryMatrices (m+1)),
      ∀ t, unitarySphere (a t) (projectiveBasisVector (Fin.last m))=T t := by
  obtain ⟨b,hb⟩ := exists_sphere_lift m k
    ⟨fun t => complexProjectiveProjection (m+1) (T t),
      (complexProjectiveProjection_continuous (m+1)).comp T.continuous⟩
  let l := Fin.last m
  let w (t : SimplexWeight ⦋k⦌) : Fin (m+1) → ℂ := (b t).val *ᵥ Pi.single l 1
  let c (t : SimplexWeight ⦋k⦌) : ℂ := star (T t).val ⬝ᵥ w t
  have hz (t : SimplexWeight ⦋k⦌) : ∃ z : Circle, ∀ i, w t i=(z : ℂ)*(T t).val i := by
    have h := (complexProjectiveProjection_fibers (T t)
      (unitarySphere (b t) (projectiveBasisVector l))).mp (hb t).symm
    obtain ⟨z,hz,-⟩ := h
    exact ⟨z,fun i => (congrArg (fun v : UnitComplexVector (m+1) => v.val i) hz).symm⟩
  have hc (t : SimplexWeight ⦋k⦌) : conj (c t)*c t=1 ∧ w t=c t • (T t).val := by
    obtain ⟨z,hz⟩ := hz t
    have hw : w t=(z : ℂ) • (T t).val := funext hz
    have hT : star (T t).val ⬝ᵥ (T t).val=1 := by
      rw [←unitComplexVector_dot,(T t).property,Complex.ofReal_one]
    have hcz : c t=z := by
      change star (T t).val ⬝ᵥ w t=_
      rw [hw,dotProduct_smul,hT,smul_eq_mul,mul_one]
    refine ⟨?_,by rw [hcz]; exact hw⟩
    rw [hcz,←Complex.normSq_eq_conj_mul_self,Circle.normSq_coe,Complex.ofReal_one]
  have hcont : Continuous c := by
    have h₁ : Continuous (fun t => star (T t).val) := (continuous_subtype_val.comp T.continuous).star
    have h₂ : Continuous w := Continuous.matrix_mulVec (continuous_subtype_val.comp b.continuous)
      continuous_const
    exact h₁.dotProduct h₂
  let D (t : SimplexWeight ⦋k⦌) : Fin (m+1) → ℂ := Function.update (fun _ => 1) l (conj (c t))
  have hD (t : SimplexWeight ⦋k⦌) : Matrix.diagonal (D t)∈Matrix.unitaryGroup (Fin (m+1)) ℂ := by
    refine Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr (fun i => ?_))
    by_cases hi : i=l
    · subst hi
      rw [show D t l=conj (c t) from Function.update_self _ _ _,Unitary.mem_iff]
      change conj (conj (c t))*conj (c t)=1 ∧ conj (c t)*conj (conj (c t))=1
      rw [Complex.conj_conj]
      exact ⟨(mul_comm _ _).trans (hc t).1,(hc t).1⟩
    · rw [show D t i=1 from Function.update_of_ne hi _ _]
      exact one_mem _
  have hDc : Continuous D :=
    continuous_const.update l (continuous_star.comp hcont)
  let δ : C(SimplexWeight ⦋k⦌,UnitaryMatrices (m+1)) :=
    ⟨fun t => ⟨Matrix.diagonal (D t),hD t⟩,(Continuous.matrix_diagonal hDc).subtype_mk _⟩
  refine ⟨b*δ,fun t => Subtype.ext ?_⟩
  change ((b t).val*Matrix.diagonal (D t)) *ᵥ Pi.single l 1=(T t).val
  rw [←Matrix.mulVec_mulVec]
  have h : Matrix.diagonal (D t) *ᵥ Pi.single l 1=conj (c t) • Pi.single (M := fun _ => ℂ) l 1 := by
    funext i
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i=l
    · subst hi
      rw [show D t l=conj (c t) from Function.update_self _ _ _]
    · rw [Pi.single_eq_of_ne hi,mul_zero,mul_zero]
  rw [h,Matrix.mulVec_smul]
  change conj (c t) • w t=(T t).val
  rw [(hc t).2,smul_smul,(hc t).1,one_smul]

instance (m : ℕ) : PathConnectedSpace (UnitComplexVector (m+1)) := by
  have h : Function.Surjective (fun g : UnitaryMatrices (m+1) =>
      unitarySphere g (projectiveBasisVector (Fin.last m))) := by
    intro v
    obtain ⟨a,ha⟩ := exists_sphere_frame m 0 (ContinuousMap.const _ v)
    exact ⟨a default,ha default⟩
  exact h.pathConnectedSpace (Continuous.subtype_mk
    (Continuous.matrix_mulVec continuous_subtype_val continuous_const) _)

def complexVectorNorm {n : ℕ} (w : Fin n → ℂ) : ℝ := Real.sqrt (∑ i,Complex.normSq (w i))

theorem complexVectorNorm_continuous (n : ℕ) : Continuous (complexVectorNorm (n := n)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
    Complex.continuous_normSq.comp (continuous_apply i)))

theorem complexVectorNorm_pos {n : ℕ} {w : Fin n → ℂ} (hw : w≠0) : 0<complexVectorNorm w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩)

theorem complexVectorNorm_unit {n : ℕ} (v : UnitComplexVector n) : complexVectorNorm v.val=1 := by
  rw [complexVectorNorm,v.property,Real.sqrt_one]

theorem unitComplexVector_ne_zero {n : ℕ} (v : UnitComplexVector n) : v.val≠0 := by
  intro h
  have h₁ := v.property
  rw [h] at h₁
  simp only [Pi.zero_apply,map_zero,Finset.sum_const_zero] at h₁
  exact zero_ne_one h₁

def complexNormalize {n : ℕ} (x : puncturedSpace (Fin n → ℂ)) : UnitComplexVector n :=
  ⟨(complexVectorNorm x.val)⁻¹ • x.val,by
    have h : 0≤∑ i,Complex.normSq (x.val i) := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
    have hp := complexVectorNorm_pos x.property
    have hs : complexVectorNorm x.val*complexVectorNorm x.val=∑ i,Complex.normSq (x.val i) :=
      Real.mul_self_sqrt h
    simp only [Pi.smul_apply,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,←Finset.mul_sum]
    rw [←hs,←mul_inv]
    exact inv_mul_cancel₀ (mul_ne_zero hp.ne' hp.ne')⟩

theorem complexNormalize_continuous (n : ℕ) : Continuous (complexNormalize (n := n)) := by
  apply Continuous.subtype_mk
  exact (((complexVectorNorm_continuous n).comp continuous_subtype_val).inv₀
    (fun x => (complexVectorNorm_pos x.property).ne')).smul continuous_subtype_val

def sphereHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (UnitComplexVector n) (puncturedSpace (Fin n → ℂ)) where
  toFun := ⟨fun v => ⟨v.val,unitComplexVector_ne_zero v⟩,Continuous.subtype_mk
    (show Continuous (fun v : UnitComplexVector n => v.val) from continuous_subtype_val) _⟩
  invFun := ⟨complexNormalize,complexNormalize_continuous n⟩
  left_inv := by
    have h : (⟨complexNormalize,complexNormalize_continuous n⟩ : C(puncturedSpace (Fin n → ℂ),UnitComplexVector n)).comp
        ⟨fun v => ⟨v.val,unitComplexVector_ne_zero v⟩,Continuous.subtype_mk
          (show Continuous (fun v : UnitComplexVector n => v.val) from continuous_subtype_val) _⟩=
          ContinuousMap.id (UnitComplexVector n) := by
      apply ContinuousMap.ext
      intro v
      apply Subtype.ext
      change (complexVectorNorm v.val)⁻¹ • v.val=v.val
      rw [complexVectorNorm_unit,inv_one,one_smul]
    rw [h]
  right_inv := by
    refine ⟨⟨⟨fun z => ⟨((1-(z.1 : ℝ))*(complexVectorNorm z.2.val)⁻¹+(z.1 : ℝ)) • z.2.val,?_⟩,?_⟩,?_,?_⟩⟩
    · have hp := inv_pos.mpr (complexVectorNorm_pos z.2.property)
      have h₀ : (0 : ℝ)≤z.1 := z.1.property.1
      have h₁ : (z.1 : ℝ)≤1 := z.1.property.2
      refine smul_ne_zero (ne_of_gt ?_) z.2.property
      rcases eq_or_lt_of_le h₀ with h | h
      · rw [←h,sub_zero,one_mul,add_zero]
        exact hp
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) hp.le) h
    · apply Continuous.subtype_mk
      have ht : Continuous (fun z : unitInterval × puncturedSpace (Fin n → ℂ) => (z.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      refine Continuous.smul (Continuous.add (Continuous.mul (continuous_const.sub ht) ?_) ht)
        (continuous_subtype_val.comp continuous_snd)
      exact (((complexVectorNorm_continuous n).comp (continuous_subtype_val.comp continuous_snd)).inv₀
        (fun z => (complexVectorNorm_pos z.2.property).ne'))
    · intro x
      apply Subtype.ext
      change ((1-((0 : unitInterval) : ℝ))*(complexVectorNorm x.val)⁻¹+((0 : unitInterval) : ℝ)) • x.val=
        (complexVectorNorm x.val)⁻¹ • x.val
      rw [Set.Icc.coe_zero,sub_zero,one_mul,add_zero]
    · intro x
      apply Subtype.ext
      change ((1-((1 : unitInterval) : ℝ))*(complexVectorNorm x.val)⁻¹+((1 : unitInterval) : ℝ)) • x.val=x.val
      rw [Set.Icc.coe_one,sub_self,zero_mul,zero_add,one_smul]

def complexEuclideanEquiv (m : ℕ) : (Fin (2*m+2) → ℝ) ≃L[ℝ] (Fin (m+1) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_fin_fun,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Complex.finrank_real_complex,smul_eq_mul]
    ring)

def sphereHomologyEquiv (m q : ℕ) :
    (freeSimplicialComplex (borelFiber (UnitComplexVector (m+1)))).homology q ≃ₗ[ℚ]
      rationalHomology (puncturedEuclideanSpace (2*m+2)) q :=
  (freeSingularHomologyIso (TopCat.of (UnitComplexVector (m+1))) q).toLinearEquiv.trans
    (rationalHomologyEquivOfHomotopy (X := TopCat.of (UnitComplexVector (m+1)))
      (Y := puncturedEuclideanSpace (2*m+2))
      ((sphereHomotopyEquiv (m+1)).trans
        (puncturedLinearHomeomorph (complexEuclideanEquiv m)).symm.toHomotopyEquiv) q)

theorem sphere_homology_vanishing (m j : ℕ) (hj : j+1<2*m+1) :
    IsZero ((freeSimplicialComplex (borelFiber (UnitComplexVector (m+1)))).homology (j+1)) := by
  have h := ModuleCat.subsingleton_of_isZero (puncturedEuclideanHomologyOffTop (2*m+1) j (by omega))
  have : Subsingleton ((freeSimplicialComplex (borelFiber (UnitComplexVector (m+1)))).homology (j+1)) :=
    (sphereHomologyEquiv m (j+1)).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

def sphereTopEquiv (m : ℕ) :
    (freeSimplicialComplex (borelFiber (UnitComplexVector (m+1)))).homology (2*m+1) ≃ₗ[ℚ] ℚ :=
  (sphereHomologyEquiv m (2*m+1)).trans (puncturedEuclideanTopHomologyEquiv (2*m))

instance (n : ℕ) : MulAction Circle (UnitComplexVector n) where
  smul := unitComplexVectorPhase
  one_smul := unitComplexVectorPhase_one
  mul_smul a b v := Subtype.ext (funext fun i => mul_assoc (a : ℂ) b (v.val i))

instance (n : ℕ) : ContinuousSMul Circle (UnitComplexVector n) :=
  ⟨unitComplexVectorPhase_continuous n⟩

instance : PathConnectedSpace Circle :=
  Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous

section Point

variable (X : SSet.{0}) [∀ q, Subsingleton (X.obj q)]

theorem point_homology_vanishing (v : X _⦋0⦌) (j : ℕ) :
    IsZero ((freeSimplicialComplex X).homology (j+1)) := by
  let f : X ⟶ SSet.stdSimplex.{0}.obj ⦋0⦌ :=
    { app := fun q => TypeCat.ofHom fun _ => SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop ⦋0⦌ 0)
      naturality := fun q r θ => by
        apply ConcreteCategory.hom_ext
        intro x
        apply SSet.stdSimplex.objEquiv.{0}.injective
        rfl }
  let g : SSet.stdSimplex.{0}.obj ⦋0⦌ ⟶ X :=
    { app := fun q => TypeCat.ofHom fun _ => X.map (SimplexCategory.const q.unop ⦋0⦌ 0).op v
      naturality := fun q r θ => by
        apply ConcreteCategory.hom_ext
        intro x
        exact Subsingleton.elim _ _ }
  have h : f ≫ g=𝟙 X := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim _ _
  have hz : ∀ y : (freeSimplicialComplex X).homology (j+1), y=0 := by
    intro y
    have hf : freeHomologyMap f (j+1) y=0 := by
      obtain ⟨u,hu⟩ := chainClass_surjective (freeSimplicialComplex (SSet.stdSimplex.{0}.obj ⦋0⦌)) (j+1)
        (freeHomologyMap f (j+1) y)
      rw [←hu,chainClass_zero_iff_boundary]
      exact (standardSimplex_contraction ⦋0⦌).cycle j u.1 (LinearMap.mem_ker.mp u.2)
    rw [←freeHomologyMap_id_apply X (j+1) y,←h,freeHomologyMap_comp_apply,hf,map_zero]
  have : Subsingleton ((freeSimplicialComplex X).homology (j+1)) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end Point

theorem product_boundary (a : SimplexCategory) (Y : SSet.{0}) (j : ℕ)
    (h : IsZero ((freeSimplicialComplex Y).homology j))
    (w : (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)).X j)
    (hw : (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)).d j (j-1) w=0) :
    ∃ b : (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)).X (j+1),
      (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)).d (j+1) j b=w := by
  let u : simplicialCycles (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y) j := ⟨w,LinearMap.mem_ker.mpr hw⟩
  have hu : chainClass (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)) j u=0 := by
    apply (simplicialProductSnd_homology_bijective Y a j).1
    have : Subsingleton ((freeSimplicialComplex Y).homology j) := ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim _ _
  exact (chainClass_zero_iff_boundary _ _ u).mp hu

theorem product_vertices (a : SimplexCategory) (Y : SSet.{0})
    (hY : ∀ x y : Y _⦋0⦌, ∃ c : (freeSimplicialComplex Y).X 1, (freeSimplicialComplex Y).d 1 0 c=
      (Finsupp.single x 1-Finsupp.single y 1 : freeSimplicialChain Y 0))
    (u v : (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y) _⦋0⦌) :
    ∃ c : (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)).X 1,
      (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y)).d 1 0 c=
        (Finsupp.single u 1-Finsupp.single v 1 :
          freeSimplicialChain (simplicialProduct (SSet.stdSimplex.{0}.obj a) Y) 0) := by
  let P := simplicialProduct (SSet.stdSimplex.{0}.obj a) Y
  let π := simplicialProductSnd (SSet.stdSimplex.{0}.obj a) Y
  let x : simplicialCycles P 0 := ⟨(Finsupp.single u 1 : freeSimplicialChain P 0),freeSimplicial_vertex_cycle _ _⟩
  let y : simplicialCycles P 0 := ⟨(Finsupp.single v 1 : freeSimplicialChain P 0),freeSimplicial_vertex_cycle _ _⟩
  have h : chainClass (freeSimplicialComplex P) 0 x=chainClass (freeSimplicialComplex P) 0 y := by
    apply (simplicialProductSnd_homology_bijective Y a 0).1
    rw [←simplicialCycleMap_class,←simplicialCycleMap_class,chainClass_eq_iff_boundary]
    obtain ⟨c,hc⟩ := hY (π.app _ u) (π.app _ v)
    refine ⟨c,hc.trans ?_⟩
    change _=freeSimplicialMap π 0 (Finsupp.single u 1)-freeSimplicialMap π 0 (Finsupp.single v 1)
    rw [freeSimplicialMap_single,freeSimplicialMap_single]
  exact (chainClass_eq_iff_boundary _ _ x y).mp h

abbrev circleTotal : SSet.{0} := borelSpace Circle Circle

theorem circleStabilizer_trivial : Subsingleton (MulAction.stabilizer Circle (1 : Circle)) := by
  have h (g : MulAction.stabilizer Circle (1 : Circle)) : g.val=1 := by
    have hg : g.val*1=1 := g.property
    rwa [mul_one] at hg
  exact ⟨fun a b => Subtype.ext ((h a).trans (h b).symm)⟩

theorem monoidClassifying_subsingleton (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    [Subsingleton A] (q : SimplexCategoryᵒᵖ) : Subsingleton ((monoidClassifying A).obj q) := by
  refine ⟨fun x y => ?_⟩
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro t
  exact Subsingleton.elim _ _

theorem circleTotal_vanishing (j : ℕ) : IsZero ((freeSimplicialComplex circleTotal).homology (j+1)) := by
  have := circleStabilizer_trivial
  have := monoidClassifying_subsingleton (MulAction.stabilizer Circle (1 : Circle))
  have hz := ModuleCat.subsingleton_of_isZero (point_homology_vanishing
    (monoidClassifying (MulAction.stabilizer Circle (1 : Circle))) (trivialClassifyingSimplex _ ⦋0⦌) j)
  have hb := borelStabilizerMap_homology_bijective (G := Circle) (1 : Circle)
    (fun _ T => ⟨T,fun t => mul_one (T t)⟩) (j+1)
  have : Subsingleton ((freeSimplicialComplex circleTotal).homology (j+1)) := hb.2.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

theorem circleTotal_vertices (x y : circleTotal _⦋0⦌) :
    ∃ c : (freeSimplicialComplex circleTotal).X 1, (freeSimplicialComplex circleTotal).d 1 0 c=
      (Finsupp.single x 1-Finsupp.single y 1 : freeSimplicialChain circleTotal 0) := by
  have h (z : circleTotal _⦋0⦌) : (borelFiberInclusion Circle Circle).app _ (borelSimplex z.2)=z := by
    refine Prod.ext ?_ (borelValue_borelSimplex _)
    exact ComposableArrows.ext₀ rfl
  obtain ⟨c,hc⟩ := borelFiber_vertices (F := Circle) (borelSimplex x.2) (borelSimplex y.2)
  refine ⟨freeSimplicialMap (borelFiberInclusion Circle Circle) 1 c,?_⟩
  have hc' : freeSimplicialBoundary (borelFiber Circle) 0 c=
      Finsupp.single (borelSimplex x.2) 1-Finsupp.single (borelSimplex y.2) 1 := by
    rw [freeSimplicialComplex_d] at hc
    exact hc
  rw [freeSimplicialComplex_d]
  change freeSimplicialBoundary circleTotal 0 (freeSimplicialMap (borelFiberInclusion Circle Circle) 1 c)=_
  refine (freeSimplicialMap_boundary (borelFiberInclusion Circle Circle) 0 c).trans
    ((congrArg (freeSimplicialMap (borelFiberInclusion Circle Circle) 0) hc').trans ?_)
  refine (map_sub (freeSimplicialMap (borelFiberInclusion Circle Circle) 0) _ _).trans ?_
  rw [freeSimplicialMap_single,freeSimplicialMap_single,h,h]

section Circle

variable (M : ℕ)

abbrev circleSphere : SSet.{0} := borelSpace Circle (UnitComplexVector (M+1))

def circleQuotient : circleSphere M ⟶ TopCat.toSSet.obj (complexProjectiveTop M) where
  app q := TypeCat.ofHom fun e => (TopCat.toSSetObjEquiv (complexProjectiveTop M) q).symm
    ((⟨complexProjectiveProjection (M+1),complexProjectiveProjection_continuous (M+1)⟩ :
      C(UnitComplexVector (M+1),complexProjectiveTop M)).comp e.2)
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro e
    apply (TopCat.toSSetObjEquiv (complexProjectiveTop M) r).injective
    apply ContinuousMap.ext
    intro t
    exact complexProjectiveProjection_phase (borelChartTwist e.1 θ.unop t)
      (e.2 (simplexWeightsMap θ.unop t))

theorem circleQuotient_value {q : SimplexCategoryᵒᵖ} (e : (circleSphere M).obj q) (t : SimplexWeight q.unop) :
    TopCat.toSSetObjEquiv (complexProjectiveTop M) q ((circleQuotient M).app q e) t=
      complexProjectiveProjection (M+1) (e.2 t) :=
  rfl

theorem circlePhase_spec (v w : UnitComplexVector (M+1))
    (h : complexProjectiveProjection (M+1) v=complexProjectiveProjection (M+1) w) :
    ∃ z : Circle, (z : ℂ)=star v.val ⬝ᵥ w.val ∧ z • v=w := by
  obtain ⟨z,hz,-⟩ := (complexProjectiveProjection_fibers v w).mp h
  refine ⟨z,?_,hz⟩
  have hw : w.val=(z : ℂ) • v.val := (congrArg Subtype.val hz).symm
  have h₁ : star v.val ⬝ᵥ v.val=1 := by
    rw [←unitComplexVector_dot,v.property,Complex.ofReal_one]
  rw [hw,dotProduct_smul,h₁,smul_eq_mul,mul_one]

def circlePhasePoint (v w : UnitComplexVector (M+1))
    (h : complexProjectiveProjection (M+1) v=complexProjectiveProjection (M+1) w) : Circle :=
  ⟨star v.val ⬝ᵥ w.val,by
    obtain ⟨z,hz,-⟩ := circlePhase_spec M v w h
    rw [←hz]
    exact z.property⟩

def circlePhase {X : Type} [TopologicalSpace X] (v w : C(X,UnitComplexVector (M+1)))
    (h : ∀ t, complexProjectiveProjection (M+1) (v t)=complexProjectiveProjection (M+1) (w t)) : C(X,Circle) :=
  ⟨fun t => circlePhasePoint M (v t) (w t) (h t),continuous_induced_rng.mpr
    (((show Continuous (fun u : UnitComplexVector (M+1) => u.val) from continuous_subtype_val).comp
      v.continuous).star.dotProduct
      ((show Continuous (fun u : UnitComplexVector (M+1) => u.val) from continuous_subtype_val).comp
        w.continuous))⟩

theorem circlePhase_smul {X : Type} [TopologicalSpace X] (v w : C(X,UnitComplexVector (M+1)))
    (h : ∀ t, complexProjectiveProjection (M+1) (v t)=complexProjectiveProjection (M+1) (w t)) (t : X) :
    circlePhase M v w h t • v t=w t := by
  obtain ⟨z,hz,hzv⟩ := circlePhase_spec M (v t) (w t) (h t)
  have he : circlePhase M v w h t=z := Subtype.ext hz.symm
  rw [he,hzv]

theorem circlePhase_unique {X : Type} [TopologicalSpace X] (v w : C(X,UnitComplexVector (M+1)))
    (h : ∀ t, complexProjectiveProjection (M+1) (v t)=complexProjectiveProjection (M+1) (w t)) (t : X)
    (z : Circle) (hz : z • v t=w t) : circlePhase M v w h t=z := by
  apply Subtype.ext
  change star (v t).val ⬝ᵥ (w t).val=(z : ℂ)
  have hw : (w t).val=(z : ℂ) • (v t).val := (congrArg Subtype.val hz).symm
  rw [hw,dotProduct_smul,←unitComplexVector_dot,(v t).property,Complex.ofReal_one,smul_eq_mul,mul_one]

variable (x : (TopCat.toSSet.obj (complexProjectiveTop M)).Elements)
  (l : C(SimplexWeight x.obj.unop,UnitComplexVector (M+1)))
  (hl : ∀ t, complexProjectiveProjection (M+1) (l t)=
    TopCat.toSSetObjEquiv (complexProjectiveTop M) x.obj x.val t)

include hl in
theorem circleFiber_projection {q : SimplexCategoryᵒᵖ} (w : (fiberObject (circleQuotient M) x).obj q)
    (t : SimplexWeight q.unop) :
    complexProjectiveProjection (M+1) (l (simplexWeightsMap w.val.1 t))=
      complexProjectiveProjection (M+1) (w.val.2.2 t) := by
  refine (hl _).trans ?_
  have h := congrArg (fun s => TopCat.toSSetObjEquiv (complexProjectiveTop M) q s t) w.property
  exact h.symm

def circleFiberForward : fiberObject (circleQuotient M) x ⟶
    simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) circleTotal where
  app q := TypeCat.ofHom fun w => (SSet.stdSimplex.objEquiv.{0}.symm w.val.1,
    (w.val.2.1,circlePhase M (l.comp (simplexWeightsMap w.val.1)) w.val.2.2
      (circleFiber_projection M x l hl w)))
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro w
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply ContinuousMap.ext
    intro t
    refine circlePhase_unique M _ _ _ t _ ?_
    change (borelChartTwist w.val.2.1 θ.unop t*
        circlePhase M (l.comp (simplexWeightsMap w.val.1)) w.val.2.2 (circleFiber_projection M x l hl w)
          (simplexWeightsMap θ.unop t)) • l (simplexWeightsMap (θ.unop ≫ w.val.1) t)=
      borelChartTwist w.val.2.1 θ.unop t • w.val.2.2 (simplexWeightsMap θ.unop t)
    rw [mul_smul,simplexWeightsMap_comp,ContinuousMap.comp_apply]
    exact congrArg (borelChartTwist w.val.2.1 θ.unop t • ·)
      (circlePhase_smul M (l.comp (simplexWeightsMap w.val.1)) w.val.2.2
        (circleFiber_projection M x l hl w) (simplexWeightsMap θ.unop t))

def circleFiberBackward : simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) circleTotal ⟶
    fiberObject (circleQuotient M) x :=
  borelFiberLift (circleQuotient M) x (fun _ z => SSet.stdSimplex.objEquiv.{0} z.1)
    { app := fun q => TypeCat.ofHom fun z => (z.2.1,
        borelTwist (F := UnitComplexVector (M+1)) z.2.2
          (l.comp (simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} z.1))))
      naturality := fun q r θ => by
        apply ConcreteCategory.hom_ext
        intro z
        refine Prod.ext rfl ?_
        apply ContinuousMap.ext
        intro t
        let a := SSet.stdSimplex.objEquiv.{0} z.1
        change (borelChartTwist z.2.1 θ.unop t*z.2.2 (simplexWeightsMap θ.unop t)) •
            l (simplexWeightsMap (θ.unop ≫ a) t)=
          borelChartTwist z.2.1 θ.unop t •
            (z.2.2 (simplexWeightsMap θ.unop t) • l (simplexWeightsMap a (simplexWeightsMap θ.unop t)))
        rw [mul_smul,simplexWeightsMap_comp,ContinuousMap.comp_apply] }
    (fun _ _ _ _ => rfl)
    (fun q z => by
      apply (TopCat.toSSetObjEquiv (complexProjectiveTop M) q).injective
      apply ContinuousMap.ext
      intro t
      let a := SSet.stdSimplex.objEquiv.{0} z.1
      change complexProjectiveProjection (M+1) (z.2.2 t • l (simplexWeightsMap a t))=
        TopCat.toSSetObjEquiv (complexProjectiveTop M) x.obj x.val (simplexWeightsMap a t)
      exact (complexProjectiveProjection_phase (z.2.2 t) _).trans (hl _))

theorem circleFiber_retract : circleFiberForward M x l hl ≫ circleFiberBackward M x l hl=𝟙 _ := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro w
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ContinuousMap.ext
  intro t
  exact circlePhase_smul M (l.comp (simplexWeightsMap w.val.1)) w.val.2.2
    (circleFiber_projection M x l hl w) t

theorem circleQuotient_homology_bijective (n : ℕ) :
    Function.Bijective (freeHomologyMap (circleQuotient M) n) := by
  have hlift (x : (TopCat.toSSet.obj (complexProjectiveTop M)).Elements) :
      ∃ l : C(SimplexWeight x.obj.unop,UnitComplexVector (M+1)), ∀ t,
        complexProjectiveProjection (M+1) (l t)=TopCat.toSSetObjEquiv (complexProjectiveTop M) x.obj x.val t := by
    obtain ⟨b,hb⟩ := exists_sphere_lift M x.obj.unop.len
      (TopCat.toSSetObjEquiv (complexProjectiveTop M) x.obj x.val)
    exact ⟨⟨fun t => unitarySphere (b t) (projectiveBasisVector (Fin.last M)),Continuous.subtype_mk
      (Continuous.matrix_mulVec (continuous_subtype_val.comp b.continuous) continuous_const) _⟩,hb⟩
  choose l hl using hlift
  let v (x : (TopCat.toSSet.obj (complexProjectiveTop M)).Elements) :
      (simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) circleTotal) _⦋0⦌ :=
    (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋0⦌ x.obj.unop 0),
      (trivialClassifyingSimplex Circle ⦋0⦌,ContinuousMap.const _ 1))
  refine freeHomologyMap_bijective_of_acyclic_fibers _ (n+1) n (Nat.lt_succ_self n)
    (fun x => (circleFiberBackward M x (l x) (hl x)).app _ (v x)) (fun x a b => ?_) (fun x j _ w hw => ?_)
  · obtain ⟨c,hc⟩ := product_vertices x.obj.unop circleTotal circleTotal_vertices
      ((circleFiberForward M x (l x) (hl x)).app _ a) ((circleFiberForward M x (l x) (hl x)).app _ b)
    refine ⟨freeSimplicialMap (circleFiberBackward M x (l x) (hl x)) 1 c,
      borel_boundary_retract _ _ (circleFiber_retract M x (l x) (hl x)) 0 _ c (hc.trans ?_)⟩
    change _=freeSimplicialMap (circleFiberForward M x (l x) (hl x)) 0 (Finsupp.single a 1-Finsupp.single b 1)
    rw [map_sub,freeSimplicialMap_single,freeSimplicialMap_single]
  · have hw' : (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) circleTotal)).d
        (j+1) j (freeSimplicialMap (circleFiberForward M x (l x) (hl x)) (j+1) w)=0 := by
      have h := ConcreteCategory.congr_hom
        ((freeSimplicialComplexMap (circleFiberForward M x (l x) (hl x))).comm (j+1) j) w
      change (freeSimplicialComplex (simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) circleTotal)).d (j+1) j
          (freeSimplicialMap (circleFiberForward M x (l x) (hl x)) (j+1) w)=
        freeSimplicialMap (circleFiberForward M x (l x) (hl x)) j
          ((freeSimplicialComplex (fiberObject (circleQuotient M) x)).d (j+1) j w) at h
      rw [h,hw]
      exact map_zero _
    obtain ⟨b,hb⟩ := product_boundary x.obj.unop circleTotal (j+1) (circleTotal_vanishing j) _ hw'
    exact ⟨_,borel_boundary_retract _ _ (circleFiber_retract M x (l x) (hl x)) (j+1) w b hb⟩

end Circle

theorem circleClassifying_odd_vanishing (q : ℕ) (hq : Odd q) :
    IsZero ((freeSimplicialComplex (monoidClassifying Circle)).homology q) := by
  have h₁ : Subsingleton ((freeSimplicialComplex (TopCat.toSSet.obj (complexProjectiveTop q))).homology q) := by
    have h := ModuleCat.subsingleton_of_isZero
      (complexProjectiveHomologyOffDegree q q (Or.inl (Nat.odd_iff.mp hq)))
    exact (freeSingularHomologyIso (complexProjectiveTop q) q).toLinearEquiv.toEquiv.subsingleton
  have h₂ : Subsingleton ((freeSimplicialComplex (circleSphere q)).homology q) :=
    (circleQuotient_homology_bijective q q).1.subsingleton
  have h₃ := borelProjection_homology_bijective (G := Circle) (F := UnitComplexVector (q+1)) (2*q+1) q
    (by omega) (fun j hj => sphere_homology_vanishing q j hj)
  have : Subsingleton ((freeSimplicialComplex (monoidClassifying Circle)).homology q) := h₃.2.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

def unitaryOneToCircle : UnitaryMatrices 1 →ₜ* Circle where
  toFun g := ⟨g.val 0 0,mem_sphere_zero_iff_norm.mpr (by
    have h : star g.val*g.val=1 := Matrix.UnitaryGroup.star_mul_self g
    have h₀ := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply_eq,Matrix.star_apply,Complex.star_def,
      ←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_one] at h₀
    rw [Complex.norm_def,Complex.ofReal_injective h₀,Real.sqrt_one])⟩
  map_one' := Subtype.ext (Matrix.one_apply_eq (α := ℂ) (0 : Fin 1))
  map_mul' g h := by
    apply Subtype.ext
    change (g.val*h.val) 0 0=g.val 0 0*h.val 0 0
    rw [Matrix.mul_apply,Fin.sum_univ_one]
  continuous_toFun := (continuous_subtype_val.matrix_elem 0 0).subtype_mk _

theorem circleToUnitary_one : circleToUnitary.comp unitaryOneToCircle=ContinuousMonoidHom.id (UnitaryMatrices 1) := by
  apply ContinuousMonoidHom.ext
  intro g
  apply Subtype.ext
  ext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  exact Matrix.diagonal_apply_eq _ _

theorem monoidClassifyingMap_retract_surjective {A B : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    [TopologicalSpace B] [Monoid B] [ContinuousMul B] (f : A →ₜ* B) (g : B →ₜ* A)
    (h : f.comp g=ContinuousMonoidHom.id B) (n : ℕ) :
    Function.Surjective (freeHomologyMap (monoidClassifyingMap f) n) := by
  intro y
  refine ⟨freeHomologyMap (monoidClassifyingMap g) n y,?_⟩
  rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,h,monoidClassifyingMap_id,freeHomologyMap_id_apply]

theorem product_odd_vanishing (S T : SSet.{0}) (n : ℕ)
    (h : ∀ p q, p+q=n → IsZero ((freeSimplicialComplex S).homology p) ∨
      IsZero ((freeSimplicialComplex T).homology q)) :
    IsZero ((freeSimplicialComplex (simplicialProduct S T)).homology n) := by
  have hz (z : (freeSimplicialComplex (simplicialProduct S T)).homology n) : z=0 := by
    induction z using simplicialPureCrossClass_induction n with
    | h0 => rfl
    | ha a b ha hb => rw [ha,hb,add_zero]
    | hp p q hpq a b =>
      apply (simplicialKunnethEquiv S T n).injective
      rw [simplicialKunneth_pure,map_zero]
      have h0 : chainClass (freeSimplicialComplex S) p a ⊗ₜ[ℚ] chainClass (freeSimplicialComplex T) q b=0 := by
        rcases h p q hpq with h | h
        · have := ModuleCat.subsingleton_of_isZero h
          rw [Subsingleton.elim (chainClass (freeSimplicialComplex S) p a) 0,TensorProduct.zero_tmul]
        · have := ModuleCat.subsingleton_of_isZero h
          rw [Subsingleton.elim (chainClass (freeSimplicialComplex T) q b) 0,TensorProduct.tmul_zero]
      rw [h0,map_zero]
  have : Subsingleton ((freeSimplicialComplex (simplicialProduct S T)).homology n) :=
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem unitaryOne_odd_vanishing (n : ℕ) (hn : Odd n) :
    IsZero ((freeSimplicialComplex (monoidClassifying (UnitaryMatrices 1))).homology n) := by
  have h := ModuleCat.subsingleton_of_isZero (circleClassifying_odd_vanishing n hn)
  have : Subsingleton ((freeSimplicialComplex (monoidClassifying (UnitaryMatrices 1))).homology n) :=
    (monoidClassifyingMap_retract_surjective circleToUnitary unitaryOneToCircle circleToUnitary_one n).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

theorem unitary_odd_vanishing (d n : ℕ) (hn : Odd n) :
    IsZero ((freeSimplicialComplex (monoidClassifying (UnitaryMatrices d))).homology n) := by
  induction d generalizing n with
  | zero =>
    have : Subsingleton (UnitaryMatrices 0) := ⟨fun a b => Subtype.ext (Matrix.ext fun i => i.elim0)⟩
    have := monoidClassifying_subsingleton (UnitaryMatrices 0)
    obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by
      obtain ⟨k,hk⟩ := hn
      omega⟩
    exact point_homology_vanishing _ (trivialClassifyingSimplex _ ⦋0⦌) j
  | succ d ih =>
    by_cases hd : d=0
    · subst hd
      exact unitaryOne_odd_vanishing n hn
    have hp : IsZero ((freeSimplicialComplex (simplicialProduct (monoidClassifying (UnitaryMatrices d))
        (monoidClassifying (UnitaryMatrices 1)))).homology n) := by
      refine product_odd_vanishing _ _ n (fun p q hpq => ?_)
      rcases Nat.even_or_odd p with hp | hp
      · refine Or.inr (unitaryOne_odd_vanishing q ?_)
        rw [←hpq] at hn
        exact (Nat.odd_add'.mp hn).mpr hp
      · exact Or.inl (ih p hp)
    have h := ModuleCat.subsingleton_of_isZero hp
    have : Subsingleton ((freeSimplicialComplex (monoidClassifying (UnitaryMatrices (d+1)))).homology n) :=
      (unitaryBlockSum_homology_surjective d (Nat.one_le_iff_ne_zero.mpr hd) n).subsingleton
    exact ModuleCat.isZero_of_subsingleton _

def unitaryStabilize (m : ℕ) : UnitaryMatrices m →ₜ* UnitaryMatrices (m+1) :=
  (unitaryBlockSum m 1).comp ((ContinuousMonoidHom.id (UnitaryMatrices m)).prod 1)

theorem unitaryStabilize_val (m : ℕ) (h : UnitaryMatrices m) (i j : Fin (m+1)) :
    (unitaryStabilize m h).val i j=
      if hij : i.val < m ∧ j.val < m then h.val ⟨i.val,hij.1⟩ ⟨j.val,hij.2⟩
      else if i=Fin.last m ∧ j=Fin.last m then 1 else 0 := by
  change (unitaryBlockSum m 1 (h,1)).val i j=_
  rw [unitaryBlockSum_val]
  split_ifs with h₁ h₂ h₃ h₄
  · rfl
  · change (1 : Matrix (Fin 1) (Fin 1) ℂ) _ _=1
    rw [Subsingleton.elim (⟨i.val-m,_⟩ : Fin 1) ⟨j.val-m,by omega⟩,Matrix.one_apply_eq]
  · refine absurd ⟨?_,?_⟩ h₃
    · exact Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) h₂.1)
    · exact Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) h₂.2)
  · obtain ⟨rfl,rfl⟩ := h₄
    exact absurd ⟨le_rfl,le_rfl⟩ h₂
  · rfl

theorem unitaryStabilize_fixes (m : ℕ) (h : UnitaryMatrices m) :
    unitarySphere (unitaryStabilize m h) (projectiveBasisVector (Fin.last m))=
      projectiveBasisVector (Fin.last m) := by
  apply Subtype.ext
  change (unitaryStabilize m h).val *ᵥ Pi.single (Fin.last m) 1=Pi.single (Fin.last m) 1
  rw [Matrix.mulVec_single_one]
  funext i
  change (unitaryStabilize m h).val i (Fin.last m)=_
  rw [unitaryStabilize_val,dite_eq_right]
  · by_cases hi : i=Fin.last m
    · rw [ite_eq_left ⟨hi,rfl⟩,hi,Pi.single_eq_same]
    · rw [ite_eq_right (fun h => hi h.1),Pi.single_eq_of_ne hi]
  · exact fun h => lt_irrefl m h.2

abbrev vectorStabilizer (m : ℕ) :=
  MulAction.stabilizer (UnitaryMatrices (m+1)) (projectiveBasisVector (Fin.last m))

def vectorToProjective (m : ℕ) : vectorStabilizer m →ₜ* projectiveStabilizer m where
  toFun g := ⟨g.val,by
    have h : (g.val : UnitaryMatrices (m+1)).val *ᵥ Pi.single (Fin.last m) 1=Pi.single (Fin.last m) 1 :=
      congrArg Subtype.val g.property
    apply Subtype.ext
    change g.val.val*Matrix.vecMulVec (Pi.single (Fin.last m) 1) (star (Pi.single (Fin.last m) 1))*
      star g.val.val=Matrix.vecMulVec (Pi.single (Fin.last m) 1) (star (Pi.single (Fin.last m) 1))
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_eq_conjTranspose,←Matrix.star_mulVec,h]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _

def vectorUpper (m : ℕ) : vectorStabilizer m →ₜ* UnitaryMatrices m :=
  (stabilizerUpper m).comp (vectorToProjective m)

def vectorStabilize (m : ℕ) : UnitaryMatrices m →ₜ* vectorStabilizer m where
  toFun h := ⟨unitaryStabilize m h,unitaryStabilize_fixes m h⟩
  map_one' := Subtype.ext (map_one (unitaryStabilize m))
  map_mul' a b := Subtype.ext (map_mul (unitaryStabilize m) a b)
  continuous_toFun := (unitaryStabilize m).continuous.subtype_mk _

theorem vectorStabilize_upper (m : ℕ) :
    (vectorStabilize m).comp (vectorUpper m)=ContinuousMonoidHom.id (vectorStabilizer m) := by
  apply ContinuousMonoidHom.ext
  intro g
  apply Subtype.ext
  have hl : stabilizerLower m (vectorToProjective m g)=1 := by
    apply Subtype.ext
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    have h : (g.val : UnitaryMatrices (m+1)).val *ᵥ Pi.single (Fin.last m) 1=Pi.single (Fin.last m) 1 :=
      congrArg Subtype.val g.property
    have h₁ := congrFun h (Fin.last m)
    rw [Matrix.mulVec_single_one,Pi.single_eq_same] at h₁
    change g.val.val (Fin.last m) (Fin.last m)=(1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [Matrix.one_apply_eq]
    exact h₁
  have h := congrArg (fun f => f (vectorToProjective m g)) (unitaryBlockSum_stabilizer m)
  change unitaryBlockSum m 1 (stabilizerUpper m (vectorToProjective m g),
    stabilizerLower m (vectorToProjective m g))=g.val at h
  rw [hl] at h
  exact h

theorem vectorUpper_stabilize (m : ℕ) :
    (vectorUpper m).comp (vectorStabilize m)=ContinuousMonoidHom.id (UnitaryMatrices m) := by
  apply ContinuousMonoidHom.ext
  intro h
  apply Subtype.ext
  ext i j
  change (unitaryStabilize m h).val i.castSucc j.castSucc=h.val i j
  rw [unitaryStabilize_val,dite_eq_left ⟨i.isLt,j.isLt⟩]
  rfl

theorem vectorStabilize_bijective (m n : ℕ) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap (vectorStabilize m)) n) := by
  refine ⟨fun a b h => ?_,monoidClassifyingMap_retract_surjective _ _ (vectorStabilize_upper m) n⟩
  have h' := congrArg (freeHomologyMap (monoidClassifyingMap (vectorUpper m)) n) h
  rwa [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,
    vectorUpper_stabilize,monoidClassifyingMap_id,freeHomologyMap_id_apply,freeHomologyMap_id_apply] at h'

theorem sphereStabilizer_bijective (m n : ℕ) :
    Function.Bijective (freeHomologyMap (borelStabilizerMap (G := UnitaryMatrices (m+1))
      (projectiveBasisVector (Fin.last m))) n) :=
  borelStabilizerMap_homology_bijective (G := UnitaryMatrices (m+1)) (projectiveBasisVector (Fin.last m))
    (exists_sphere_frame m) n

theorem unitaryStabilize_homology_bijective (m n : ℕ) (hn : n<2*m+1) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap (unitaryStabilize m)) n) := by
  have h₁ := borelProjection_homology_bijective (G := UnitaryMatrices (m+1)) (F := UnitComplexVector (m+1))
    (2*m+1) n hn (fun j hj => sphere_homology_vanishing m j hj)
  have h₂ := sphereStabilizer_bijective m n
  have h₃ := vectorStabilize_bijective m n
  have he : monoidClassifyingMap (unitaryStabilize m)=
      monoidClassifyingMap (vectorStabilize m) ≫ borelStabilizerMap (G := UnitaryMatrices (m+1))
        (projectiveBasisVector (Fin.last m)) ≫ borelProjection (UnitaryMatrices (m+1)) (UnitComplexVector (m+1)) := by
    rw [borelStabilizerMap_projection,←monoidClassifyingMap_comp]
    rfl
  have h : ⇑(freeHomologyMap (monoidClassifyingMap (unitaryStabilize m)) n)=
      freeHomologyMap (borelProjection (UnitaryMatrices (m+1)) (UnitComplexVector (m+1))) n ∘
        freeHomologyMap (borelStabilizerMap (G := UnitaryMatrices (m+1)) (projectiveBasisVector (Fin.last m))) n ∘
          freeHomologyMap (monoidClassifyingMap (vectorStabilize m)) n := by
    funext x
    rw [he,freeHomologyMap_comp_apply,freeHomologyMap_comp_apply]
    rfl
  rw [h]
  exact h₁.comp (h₂.comp h₃)

theorem exists_unitaryEuler (m : ℕ) :
    ∃ e : simplicialFreeCohomology (monoidClassifying (UnitaryMatrices (m+1))) (2*m+2),
      (∀ x, e (freeHomologyMap (monoidClassifyingMap (unitaryStabilize m)) (2*m+2) x)=0) ∧ e≠0 := by
  obtain ⟨z,hz⟩ := chainClass_surjective (freeSimplicialComplex (borelFiber (UnitComplexVector (m+1)))) (2*m+1)
    ((sphereTopEquiv m).symm 1)
  obtain ⟨e,h₁,h₂⟩ := exists_borelEuler (G := UnitaryMatrices (m+1)) (F := UnitComplexVector (m+1)) (2*m+1)
    ⟨m,rfl⟩ (fun j hj => sphere_homology_vanishing m j hj) z (sphereTopEquiv m).toLinearMap
    (by
      rw [hz]
      exact (sphereTopEquiv m).apply_symm_apply 1)
    (fun x => by
      rw [hz]
      refine (sphereTopEquiv m).injective ?_
      rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
      rfl)
  refine ⟨e,fun x => h₁ (UnitaryMatrices m) (unitaryStabilize m) (projectiveBasisVector (Fin.last m))
    (unitaryStabilize_fixes m) x,fun he => h₂ he ?_⟩
  have h := ModuleCat.subsingleton_of_isZero (unitary_odd_vanishing m (2*m+1) ⟨m,rfl⟩)
  have : Subsingleton ((freeSimplicialComplex (borelSpace (UnitaryMatrices (m+1))
      (UnitComplexVector (m+1)))).homology (2*m+1)) :=
    ((sphereStabilizer_bijective m (2*m+1)).2.comp (vectorStabilize_bijective m (2*m+1)).2).subsingleton
  exact Subsingleton.elim _ _

end Novikov.PontryaginDef
