module

public import Novikov.UnitaryChernClass
public import Novikov.PontryaginTorusCohomology

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Polynomial
open scoped Simplicial Matrix ComplexConjugate

theorem simplicialClassPullback_identity (S : SSet.{0}) (n : ℕ) (a : simplicialFreeCohomology S n) :
    simplicialClassPullback (𝟙 S) n a=a := by
  refine LinearMap.ext fun x => ?_
  exact (simplicialClassPullback_apply_homology _ _ _ _).trans (congrArg a (freeHomologyMap_id_apply _ _ _))

theorem simplicialEvenPullback_identity (S : SSet.{0}) (x : simplicialEvenCohomologyRing S) :
    simplicialEvenPullback (𝟙 S) x=x := by
  have h : simplicialEvenPullback (𝟙 S)=RingHom.id _ := by
    apply DirectSum.ringHom_ext
    intro n a
    rw [simplicialEvenPullback_of,simplicialClassPullback_identity]
    rfl
  rw [h]
  rfl

theorem circleRoot_pullback_zero {S : SSet.{0}} (g : S ⟶ torusClassifyingSimplicialSet 0) :
    simplicialEvenPullback (g ≫ additiveBarMap (0 : (Fin 0→RealCircle) →+ RealCircle) continuous_const)
      circleChernRingClass=0 := by
  rw [←simplicialEvenPullback_comp,RingHom.comp_apply]
  have h : simplicialEvenPullback (additiveBarMap (0 : (Fin 0→RealCircle) →+ RealCircle) continuous_const)
      circleChernRingClass=0 := by
    unfold circleChernRingClass
    rw [simplicialEvenPullback_of]
    have := torusZero_subsingleton
    have hz := ModuleCat.subsingleton_of_isZero
      (point_homology_vanishing (torusClassifyingSimplicialSet 0) torusZeroVertex 1)
    have : Subsingleton ((freeSimplicialComplex (torusClassifyingSimplicialSet 0)).homology (2*1)) := hz
    refine (congrArg _ (LinearMap.ext fun w => ?_)).trans (map_zero _)
    rw [Subsingleton.elim w 0,map_zero,map_zero]
  rw [h,map_zero]

def circleNegMap : circleBarSet ⟶ circleBarSet :=
  additiveBarMap (-AddMonoidHom.id RealCircle) continuous_neg

def circleGraphMap : circleBarSet ⟶ simplicialProduct circleBarSet circleBarSet where
  app q := TypeCat.ofHom fun p => (p,circleNegMap.app q p)
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Prod.ext rfl ?_
    exact ConcreteCategory.congr_hom (circleNegMap.naturality f) p

theorem circleNeg_root : circleChernRingClass+simplicialEvenPullback circleNegMap circleChernRingClass=0 := by
  have h := congrArg (simplicialEvenPullback circleGraphMap) circleChernRingClass_add
  rw [map_add,←RingHom.comp_apply,←RingHom.comp_apply,←RingHom.comp_apply,simplicialEvenPullback_comp,
    simplicialEvenPullback_comp,simplicialEvenPullback_comp] at h
  have h₁ : circleGraphMap ≫ circleBarFst=𝟙 _ := rfl
  have h₂ : circleGraphMap ≫ circleBarSnd=circleNegMap := rfl
  have h₃ : circleGraphMap ≫ circleBarAddMap=
      (additiveBarMap (0 : RealCircle →+ (Fin 0→RealCircle)) continuous_const :
        circleBarSet ⟶ torusClassifyingSimplicialSet 0) ≫
        additiveBarMap (0 : (Fin 0→RealCircle) →+ RealCircle) continuous_const := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro p
    apply AdditiveBarSimplex.extensionality
    funext k
    apply ContinuousMap.ext
    intro x
    let p' : AdditiveBarSimplex RealCircle q.unop := p
    change p'.vertices k x+ -p'.vertices k x=0
    exact add_neg_cancel _
  rw [h₁,h₂,h₃,circleRoot_pullback_zero,simplicialEvenPullback_identity] at h
  exact h.symm

def torusDoubleHom (r : ℕ) : (Fin r→RealCircle) →+ (Fin (2*r)→RealCircle) where
  toFun t k := if ((complexPlaneCoordinates r).symm k).2=0 then t ((complexPlaneCoordinates r).symm k).1
    else -t ((complexPlaneCoordinates r).symm k).1
  map_zero' := funext fun _ => by
    change (if _ then (0:RealCircle) else -(0:RealCircle))=0
    rw [neg_zero,ite_self]
  map_add' a b := funext fun k => by
    change (if _ then a _+b _ else -(a _+b _))=(if _ then a _ else -a _)+(if _ then b _ else -b _)
    split_ifs
    · rfl
    · exact neg_add _ _

def torusDouble (r : ℕ) : torusClassifyingSimplicialSet r ⟶ torusClassifyingSimplicialSet (2*r) :=
  additiveBarMap (torusDoubleHom r) (continuous_pi fun k => by
    change Continuous fun t : Fin r→RealCircle => if ((complexPlaneCoordinates r).symm k).2=0 then
      t ((complexPlaneCoordinates r).symm k).1 else -t ((complexPlaneCoordinates r).symm k).1
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).neg)

theorem torusDouble_root_zero (r : ℕ) (j : Fin r) :
    simplicialEvenPullback (torusDouble r) (torusChernRingRoot (2*r) (complexPlaneCoordinates r (j,0)))=
      torusChernRingRoot r j := by
  have h : torusDouble r ≫ torusBarProjection (2*r) (complexPlaneCoordinates r (j,0))=torusBarProjection r j := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro p
    apply AdditiveBarSimplex.extensionality
    funext k
    apply ContinuousMap.ext
    intro x
    let p' : AdditiveBarSimplex (Fin r→RealCircle) q.unop := p
    change (if ((complexPlaneCoordinates r).symm (complexPlaneCoordinates r (j,0))).2=0 then
      p'.vertices k x ((complexPlaneCoordinates r).symm (complexPlaneCoordinates r (j,0))).1
      else -p'.vertices k x ((complexPlaneCoordinates r).symm (complexPlaneCoordinates r (j,0))).1)=p'.vertices k x j
    rw [Equiv.symm_apply_apply,ite_eq_left rfl]
  unfold torusChernRingRoot
  rw [←RingHom.comp_apply,simplicialEvenPullback_comp,h]

theorem torusDouble_root_one (r : ℕ) (j : Fin r) :
    torusChernRingRoot r j+
      simplicialEvenPullback (torusDouble r) (torusChernRingRoot (2*r) (complexPlaneCoordinates r (j,1)))=0 := by
  have h : torusDouble r ≫ torusBarProjection (2*r) (complexPlaneCoordinates r (j,1))=
      torusBarProjection r j ≫ circleNegMap := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro p
    apply AdditiveBarSimplex.extensionality
    funext k
    apply ContinuousMap.ext
    intro x
    let p' : AdditiveBarSimplex (Fin r→RealCircle) q.unop := p
    change (if ((complexPlaneCoordinates r).symm (complexPlaneCoordinates r (j,1))).2=0 then
      p'.vertices k x ((complexPlaneCoordinates r).symm (complexPlaneCoordinates r (j,1))).1
      else -p'.vertices k x ((complexPlaneCoordinates r).symm (complexPlaneCoordinates r (j,1))).1)=-p'.vertices k x j
    rw [Equiv.symm_apply_apply,ite_eq_right (by decide : (1 : Fin 2)≠0)]
  have h₁ := congrArg (simplicialEvenPullback (torusBarProjection r j)) circleNeg_root
  rw [map_add,map_zero,←RingHom.comp_apply,simplicialEvenPullback_comp,←h,←simplicialEvenPullback_comp,
    RingHom.comp_apply] at h₁
  exact h₁

theorem IsTorusElementary.ring {m d : ℕ} {L : simplicialFreeCohomology (torusClassifyingSimplicialSet m) (2*d)}
    (h : IsTorusElementary m d L) :
    DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet m)) d L=
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard d,∏ j ∈ s,torusChernRingRoot m j := by
  classical
  have hind (s : (Finset.univ : Finset (Fin m)).powersetCard d) :
      (∑ k : Fin m,if k∈s.val then 1 else 0)=d := by
    rw [Finset.sum_boole,Finset.filter_univ_mem,Nat.cast_id]
    exact (Finset.mem_powersetCard.mp s.property).2
  let ind (s : (Finset.univ : Finset (Fin m)).powersetCard d) : torusMonomialIndex m d :=
    ⟨fun k => if k∈s.val then 1 else 0,hind s⟩
  have hL : L=∑ s : (Finset.univ : Finset (Fin m)).powersetCard d,torusMonomialClass m d (ind s) := by
    refine torusDetecting_ext fun e => ?_
    rw [h e,LinearMap.sum_apply]
    simp only [torusDetecting_eval]
    split_ifs with he
    · have hs : (Finset.univ.filter fun k => e.val k=1)∈(Finset.univ : Finset (Fin m)).powersetCard d := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩
        have h₁ : ∑ k,e.val k=∑ k,if e.val k=1 then 1 else 0 := Finset.sum_congr rfl fun k _ => by
          have := he k
          split_ifs with h₂ <;> omega
        rw [e.property,Finset.sum_boole,Nat.cast_id] at h₁
        exact h₁.symm
      have hi (s : (Finset.univ : Finset (Fin m)).powersetCard d) : (ind s).val=e.val ↔ s=⟨_,hs⟩ := by
        constructor
        · intro h₁
          apply Subtype.ext
          ext k
          have h₂ : (if k∈s.val then 1 else 0)=e.val k := congrFun h₁ k
          rw [Finset.mem_filter,←h₂]
          simp only [Finset.mem_univ,true_and]
          split_ifs with h₃ <;> simp [h₃]
        · intro h₁
          subst h₁
          funext k
          change (if k∈Finset.univ.filter (fun k => e.val k=1) then 1 else 0)=e.val k
          have := he k
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          split_ifs with h₂ <;> omega
      have hf : (∏ i,(e.val i).factorial : ℚ)=1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [Nat.factorial_eq_one.mpr (he i),Nat.cast_one]
      rw [Finset.sum_congr rfl fun s _ => if_congr (hi s) hf rfl,Finset.sum_ite_eq' Finset.univ,
        ite_eq_left (Finset.mem_univ _)]
    · refine (Finset.sum_eq_zero fun s _ => ite_eq_right fun h₁ => he fun k => ?_).symm
      rw [←h₁]
      change (if k∈s.val then 1 else 0)≤1
      split_ifs <;> omega
  rw [hL,map_sum,←Finset.sum_coe_sort ((Finset.univ : Finset (Fin m)).powersetCard d)
    (fun s => ∏ j ∈ s,torusChernRingRoot m j)]
  refine Finset.sum_congr rfl fun s _ => ?_
  change DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet m)) d
    (simplicialFreeCohomologyClass (torusMonomialCochain m d (ind s).val (ind s).property))=_
  rw [←torusMonomialClass_ringProduct]
  change (∏ i,torusChernRingRoot m i^(if i∈s.val then 1 else 0))=_
  simp only [pow_ite,pow_one,pow_zero]
  rw [Finset.prod_ite_mem,Finset.univ_inter]

theorem elementarySymmetric_double {R : Type*} [CommRing R] (r m : ℕ) (x : Fin r → R) (y : Fin (2*r) → R)
    (h₀ : ∀ j, y (complexPlaneCoordinates r (j,0))=x j) (h₁ : ∀ j, y (complexPlaneCoordinates r (j,1))= -x j) :
    ∑ s ∈ (Finset.univ : Finset (Fin (2*r))).powersetCard (2*m),∏ k ∈ s,y k=
      (-1)^m*∑ t ∈ (Finset.univ : Finset (Fin r)).powersetCard m,∏ j ∈ t,(x j)^2 := by
  by_cases hm : m ≤ r
  swap
  · rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ,Fintype.card_fin]; omega),
      Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ,Fintype.card_fin]; omega),
      Finset.sum_empty,Finset.sum_empty,mul_zero]
  have hP : (∏ k : Fin (2*r),(Polynomial.X+Polynomial.C (y k)))=
      expand R 2 (∏ j : Fin r,(Polynomial.X+Polynomial.C (-(x j)^2))) := by
    rw [←(complexPlaneCoordinates r).prod_comp,Fintype.prod_prod_type,map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two,h₀,h₁,map_add,expand_X,expand_C,C_neg,C_neg,C_pow]
    ring
  have h := congrArg (fun p => Polynomial.coeff p ((r-m)*2)) hP
  rw [coeff_expand_mul (by omega : 0<2),
    Finset.prod_X_add_C_coeff _ _ (by rw [Finset.card_univ,Fintype.card_fin]; omega),
    Finset.prod_X_add_C_coeff _ _ (by rw [Finset.card_univ,Fintype.card_fin]; omega),
    Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,
    show 2*r-(r-m)*2=2*m by omega,show r-(r-m)=m by omega] at h
  rw [h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_neg,(Finset.mem_powersetCard.mp ht).2]

def orthogonalStabilize (d : ℕ) : OrthogonalMatrices d →ₜ* OrthogonalMatrices (d+1) :=
  (matrixBlockSum d 1).comp (ContinuousMonoidHom.inl (OrthogonalMatrices d) (OrthogonalMatrices 1))

theorem complexification_stabilize (d : ℕ) :
    (orthogonalComplexificationHom (d+1)).comp (orthogonalStabilize d)=
      (unitaryStabilize d).comp (orthogonalComplexificationHom d) := by
  apply ContinuousMonoidHom.ext
  intro a
  apply Subtype.ext
  ext i j
  change ((matrixBlockSum d 1 (a,1)).val i j : ℂ)=(unitaryStabilize d (orthogonalComplexificationHom d a)).val i j
  rw [unitaryStabilize_val,matrixBlockSum_val]
  by_cases h : i.val < d ∧ j.val < d
  · rw [dite_eq_left h,dite_eq_left h]
    rfl
  rw [dite_eq_right h,dite_eq_right h]
  by_cases h' : d ≤ i.val ∧ d ≤ j.val
  · have hi : i=Fin.last d := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) h'.1)
    have hj : j=Fin.last d := Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) h'.2)
    rw [dite_eq_left h',ite_eq_left ⟨hi,hj⟩]
    change (((1 : Matrix (Fin 1) (Fin 1) ℝ) _ _ : ℝ) : ℂ)=1
    rw [Subsingleton.elim (⟨i.val-d,_⟩ : Fin 1) ⟨j.val-d,by omega⟩,Matrix.one_apply_eq,Complex.ofReal_one]
  · rw [dite_eq_right h',ite_eq_right,Complex.ofReal_zero]
    rintro ⟨rfl,rfl⟩
    exact h' ⟨le_rfl,le_rfl⟩

def planeUnitaryBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => if a=0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else if b=0 then -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*Complex.I) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*Complex.I

theorem planeUnitaryBlock_scalar :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)=1/2 := by
  rw [←Complex.ofReal_mul,←mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem planeUnitaryBlock_unitary : planeUnitaryBlock*planeUnitaryBlockᴴ=1 := by
  have hs := planeUnitaryBlock_scalar
  ext a b
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply,planeUnitaryBlock,Matrix.of_apply,Matrix.one_apply,Complex.star_def]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta,Fin.mk_one,↓reduceIte,one_ne_zero,zero_ne_one,map_neg,map_mul,Complex.conj_ofReal,
      Complex.conj_I]
  · linear_combination 2*hs
  · ring
  · ring
  · linear_combination 2*hs-2*((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*(((Real.sqrt 2)⁻¹ : ℝ) : ℂ))*Complex.I_sq

theorem planeUnitaryBlock_rotation (z : ℂ) :
    (Matrix.of fun a b : Fin 2 => (realPlaneEntry z a.val b.val : ℂ))*planeUnitaryBlock=
      planeUnitaryBlock*Matrix.diagonal (fun a : Fin 2 => if a=0 then z else conj z) := by
  have h₁ : z=(z.re : ℂ)+(z.im : ℂ)*Complex.I := (Complex.re_add_im z).symm
  have h₂ : conj z=(z.re : ℂ)-(z.im : ℂ)*Complex.I := by
    conv_lhs => rw [h₁]
    rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
    ring
  ext a b
  rw [Matrix.mul_diagonal,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [planeUnitaryBlock,Matrix.of_apply,realPlaneEntry]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.val_zero,Fin.val_one,↓reduceIte,one_ne_zero,zero_ne_one,
      Complex.ofReal_neg]
  · linear_combination (-((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))*h₁
  · linear_combination (-((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))*h₂
  · linear_combination ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*Complex.I)*h₁+
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*(z.im : ℂ))*Complex.I_sq
  · linear_combination (-(((((Real.sqrt 2)⁻¹ : ℝ) : ℂ))*Complex.I))*h₂+
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*(z.im : ℂ))*Complex.I_sq

def planeCoordinateSplit (r : ℕ) : Fin (2*r) ≃ Fin 2 × Fin r :=
  (complexPlaneCoordinates r).symm.trans (Equiv.prodComm _ _)

def planeUnitaryMatrix (r : ℕ) : UnitaryMatrices (2*r) :=
  ⟨(Matrix.blockDiagonal fun _ : Fin r => planeUnitaryBlock).submatrix (planeCoordinateSplit r)
    (planeCoordinateSplit r),by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul]
    have h : (fun _ : Fin r => planeUnitaryBlock*planeUnitaryBlockᴴ)=1 :=
      funext fun _ => planeUnitaryBlock_unitary
    rw [h,Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]⟩

theorem torus_rotation_conjugation (r : ℕ) (t : Fin r→RealCircle) :
    orthogonalComplexificationHom (2*r) (unitaryRealificationHom r (torusUnitaryDiagonal r t))=
      unitaryConjugation (planeUnitaryMatrix r) (torusUnitaryDiagonal (2*r) (torusDoubleHom r t)) := by
  let z (j : Fin r) : ℂ := (realCircleHomeomorph (t j) : ℂ)
  let E := planeCoordinateSplit r
  let R (j : Fin r) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => (realPlaneEntry (z j) a.val b.val : ℂ)
  let D (j : Fin r) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun a => if a=0 then z j else conj (z j)
  have hE (p : Fin (2*r)) : p.val=(E p).1.val+2*(E p).2.val := by
    have h : complexPlaneCoordinates r ((E p).2,(E p).1)=p := (complexPlaneCoordinates r).apply_symm_apply p
    exact (congrArg Fin.val h).symm
  have hcases (p : Fin (2*r)) : p.val/2=(E p).2.val ∧ p.val%2=(E p).1.val := by
    have h₁ := hE p
    have h₂ := (E p).1.isLt
    omega
  have hR : (orthogonalComplexificationHom (2*r)
      (unitaryRealificationHom r (torusUnitaryDiagonal r t))).val=(Matrix.blockDiagonal R).submatrix E E := by
    ext p q
    change (((unitaryRealificationMatrix r (torusUnitaryDiagonal r t)).val p q : ℝ) : ℂ)=
      Matrix.blockDiagonal R (E p) (E q)
    rw [unitaryRealificationMatrix_val,Matrix.blockDiagonal_apply,(hcases p).2,(hcases q).2]
    have h : (torusUnitaryDiagonal r t).val ⟨p.val/2,by omega⟩ ⟨q.val/2,by omega⟩=
        if (E p).2=(E q).2 then z (E p).2 else 0 := by
      have hp : (⟨p.val/2,by omega⟩ : Fin r)=(E p).2 := Fin.ext (hcases p).1
      have hq : (⟨q.val/2,by omega⟩ : Fin r)=(E q).2 := Fin.ext (hcases q).1
      rw [hp,hq]
      exact Matrix.diagonal_apply _ _ _
    rw [h]
    split_ifs with h₁
    · rfl
    · simp [realPlaneEntry]
  have hD : (torusUnitaryDiagonal (2*r) (torusDoubleHom r t)).val=(Matrix.blockDiagonal D).submatrix E E := by
    ext p q
    change Matrix.diagonal (fun k => (realCircleHomeomorph (torusDoubleHom r t k) : ℂ)) p q=
      Matrix.blockDiagonal D (E p) (E q)
    rw [Matrix.blockDiagonal_apply]
    have hd : (realCircleHomeomorph (torusDoubleHom r t p) : ℂ)=
        if (E p).1=0 then z (E p).2 else conj (z (E p).2) := by
      change (realCircleHomeomorph (if (E p).1=0 then t (E p).2 else -t (E p).2) : ℂ)=_
      split_ifs with h
      · rfl
      · have h₁ : realCircleHomeomorph (-t (E p).2)=(realCircleHomeomorph (t (E p).2))⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [←realCircleHomeomorph_add,neg_add_cancel,realCircleHomeomorph_zero]
        rw [h₁,Circle.coe_inv_eq_conj]
    by_cases hpq : p=q
    · subst hpq
      rw [Matrix.diagonal_apply_eq,ite_eq_left rfl,hd]
      change _=Matrix.diagonal (fun a : Fin 2 => if a=0 then z (E p).2 else conj (z (E p).2)) (E p).1 (E p).1
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hpq]
      split_ifs with h₁
      · refine (Matrix.diagonal_apply_ne _ fun h₂ => hpq ?_).symm
        exact E.injective (Prod.ext h₂ h₁)
      · rfl
  have hRD (j : Fin r) : R j=planeUnitaryBlock*D j*planeUnitaryBlockᴴ := by
    have h := congrArg (fun M => M*planeUnitaryBlockᴴ) (planeUnitaryBlock_rotation (z j))
    simp only [Matrix.mul_assoc] at h
    rw [planeUnitaryBlock_unitary,Matrix.mul_one] at h
    rw [Matrix.mul_assoc]
    exact h
  apply Subtype.ext
  change _=(planeUnitaryMatrix r).val*(torusUnitaryDiagonal (2*r) (torusDoubleHom r t)).val*
    star (planeUnitaryMatrix r).val
  rw [hR,hD,Matrix.star_eq_conjTranspose]
  change _=(Matrix.blockDiagonal fun _ : Fin r => planeUnitaryBlock).submatrix E E*
    (Matrix.blockDiagonal D).submatrix E E*
      ((Matrix.blockDiagonal fun _ : Fin r => planeUnitaryBlock).submatrix E E)ᴴ
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul,funext hRD]

def torusRotationClassifying (r : ℕ) : torusClassifyingSimplicialSet r ⟶ monoidClassifying (OrthogonalMatrices (2*r)) :=
  torusDiagonalClassifying r ≫ monoidClassifyingMap (unitaryRealificationHom r)

theorem torusRotationClassifying_complexification (r : ℕ) :
    torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalComplexificationHom (2*r))=
      torusDouble r ≫ torusDiagonalClassifying (2*r) ≫
        monoidClassifyingMap (unitaryConjugation (planeUnitaryMatrix r)) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro x
  let p' : AdditiveBarSimplex (Fin r→RealCircle) q.unop := p
  change orthogonalComplexificationHom (2*r) (unitaryRealificationHom r
      (torusUnitaryDiagonal r (p'.vertices j x-p'.vertices i x)))=
    unitaryConjugation (planeUnitaryMatrix r) (torusUnitaryDiagonal (2*r)
      (torusDoubleHom r (p'.vertices j x)-torusDoubleHom r (p'.vertices i x)))
  rw [←map_sub]
  exact torus_rotation_conjugation r _

theorem torusRotationClassifying_homology (r n : ℕ)
    (x : (freeSimplicialComplex (torusClassifyingSimplicialSet r)).homology n) :
    freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom (2*r))) n
        (freeHomologyMap (torusRotationClassifying r) n x)=
      freeHomologyMap (torusDiagonalClassifying (2*r)) n (freeHomologyMap (torusDouble r) n x) := by
  have h₁ := (freeHomologyMap_comp_apply (torusRotationClassifying r)
    (monoidClassifyingMap (orthogonalComplexificationHom (2*r))) n x).symm
  refine h₁.trans ((congrArg (fun t => freeHomologyMap t n x) (torusRotationClassifying_complexification r)).trans ?_)
  refine (freeHomologyMap_comp_apply _ _ n x).trans ((freeHomologyMap_comp_apply _ _ n _).trans ?_)
  have h₂ := LinearMap.congr_fun (unitaryConjugation_homology (ContinuousMonoidHom.id (UnitaryMatrices (2*r)))
    (planeUnitaryMatrix r) n) (freeHomologyMap (torusDiagonalClassifying (2*r)) n
      (freeHomologyMap (torusDouble r) n x))
  exact h₂.symm.trans ((congrArg (fun t => freeHomologyMap t n (freeHomologyMap (torusDiagonalClassifying (2*r)) n
    (freeHomologyMap (torusDouble r) n x))) monoidClassifyingMap_id).trans (freeHomologyMap_id_apply _ _ _))

theorem exists_orthogonalPontryagin (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : ∀ d, simplicialFreeCohomology (monoidClassifying (OrthogonalMatrices d)) (2*(2*m)),
      (∀ d x, q (d+1) (freeHomologyMap (monoidClassifyingMap (orthogonalStabilize d)) (2*(2*m)) x)=q d x) ∧
      ∀ r, DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) (2*m)
          (simplicialClassPullback (torusRotationClassifying r) (2*(2*m)) (q (2*r)))=
        ∑ t ∈ (Finset.univ : Finset (Fin r)).powersetCard m,∏ j ∈ t,(torusChernRingRoot r j)^2 := by
  obtain ⟨c,hc,ht⟩ := exists_unitaryChern (2*m) (by omega)
  refine ⟨fun d => (-1:ℚ)^m • (c d ∘ₗ freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) (2*(2*m))),
    fun d x => ?_,fun r => ?_⟩
  · change (-1:ℚ)^m * c (d+1) (freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom (d+1))) (2*(2*m))
        (freeHomologyMap (monoidClassifyingMap (orthogonalStabilize d)) (2*(2*m)) x))=
      (-1:ℚ)^m * c d (freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) (2*(2*m)) x)
    refine congrArg _ ?_
    have e : freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom (d+1))) (2*(2*m))
          (freeHomologyMap (monoidClassifyingMap (orthogonalStabilize d)) (2*(2*m)) x)=
        freeHomologyMap (monoidClassifyingMap (unitaryStabilize d)) (2*(2*m))
          (freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) (2*(2*m)) x) := by
      rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,complexification_stabilize,monoidClassifyingMap_comp,
        freeHomologyMap_comp_apply]
    rw [e,←hc d]
    refine Eq.trans ?_ (simplicialClassPullback_apply_homology _ _ _ _).symm
    exact congrArg (fun f => c (d+1) (freeHomologyMap f (2*(2*m))
      (freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) (2*(2*m)) x)))
      (unitaryBundleClassifying_stabilize_eq d).symm
  · have h₁ : simplicialClassPullback (torusRotationClassifying r) (2*(2*m))
          ((-1:ℚ)^m • (c (2*r) ∘ₗ freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom (2*r))) (2*(2*m))))=
        (-1:ℚ)^m • simplicialClassPullback (torusDouble r) (2*(2*m))
          (simplicialClassPullback (torusDiagonalClassifying (2*r)) (2*(2*m)) (c (2*r))) := by
      refine LinearMap.ext fun x => ?_
      refine (simplicialClassPullback_apply_homology _ _ _ _).trans ?_
      change (-1:ℚ)^m * c (2*r) (freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom (2*r))) (2*(2*m))
          (freeHomologyMap (torusRotationClassifying r) (2*(2*m)) x))=
        (-1:ℚ)^m * simplicialClassPullback (torusDouble r) (2*(2*m))
          (simplicialClassPullback (torusDiagonalClassifying (2*r)) (2*(2*m)) (c (2*r))) x
      refine congrArg _ ?_
      rw [torusRotationClassifying_homology,simplicialClassPullback_apply_homology,
        simplicialClassPullback_apply_homology]
      rfl
    have h₂ : DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) (2*m)
        (simplicialClassPullback (torusDouble r) (2*(2*m))
          (simplicialClassPullback (torusDiagonalClassifying (2*r)) (2*(2*m)) (c (2*r))))=
        ∑ s ∈ (Finset.univ : Finset (Fin (2*r))).powersetCard (2*m),
          ∏ k ∈ s,simplicialEvenPullback (torusDouble r) (torusChernRingRoot (2*r) k) := by
      rw [←simplicialEvenPullback_of,(ht (2*r)).ring,map_sum]
      exact Finset.sum_congr rfl fun s _ => map_prod _ _ _
    rw [h₁]
    let : CommRing (simplicialEvenCohomologyRing (torusClassifyingSimplicialSet r)) :=
      { (inferInstance : CommSemiring (simplicialEvenCohomologyRing (torusClassifyingSimplicialSet r))),
        (inferInstance : AddCommGroup (simplicialEvenCohomologyRing (torusClassifyingSimplicialSet r))) with }
    have h₃ := elementarySymmetric_double r m (torusChernRingRoot r)
      (fun k => simplicialEvenPullback (torusDouble r) (torusChernRingRoot (2*r) k))
      (torusDouble_root_zero r) (fun j => eq_neg_of_add_eq_zero_right (torusDouble_root_one r j))
    have h₄ := h₂.trans h₃
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow,one_smul,h₄,h.neg_one_pow,one_mul]
    · rw [h.neg_one_pow,neg_one_smul]
      rw [h.neg_one_pow,neg_one_mul] at h₄
      exact (map_neg _ _).trans (neg_eq_iff_eq_neg.mpr h₄)

end Novikov.PontryaginDef
