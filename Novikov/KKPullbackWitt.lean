module

public import Novikov.KKPullback
public import Novikov.KKSplitWitt

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix TensorProduct

namespace Novikov.KK

open LTheory LTheory.SplitWitt HermitianFormData

variable {A B D : Type*}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
  (f : A →⋆ₙₐ[ℂ] D) (g : B →⋆ₙₐ[ℂ] D)

local notation "P" => pullbackAlgebra f g
local notation "F" => unitizationStarMap f
local notation "G" => unitizationStarMap g
local notation "p₁" => unitizationStarMap (pullbackFst f g)
local notation "p₂" => unitizationStarMap (pullbackSnd f g)

def glueEntry (a : Unitization ℂ A) (b : Unitization ℂ B) (h : F a=G b) :
    Unitization ℂ P :=
  ⟨a.fst,⟨(a.snd,b.snd),by
    change f a.snd=g b.snd
    exact ((unitizationMap_snd f a).symm.trans (congrArg (fun x : Unitization ℂ D=>x.snd) h)).trans
      (unitizationMap_snd g b)⟩⟩

omit [StarModule ℂ B] in
@[simp] theorem glueEntry_fst (a : Unitization ℂ A) (b : Unitization ℂ B) (h : F a=G b) :
    p₁ (glueEntry f g a b h)=a := by
  apply Unitization.ext
  · exact unitizationMap_fst (pullbackFst f g) _
  · exact unitizationMap_snd _ _

omit [StarModule ℂ A] in
@[simp] theorem glueEntry_snd (a : Unitization ℂ A) (b : Unitization ℂ B) (h : F a=G b) :
    p₂ (glueEntry f g a b h)=b := by
  apply Unitization.ext
  · exact (unitizationMap_fst (pullbackSnd f g) _).trans
      (((unitizationMap_fst f a).symm.trans (congrArg (fun x : Unitization ℂ D=>x.fst) h)).trans (unitizationMap_fst g b))
  · exact unitizationMap_snd _ _

omit [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D] in
theorem glue_joint_injective (a b : Unitization ℂ P) (h₁ : p₁ a=p₁ b) (h₂ : p₂ a=p₂ b) :
    a=b := by
  apply Unitization.ext
  · exact ((unitizationMap_fst _ a).symm.trans (congrArg (fun x : Unitization ℂ A=>x.fst) h₁)).trans (unitizationMap_fst _ b)
  · apply Subtype.ext
    apply Prod.ext
    · exact ((unitizationMap_snd _ a).symm.trans (congrArg (fun x : Unitization ℂ A=>x.snd) h₁)).trans (unitizationMap_snd _ b)
    · exact ((unitizationMap_snd _ a).symm.trans (congrArg (fun x : Unitization ℂ B=>x.snd) h₂)).trans (unitizationMap_snd _ b)

variable {ι : Type*} [Fintype ι]

def glueMatrix (a : Matrix ι ι (Unitization ℂ A)) (b : Matrix ι ι (Unitization ℂ B))
    (h : a.map F=b.map G) : Matrix ι ι (Unitization ℂ P) :=
  fun i j=>glueEntry f g (a i j) (b i j) (congrFun (congrFun h i) j)

omit [Fintype ι] [StarModule ℂ B] in
theorem glueMatrix_fst (a : Matrix ι ι (Unitization ℂ A)) (b : Matrix ι ι (Unitization ℂ B))
    (h : a.map F=b.map G) : (glueMatrix f g a b h).map p₁=a := by
  apply Matrix.ext
  intro i j
  exact glueEntry_fst f g (a i j) (b i j) (congrFun (congrFun h i) j)

omit [Fintype ι] [StarModule ℂ A] in
theorem glueMatrix_snd (a : Matrix ι ι (Unitization ℂ A)) (b : Matrix ι ι (Unitization ℂ B))
    (h : a.map F=b.map G) : (glueMatrix f g a b h).map p₂=b := by
  apply Matrix.ext
  intro i j
  exact glueEntry_snd f g (a i j) (b i j) (congrFun (congrFun h i) j)

omit [Fintype ι] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D] in
theorem glueMatrix_joint_injective (a b : Matrix ι ι (Unitization ℂ P))
    (h₁ : a.map p₁=b.map p₁) (h₂ : a.map p₂=b.map p₂) : a=b := by
  apply Matrix.ext
  intro i j
  exact glue_joint_injective f g _ _ (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j)

def glueForm (a : HermitianFormData (Unitization ℂ A) ι)
    (b : HermitianFormData (Unitization ℂ B) ι) (h : a.map F=b.map G) :
    HermitianFormData (Unitization ℂ P) ι := by
  let p := glueMatrix f g a.projection b.projection (congrArg HermitianFormData.projection h)
  let m := glueMatrix f g a.gram b.gram (congrArg HermitianFormData.gram h)
  let v := glueMatrix f g a.inverse b.inverse (congrArg HermitianFormData.inverse h)
  have hp₁ : p.map p₁=a.projection := glueMatrix_fst _ _ _ _ _
  have hm₁ : m.map p₁=a.gram := glueMatrix_fst _ _ _ _ _
  have hv₁ : v.map p₁=a.inverse := glueMatrix_fst _ _ _ _ _
  have hp₂ : p.map p₂=b.projection := glueMatrix_snd _ _ _ _ _
  have hm₂ : m.map p₂=b.gram := glueMatrix_snd _ _ _ _ _
  have hv₂ : v.map p₂=b.inverse := glueMatrix_snd _ _ _ _ _
  refine ⟨p,m,v,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply glueMatrix_joint_injective f g
    · simp only [Matrix.map_mul,HermitianFormData.map_conjTranspose,hp₁,hm₁,hv₁,
        a.projection_sq,a.gram_corner,a.gram_selfAdjoint,a.inverse_corner,a.inverse_gram,a.gram_inverse]
    · simp only [Matrix.map_mul,HermitianFormData.map_conjTranspose,hp₂,hm₂,hv₂,
        b.projection_sq,b.gram_corner,b.gram_selfAdjoint,b.inverse_corner,b.inverse_gram,b.gram_inverse]

theorem glueForm_fst (a : HermitianFormData (Unitization ℂ A) ι)
    (b : HermitianFormData (Unitization ℂ B) ι) (h : a.map F=b.map G) :
    (glueForm f g a b h).map p₁=a := by
  apply HermitianFormData.ext'
  · exact glueMatrix_fst f g _ _ (congrArg HermitianFormData.projection h)
  · exact glueMatrix_fst f g _ _ (congrArg HermitianFormData.gram h)
  · exact glueMatrix_fst f g _ _ (congrArg HermitianFormData.inverse h)

theorem glueForm_snd (a : HermitianFormData (Unitization ℂ A) ι)
    (b : HermitianFormData (Unitization ℂ B) ι) (h : a.map F=b.map G) :
    (glueForm f g a b h).map p₂=b := by
  apply HermitianFormData.ext'
  · exact glueMatrix_snd f g _ _ (congrArg HermitianFormData.projection h)
  · exact glueMatrix_snd f g _ _ (congrArg HermitianFormData.gram h)
  · exact glueMatrix_snd f g _ _ (congrArg HermitianFormData.inverse h)

variable {κ : Type*} [Fintype κ]

theorem relative_pullback_lift (hg : Function.Surjective g)
    (a : HermitianFormData (Unitization ℂ A) ι) (z : HermitianFormData ℂ κ)
    (h : (z.map (scalarSection D)).Isometry (a.map F)) :
    ∃ w : Witt (Unitization ℂ P), Witt.map p₁ w=Witt.ofData a := by
  let U := swapIsometryMatrix h
  have hU : U*U=1 := swapIsometryMatrix_sq h
  have hg' : Function.Surjective G := Unitization.starMap_surjective hg
  let X : Matrix (κ⊕ι) (κ⊕ι) (Unitization ℂ B) := fun i j=>Classical.choose (hg' (U i j))
  have hX : X.map G=U := by
    apply Matrix.ext
    intro i j
    exact Classical.choose_spec (hg' (U i j))
  let a₂ := ((HermitianFormData.zeroForm (R:=Unitization ℂ A) κ).orthogonalSum a).orthogonalSum
    (HermitianFormData.zeroForm (R:=Unitization ℂ A) (κ⊕ι))
  let b₁ := ((z.map (scalarSection B)).orthogonalSum (HermitianFormData.zeroForm (R:=Unitization ℂ B) ι)).orthogonalSum
    (HermitianFormData.zeroForm (R:=Unitization ℂ B) (κ⊕ι))
  let b₂ := transportData b₁ (doubledLiftMatrix X) (doubledLiftInverse X)
    (doubledLift_mul X) (doubledLift_inverse_mul X)
  have hG : G 1=1 := map_one (Unitization.starMap g)
  have hfit : b₂.map G=a₂.map F := by
    have hU' : X.map G*X.map G=1 := by rw [hX,hU]
    dsimp only [a₂,b₂,b₁]
    rw [map_transportData G hG]
    simp only [HermitianFormData.map_orthogonalSum,map_zeroData,data_map_comp,map_scalarSection]
    have he := map_doubledLiftMatrix G hG X hU'
    have he' := map_doubledLiftInverse G hG X hU'
    rw [hX] at he he'
    simp only [he,he']
    exact (transport_doubled _ U hU).trans
      (congrArg (fun q=>q.orthogonalSum (HermitianFormData.zeroForm (R:=Unitization ℂ D) (κ⊕ι))) (transport_swap h))
  refine ⟨Witt.ofData (glueForm f g a₂ b₂ hfit.symm),?_⟩
  rw [Witt.map_ofData,glueForm_fst]
  simp only [a₂,Witt.ofData_sum,Witt.ofData_zeroForm,zero_add,add_zero]

theorem integral_pullback_double_lift (hg : Function.Surjective g)
    (b : HermitianForm (Unitization ℂ A)) (hb : Witt.map F (Witt.of b)=0) :
    ∃ w : Witt (Unitization ℂ P), Witt.map p₁ w=Witt.of b+Witt.of b := by
  let _ : Algebra ℝ (Unitization ℂ A) := Algebra.compHom _ (algebraMap ℝ ℂ)
  let _ : Algebra ℝ (Unitization ℂ D) := Algebra.compHom _ (algebraMap ℝ ℂ)
  let _ : StarModule ℝ (Unitization ℂ A) := ⟨fun r a=>by
    change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
    rw [star_smul,algebraMap_star_comm]⟩
  let _ : StarModule ℝ (Unitization ℂ D) := ⟨fun r a=>by
    change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
    rw [star_smul,algebraMap_star_comm]⟩
  classical
  let fU := F
  have hfU : fU 1=1 := map_one (Unitization.starMap f)
  rw [Witt.map_of] at hb
  obtain ⟨H,K,⟨iso⟩⟩ := Witt.exists_hyperbolic_stabilization (b.map fU) hb
  let r := 1-H.projection
  have hr : r*r=r := idempotent_complement H.projection H.projection_sq
  let q := fromBlocks K.projection 0 0 r
  have hq : q*q=q := by simp [q,fromBlocks_multiply,K.projection_sq,hr]
  let c := b.data.orthogonalSum (HermitianFormData.hyperbolic (1 : Matrix (Fin H.size) (Fin H.size) (Unitization ℂ A)) (one_mul _))
  have hmap : c.map fU=(b.map fU).data.orthogonalSum
      (HermitianFormData.hyperbolic (1 : Matrix (Fin H.size) (Fin H.size) (Unitization ℂ D)) (one_mul _)) := by
    simp [c,HermitianFormData.map_orthogonalSum,HermitianFormData.map_hyperbolic,
      Matrix.map_one _ (map_zero fU) hfU,HermitianForm.map]
    rfl
  let hc : (c.map fU).Isometry (HermitianFormData.hyperbolic q hq) := by
    rw [hmap]
    have h₁ := (HermitianFormData.Isometry.refl ((b.map fU).data)).orthogonalSum
      ((hyperbolicComplementIso H.projection H.projection_sq).symm)
    have h₂ := (HermitianFormData.sumAssoc (b.map fU).data H.data (HermitianFormData.hyperbolic r hr)).symm
    have h₃ := iso.orthogonalSum (HermitianFormData.Isometry.refl (HermitianFormData.hyperbolic r hr))
    exact h₁.trans (h₂.trans (h₃.trans (HermitianFormData.hyperbolicSum K.projection r K.projection_sq hr)))
  let c₂ := c.orthogonalSum c
  let hc₂ : (c₂.map fU).Isometry
      (HermitianFormData.hyperbolic (c.map fU).projection (c.map fU).projection_sq) := by
    rw [HermitianFormData.map_orthogonalSum]
    exact (hc.orthogonalSum hc).trans ((doubleHyperbolicIso q hq).trans
      (hyperbolicProjectionIso _ _ hc.symm))
  let p := c.projection
  have hp : p*p=p := c.projection_sq
  let t := c₂.orthogonalSum (HermitianFormData.hyperbolic (1-p) (idempotent_complement p hp))
  let z := HermitianFormData.hyperbolic (1 : Matrix (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size))
    (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) ℂ) (one_mul _)
  have ht : (t.map fU).Isometry (z.map (scalarSection D)) := by
    have he : (1-p).map fU=1-(c.map fU).projection := by
      simp [p,Matrix.map_sub,Matrix.map_one _ (map_zero fU) hfU,HermitianFormData.map,map_sub]
    have hz : (1 : Matrix (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) ℂ).map (scalarSection D)=1 :=
      Matrix.map_one _ (map_zero _) (rfl)
    have he' : (HermitianFormData.hyperbolic (1-p) (idempotent_complement p hp)).map fU=
        HermitianFormData.hyperbolic (1-(c.map fU).projection)
          (idempotent_complement (c.map fU).projection (c.map fU).projection_sq) := by
      simp only [HermitianFormData.map_hyperbolic]
      apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,he]
    have hz' : z.map (scalarSection D)=
        HermitianFormData.hyperbolic (1 : Matrix _ _ (Unitization ℂ D)) (one_mul _) := by
      dsimp only [z]
      simp only [HermitianFormData.map_hyperbolic]
      apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,hz]
    simp only [t,HermitianFormData.map_orthogonalSum,he',hz']
    exact (hc₂.orthogonalSum (HermitianFormData.Isometry.refl _)).trans
      (hyperbolicComplementIso (c.map fU).projection (c.map fU).projection_sq)
  obtain ⟨w,hw⟩ := relative_pullback_lift f g hg t z ht.symm
  refine ⟨w,hw.trans ?_⟩
  simp [t,c₂,c,Witt.ofData_sum,Witt.ofData_hyperbolic,Witt.ofData_fin]


theorem rational_pullback_lift (hg : Function.Surjective g)
    (x : RationalWitt (Unitization ℂ A)) (hx : RationalWitt.map F x=0) :
    ∃ w : RationalWitt (Unitization ℂ P), RationalWitt.map p₁ w=x := by
  let fU := (Witt.map F).toIntLinearMap
  let _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have he : Function.Exact (fU.ker.subtype.lTensor ℚ) (fU.lTensor ℚ) :=
    Module.Flat.lTensor_exact ℚ (LinearMap.exact_subtype_ker_map fU)
  have hh : (fU.lTensor ℚ) x=0 := hx
  obtain ⟨z,hz⟩ := (he x).mp hh
  rw [← hz]
  clear hx hh hz x
  induction z using TensorProduct.inductionOn with
  | tmul q w =>
    let _ : Algebra ℝ (Unitization ℂ A) := Algebra.compHom _ (algebraMap ℝ ℂ)
    let _ : StarModule ℝ (Unitization ℂ A) := ⟨fun r a=>by
      change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
      rw [star_smul,algebraMap_star_comm]⟩
    obtain ⟨b,hb⟩ := Witt.exists_form w.val
    have hw : Witt.map F (Witt.of b)=0 := by rw [hb]; exact w.property
    obtain ⟨u,hu⟩ := integral_pullback_double_lift f g hg b hw
    refine ⟨(q/2) ⊗ₜ[ℤ] u,?_⟩
    change RationalWitt.map p₁ ((q/2) ⊗ₜ[ℤ] u)=q ⊗ₜ[ℤ] w.val
    rw [RationalWitt.map_tmul,hu,hb,TensorProduct.tmul_add,← TensorProduct.add_tmul]
    congr 1
    ring
  | add z w hz hw =>
    obtain ⟨u,hu⟩ := hz
    obtain ⟨v,hv⟩ := hw
    refine ⟨u+v,?_⟩
    rw [map_add,map_add,hu,hv]

theorem reduced_pullback_lift (hg : Function.Surjective g)
    (x : ReducedRationalWitt A) (hx : reducedRationalWittMap f x=0) :
    ∃ w : ReducedRationalWitt P, reducedRationalWittMap (pullbackFst f g) w=x := by
  obtain ⟨w,hw⟩ := rational_pullback_lift f g hg x.val (congrArg Subtype.val hx)
  have haug : RationalWitt.map (augmentation P) w=0 := by
    rw [← augmentation_unitizationStarMap (pullbackFst f g),RationalWitt.map_comp,LinearMap.comp_apply,hw]
    exact x.property
  exact ⟨⟨w,haug⟩,Subtype.ext hw⟩

theorem reduced_pullback_exact (hg : Function.Surjective g) [Subsingleton (ReducedRationalWitt B)]
    (x : ReducedRationalWitt A) : reducedRationalWittMap f x=0 ↔
    ∃ w : ReducedRationalWitt P, reducedRationalWittMap (pullbackFst f g) w=x := by
  constructor
  · exact reduced_pullback_lift f g hg x
  · rintro ⟨w,rfl⟩
    have h : f.comp (pullbackFst f g)=g.comp (pullbackSnd f g) := by
      apply NonUnitalStarAlgHom.ext
      intro a
      exact a.property
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,h,reducedRationalWittMap_comp,AddMonoidHom.comp_apply]
    rw [Subsingleton.elim (reducedRationalWittMap (pullbackSnd f g) w) 0,map_zero]

end Novikov.KK
