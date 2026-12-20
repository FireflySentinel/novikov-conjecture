module

public import Novikov.LTheoryBasic
public import Novikov.DoubledLift
public import Novikov.NonUnitalKernel
public import Novikov.WittStableContinuity

@[expose] public section

noncomputable section

open scoped Matrix TensorProduct Classical unitInterval
open Matrix

namespace Novikov.LTheory

section Quotient

variable {B C : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

def scalarStar (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] :
    ℂ →⋆ₙ+* B := NonUnitalStarRingHom.ofClass (StarAlgHom.ofId ℂ B)

def kernelAlgebra (f : B →⋆ₐ[ℂ] C) : NonUnitalStarSubalgebra ℂ B where
  carrier := {b | f b=0}
  zero_mem' := map_zero _
  add_mem' := by intro a b ha hb; change f (a+b)=0; rw [map_add,ha,hb,add_zero]
  mul_mem' := by intro a b ha hb; change f (a*b)=0; rw [map_mul,ha,hb,mul_zero]
  smul_mem' := by intro r b hb; change f (r • b)=0; rw [map_smul,hb,smul_zero]
  star_mem' := by intro b hb; change f (star b)=0; rw [map_star,hb,star_zero]

def kernelUnitizationMap (f : B →⋆ₐ[ℂ] C) : Unitization ℂ (kernelAlgebra f) →⋆ₙ+* B :=
  NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarSubalgebraClass.subtype (kernelAlgebra f)))

omit [StarModule ℂ C] in
theorem kernelUnitization_apply (f : B →⋆ₐ[ℂ] C) (b : Unitization ℂ (kernelAlgebra f)) :
    kernelUnitizationMap f b = algebraMap ℂ B b.fst + (b.snd : B) := rfl

theorem kernelUnitization_comp (f : B →⋆ₐ[ℂ] C) :
    (NonUnitalStarRingHom.ofClass f).comp (kernelUnitizationMap f)=
      (scalarStar C).comp (augmentation (kernelAlgebra f)) := by
  ext b
  have hb : f (b.snd : B)=0 := b.snd.property
  change f (kernelUnitizationMap f b)=algebraMap ℂ C b.fst
  rw [kernelUnitization_apply,map_add,AlgHomClass.commutes,hb,add_zero]

theorem kernelUnitization_injective [Nontrivial C] (f : B →⋆ₐ[ℂ] C) :
    Function.Injective (kernelUnitizationMap f) := by
  intro a b h
  have ht := DFunLike.congr_fun (kernelUnitization_comp f) a
  have hu := DFunLike.congr_fun (kernelUnitization_comp f) b
  have hab : a.fst=b.fst := (FaithfulSMul.algebraMap_injective ℂ C) (ht.symm.trans ((congrArg f h).trans hu))
  rw [kernelUnitization_apply,kernelUnitization_apply,hab] at h
  exact Unitization.ext hab (Subtype.ext (add_left_cancel h))

def liftKernelEntry (f : B →⋆ₐ[ℂ] C) (b : B) (z : ℂ)
    (hz : f b=algebraMap ℂ C z) : Unitization ℂ (kernelAlgebra f) :=
  ⟨z,⟨b-algebraMap ℂ B z,by
    change f (b-algebraMap ℂ B z)=0
    rw [map_sub,AlgHomClass.commutes,hz,sub_self]⟩⟩

omit [StarModule ℂ C] in
@[simp] theorem liftKernelEntry_map (f : B →⋆ₐ[ℂ] C) (b : B) (z : ℂ)
    (hz : f b=algebraMap ℂ C z) : kernelUnitizationMap f (liftKernelEntry f b z hz)=b := by
  rw [kernelUnitization_apply]
  change algebraMap ℂ B z+(b-algebraMap ℂ B z)=b
  abel

omit [StarModule ℂ B] [StarModule ℂ C] in
@[simp] theorem liftKernelEntry_augmentation (f : B →⋆ₐ[ℂ] C) (b : B) (z : ℂ)
    (hz : f b=algebraMap ℂ C z) : augmentation (kernelAlgebra f) (liftKernelEntry f b z hz)=z := rfl

variable {ι : Type*} [Fintype ι]

def liftKernelMatrix (f : B →⋆ₐ[ℂ] C) (b : Matrix ι ι B) (z : Matrix ι ι ℂ)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C)) :
    Matrix ι ι (Unitization ℂ (kernelAlgebra f)) :=
  fun i j => liftKernelEntry f (b i j) (z i j) (congrFun (congrFun hz i) j)

omit [Fintype ι] in
@[simp] theorem liftKernelMatrix_map (f : B →⋆ₐ[ℂ] C) (b : Matrix ι ι B) (z : Matrix ι ι ℂ)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C)) :
    (liftKernelMatrix f b z hz).map (kernelUnitizationMap f)=b := by
  ext i j
  exact liftKernelEntry_map _ _ _ _

omit [StarModule ℂ B] [Fintype ι] in
@[simp] theorem liftKernelMatrix_aug (f : B →⋆ₐ[ℂ] C) (b : Matrix ι ι B) (z : Matrix ι ι ℂ)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C)) :
    (liftKernelMatrix f b z hz).map (augmentation (kernelAlgebra f))=z := by
  ext i j
  rfl

def liftKernelData [Nontrivial C] (f : B →⋆ₐ[ℂ] C) (b : HermitianFormData B ι)
    (z : HermitianFormData ℂ ι)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C)) :
    HermitianFormData (Unitization ℂ (kernelAlgebra f)) ι := by
  let p := liftKernelMatrix f b.projection z.projection (congrArg HermitianFormData.projection hz)
  let g := liftKernelMatrix f b.gram z.gram (congrArg HermitianFormData.gram hz)
  let v := liftKernelMatrix f b.inverse z.inverse (congrArg HermitianFormData.inverse hz)
  have hi : Function.Injective (fun a : Matrix ι ι (Unitization ℂ (kernelAlgebra f)) =>
      a.map (kernelUnitizationMap f)) := Matrix.map_injective (kernelUnitization_injective f)
  have hp : p.map (kernelUnitizationMap f)=b.projection := liftKernelMatrix_map _ _ _ _
  have hg : g.map (kernelUnitizationMap f)=b.gram := liftKernelMatrix_map _ _ _ _
  have hv : v.map (kernelUnitizationMap f)=b.inverse := liftKernelMatrix_map _ _ _ _
  refine ⟨p,g,v,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply hi
    simp only [Matrix.map_mul,HermitianFormData.map_conjTranspose,hp,hg,hv,
      b.projection_sq,b.gram_corner,b.gram_selfAdjoint,b.inverse_corner,b.inverse_gram,b.gram_inverse]

theorem liftKernelData_map [Nontrivial C] (f : B →⋆ₐ[ℂ] C) (b : HermitianFormData B ι)
    (z : HermitianFormData ℂ ι)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C)) :
    (liftKernelData f b z hz).map (kernelUnitizationMap f)=b := by
  apply HermitianFormData.ext'
  · exact liftKernelMatrix_map f b.projection z.projection (congrArg HermitianFormData.projection hz)
  · exact liftKernelMatrix_map f b.gram z.gram (congrArg HermitianFormData.gram hz)
  · exact liftKernelMatrix_map f b.inverse z.inverse (congrArg HermitianFormData.inverse hz)

theorem liftKernelData_aug [Nontrivial C] (f : B →⋆ₐ[ℂ] C) (b : HermitianFormData B ι)
    (z : HermitianFormData ℂ ι)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C)) :
    (liftKernelData f b z hz).map (augmentation (kernelAlgebra f))=z := by
  apply HermitianFormData.ext'
  · exact liftKernelMatrix_aug f b.projection z.projection (congrArg HermitianFormData.projection hz)
  · exact liftKernelMatrix_aug f b.gram z.gram (congrArg HermitianFormData.gram hz)
  · exact liftKernelMatrix_aug f b.inverse z.inverse (congrArg HermitianFormData.inverse hz)

theorem liftKernelData_relative [Nontrivial C] (f : B →⋆ₐ[ℂ] C) (b : HermitianFormData B ι)
    (z : HermitianFormData ℂ ι)
    (hz : b.map (NonUnitalStarRingHom.ofClass f)=z.map (scalarStar C))
    (hz0 : Witt.ofData z=0) :
    ∃ x : ReducedWitt (kernelAlgebra f), Witt.map (kernelUnitizationMap f) x.val=Witt.ofData b := by
  let a := liftKernelData f b z hz
  refine ⟨⟨Witt.ofData a,?_⟩,?_⟩
  · change Witt.map (augmentation (kernelAlgebra f)) (Witt.ofData a)=0
    rw [Witt.map_ofData,liftKernelData_aug,hz0]
  · rw [Witt.map_ofData,liftKernelData_map]

theorem kernel_image_zero (f : B →⋆ₐ[ℂ] C) (x : ReducedRationalWitt (kernelAlgebra f)) :
    RationalWitt.map (NonUnitalStarRingHom.ofClass f)
      (RationalWitt.map (kernelUnitizationMap f) x.val)=0 := by
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,kernelUnitization_comp,RationalWitt.map_comp,
    LinearMap.comp_apply]
  change RationalWitt.map (scalarStar C)
    (RationalWitt.map (augmentation (kernelAlgebra f)) x.val)=0
  rw [show RationalWitt.map (augmentation (kernelAlgebra f)) x.val=0 from x.property,map_zero]

section Transport

variable {R : Type*} [Ring R] [StarRing R]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

def transportData (a : HermitianFormData R κ)
    (u v : Matrix κ κ R) (huv : u*v=1) (hvu : v*u=1) : HermitianFormData R κ := by
  have huv' : vᴴ*uᴴ=1 := by rw [← conjTranspose_mul,huv,conjTranspose_one]
  have hvu' : uᴴ*vᴴ=1 := by rw [← conjTranspose_mul,hvu,conjTranspose_one]
  refine ⟨u*a.projection*v,vᴴ*a.gram*v,u*a.inverse*uᴴ,?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = u*a.projection*(v*u)*a.projection*v := by noncomm_ring
      _ = _ := by rw [hvu,mul_one,mul_assoc u,a.projection_sq]
  · rw [conjTranspose_mul,conjTranspose_mul]
    calc
      _ = vᴴ*a.projectionᴴ*(uᴴ*vᴴ)*a.gram*(v*u)*a.projection*v := by noncomm_ring
      _ = _ := by rw [hvu',hvu,mul_one,mul_one,mul_assoc vᴴ, mul_assoc vᴴ,a.gram_corner]
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,a.gram_selfAdjoint,mul_assoc]
  · rw [conjTranspose_mul,conjTranspose_mul]
    calc
      _ = u*a.projection*(v*u)*a.inverse*(uᴴ*vᴴ)*a.projectionᴴ*uᴴ := by noncomm_ring
      _ = _ := by rw [hvu,hvu',mul_one,mul_one,mul_assoc u,mul_assoc u,a.inverse_corner]
  · calc
      _ = u*a.inverse*(uᴴ*vᴴ)*a.gram*v := by noncomm_ring
      _ = _ := by rw [hvu',mul_one,mul_assoc u,a.inverse_gram]
  · rw [conjTranspose_mul,conjTranspose_mul]
    calc
      _ = vᴴ*a.gram*(v*u)*a.inverse*uᴴ := by noncomm_ring
      _ = _ := by rw [hvu,mul_one,mul_assoc vᴴ,a.gram_inverse,mul_assoc]

def transportDataIso (a : HermitianFormData R κ)
    (u v : Matrix κ κ R) (huv : u*v=1) (hvu : v*u=1) :
    a.Isometry (transportData a u v huv hvu) := by
  have huv' : vᴴ*uᴴ=1 := by rw [← conjTranspose_mul,huv,conjTranspose_one]
  have hvu' : uᴴ*vᴴ=1 := by rw [← conjTranspose_mul,hvu,conjTranspose_one]
  refine ⟨u*a.projection,a.projection*v,?_,?_,?_,?_,?_⟩
  · change u*a.projection*v*(u*a.projection)*a.projection=u*a.projection
    calc
      _ = u*a.projection*(v*u)*(a.projection*a.projection)*a.projection := by
        rw [a.projection_sq]; noncomm_ring
      _ = _ := by simp only [hvu,mul_one,a.projection_sq,mul_assoc]
  · change a.projection*(a.projection*v)*(u*a.projection*v)=a.projection*v
    calc
      _ = (a.projection*a.projection)*(v*u)*a.projection*v := by noncomm_ring
      _ = _ := by rw [hvu,mul_one,a.projection_sq,a.projection_sq]
  · calc
      _ = a.projection*(v*u)*a.projection := by noncomm_ring
      _ = _ := by rw [hvu,mul_one,a.projection_sq]
  · change u*a.projection*(a.projection*v)=u*a.projection*v
    rw [← mul_assoc, mul_assoc u,a.projection_sq]
  · change (u*a.projection)ᴴ*(vᴴ*a.gram*v)*(u*a.projection)=a.gram
    rw [conjTranspose_mul]
    calc
      _ = a.projectionᴴ*(uᴴ*vᴴ)*a.gram*(v*u)*a.projection := by noncomm_ring
      _ = _ := by rw [hvu,hvu',mul_one,mul_one,a.gram_corner]

omit [DecidableEq κ] in
theorem data_eq_of_proj_gram {a b : HermitianFormData R κ}
    (hp : a.projection=b.projection) (hg : a.gram=b.gram) : a=b := by
  apply HermitianFormData.ext' hp hg
  calc
    a.inverse = a.inverse*a.projectionᴴ := a.inverse_projection_star.symm
    _ = a.inverse*(b.gram*b.inverse) := by rw [hp,b.gram_inverse]
    _ = b.inverse := by rw [← hg,← mul_assoc,a.inverse_gram,hp,b.projection_inverse]

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

def swapIsometryMatrix {a : HermitianFormData R κ} {b : HermitianFormData R μ}
    (h : a.Isometry b) : Matrix (κ ⊕ μ) (κ ⊕ μ) R :=
  fromBlocks (1-a.projection) h.backward h.forward (1-b.projection)

theorem swapIsometryMatrix_sq {a : HermitianFormData R κ} {b : HermitianFormData R μ}
    (h : a.Isometry b) : swapIsometryMatrix h * swapIsometryMatrix h=1 := by
  have hp : (1-a.projection)*(1-a.projection)=1-a.projection := by
    simp [sub_mul,mul_sub,a.projection_sq]
  have hq : (1-b.projection)*(1-b.projection)=1-b.projection := by
    simp [sub_mul,mul_sub,b.projection_sq]
  simp [swapIsometryMatrix,fromBlocks_multiply,hp,hq,h.backward_forward,h.forward_backward,
    Matrix.sub_mul,Matrix.mul_sub,h.forward_projection,h.projection_forward,h.backward_projection,h.projection_backward,
    fromBlocks_one]

theorem transport_swap {a : HermitianFormData R κ} {b : HermitianFormData R μ}
    (h : a.Isometry b) :
    transportData (a.orthogonalSum (HermitianFormData.zeroForm (R := R) μ))
      (swapIsometryMatrix h) (swapIsometryMatrix h)
      (swapIsometryMatrix_sq h) (swapIsometryMatrix_sq h)=
    (HermitianFormData.zeroForm (R := R) κ).orthogonalSum b := by
  apply data_eq_of_proj_gram
  · change swapIsometryMatrix h * fromBlocks a.projection 0 0 0 * swapIsometryMatrix h=
      fromBlocks 0 0 0 b.projection
    simp [swapIsometryMatrix,fromBlocks_multiply,Matrix.sub_mul,Matrix.mul_sub,a.projection_sq,
      h.forward_projection,
      h.forward_backward]
  · change (swapIsometryMatrix h)ᴴ * fromBlocks a.gram 0 0 0 * swapIsometryMatrix h=
      fromBlocks 0 0 0 b.gram
    have hl : (1-a.projectionᴴ)*a.gram=0 := by
      simp [sub_mul,a.projection_star_gram]
    have hr : a.gram*(1-a.projection)=0 := by simp [mul_sub,a.gram_projection]
    have hg : h.backwardᴴ*a.gram*h.backward=b.gram := h.symm.preserves_gram
    simp [swapIsometryMatrix,fromBlocks_multiply,fromBlocks_conjTranspose,hl,hg]
    rw [Matrix.mul_assoc,hr,Matrix.mul_zero]

theorem map_transportData {S : Type*} [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) (hf : f 1=1) (a : HermitianFormData R κ)
    (u v : Matrix κ κ R) (huv : u*v=1) (hvu : v*u=1) :
    (transportData a u v huv hvu).map f =
      transportData (a.map f) (u.map f) (v.map f)
        (by rw [← Matrix.map_mul,huv,Matrix.map_one _ (map_zero f) hf])
        (by rw [← Matrix.map_mul,hvu,Matrix.map_one _ (map_zero f) hf]) := by
  apply HermitianFormData.ext' <;>
    simp only [transportData,HermitianFormData.map,Matrix.map_mul,HermitianFormData.map_conjTranspose]

omit [DecidableEq κ] in
theorem map_zeroData {S : Type*} [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) :
    (HermitianFormData.zeroForm (R := R) κ).map f=HermitianFormData.zeroForm (R := S) κ := by
  apply HermitianFormData.ext' <;> simp [HermitianFormData.zeroForm,HermitianFormData.map,Matrix.map_zero]

theorem transport_doubled (a : HermitianFormData R κ) (u : Matrix κ κ R) (h : u*u=1) :
    transportData (a.orthogonalSum (HermitianFormData.zeroForm (R := R) κ))
      (fromBlocks u 0 0 u) (fromBlocks u 0 0 u)
      (by simp [fromBlocks_multiply,h])
      (by simp [fromBlocks_multiply,h]) =
    (transportData a u u h h).orthogonalSum (HermitianFormData.zeroForm (R := R) κ) := by
  apply HermitianFormData.ext' <;>
    simp [transportData,HermitianFormData.orthogonalSum,HermitianFormData.zeroForm,
      fromBlocks_multiply,fromBlocks_conjTranspose]

omit [StarRing R] in
theorem idempotent_complement (p : Matrix κ κ R) (hp : p*p=p) : (1-p)*(1-p)=1-p := by
  simp [sub_mul,mul_sub,hp]

def hyperbolicComplementIso (p : Matrix κ κ R) (hp : p*p=p) :
    ((HermitianFormData.hyperbolic p hp).orthogonalSum (HermitianFormData.hyperbolic
      (1-p) (idempotent_complement p hp))).Isometry
    (HermitianFormData.hyperbolic (1 : Matrix κ κ R) (one_mul _)) := by
  let q := 1-p
  have hq : q*q=q := idempotent_complement p hp
  have hpq : p*q=0 := by simp [q,mul_sub,hp]
  have hqp : q*p=0 := by simp [q,sub_mul,hp]
  have hadd : p+q=1 := by simp [q]
  let u := fromCols p q
  let v := fromRows p q
  let d := fromBlocks p 0 0 q
  have hd : d*d=d := by simp [d,fromBlocks_multiply,hp,hq]
  have hdu : u*d=u := by simp [u,d,fromCols_mul_fromBlocks,hp,hq]
  have hdv : d*v=v := by simp [d,v,fromBlocks_mul_fromRows,hp,hq]
  have hvu : v*u=d := by simp [v,u,d,hp,hq,hpq,hqp]
  have huv : u*v=1 := by simp [u,v,fromCols_mul_fromRows,hp,hq,hadd]
  exact (HermitianFormData.hyperbolicSum p q hp hq).trans
    (HermitianFormData.hyperbolicOfProjectiveEquiv d 1 hd (one_mul _) u v
      (by rw [Matrix.one_mul,hdu]) (by rw [Matrix.mul_one,hdv]) hvu huv)

omit [DecidableEq κ] in
theorem hyperbolic_star_reindex (p : Matrix κ κ R) (hp : p*p=p) :
    (HermitianFormData.hyperbolic p hp).reindex (Equiv.sumComm κ κ)=
    HermitianFormData.hyperbolic pᴴ (by rw [← conjTranspose_mul,hp]) := by
  apply HermitianFormData.ext' <;> ext (i|i) (j|j) <;>
    simp [HermitianFormData.hyperbolic,HermitianFormData.reindex,Equiv.sumComm]

def hyperbolicStarIso (p : Matrix κ κ R) (hp : p*p=p) :
    (HermitianFormData.hyperbolic p hp).Isometry
    (HermitianFormData.hyperbolic pᴴ (by rw [← conjTranspose_mul,hp])) := by
  rw [← hyperbolic_star_reindex p hp]
  exact (HermitianFormData.hyperbolic p hp).reindexIsometry _

def hyperbolicProjectionIso (a : HermitianFormData R κ) (b : HermitianFormData R μ)
    (h : a.Isometry b) :
    (HermitianFormData.hyperbolic a.projection a.projection_sq).Isometry
    (HermitianFormData.hyperbolic b.projection b.projection_sq) :=
  HermitianFormData.hyperbolicOfProjectiveEquiv a.projection b.projection
    a.projection_sq b.projection_sq h.forward h.backward h.forward_corner h.backward_corner
    h.backward_forward h.forward_backward

def doubleHyperbolicIso (p : Matrix κ κ R) (hp : p*p=p) :
    ((HermitianFormData.hyperbolic p hp).orthogonalSum (HermitianFormData.hyperbolic p hp)).Isometry
    (HermitianFormData.hyperbolic (HermitianFormData.hyperbolic p hp).projection
      (HermitianFormData.hyperbolic p hp).projection_sq) :=
  ((HermitianFormData.Isometry.refl (HermitianFormData.hyperbolic p hp)).orthogonalSum
      (hyperbolicStarIso p hp)).trans
    (HermitianFormData.hyperbolicSum p pᴴ hp (by rw [← conjTranspose_mul,hp]))

end Transport

theorem relative_form_lift_of_scalar_isometry [Nontrivial C] {κ : Type*} [Fintype κ]
    (f : B →⋆ₐ[ℂ] C) (hf : Function.Surjective f)
    (b : HermitianFormData B ι) (z : HermitianFormData ℂ κ)
    (h : (b.map (NonUnitalStarRingHom.ofClass f)).Isometry (z.map (scalarStar C)))
    (hz0 : Witt.ofData z=0) :
    ∃ x : ReducedWitt (kernelAlgebra f), Witt.map (kernelUnitizationMap f) x.val=Witt.ofData b := by
  classical
  let g : B →⋆ₙ+* C := NonUnitalStarRingHom.ofClass f
  have hg : g 1=1 := map_one f
  let U := swapIsometryMatrix h
  have hU : U*U=1 := swapIsometryMatrix_sq h
  let X : Matrix (ι ⊕ κ) (ι ⊕ κ) B := fun i j => Classical.choose (hf (U i j))
  have hX : X.map g=U := by ext i j; exact Classical.choose_spec (hf (U i j))
  let a := b.orthogonalSum (HermitianFormData.zeroForm (R := B) κ)
  let a' := a.orthogonalSum (HermitianFormData.zeroForm (R := B) (ι ⊕ κ))
  let d := transportData a' (doubledLiftMatrix X) (doubledLiftInverse X)
    (doubledLift_mul X) (doubledLift_inverse_mul X)
  let s := ((HermitianFormData.zeroForm (R := ℂ) ι).orthogonalSum z).orthogonalSum
      (HermitianFormData.zeroForm (R := ℂ) (ι ⊕ κ))
  have hs : d.map g=s.map (scalarStar C) := by
    have hU' : X.map g*X.map g=1 := by rw [hX,hU]
    dsimp only [d,a',a,s]
    rw [map_transportData g hg]
    rw [HermitianFormData.map_orthogonalSum,HermitianFormData.map_orthogonalSum,map_zeroData,map_zeroData]
    simp only [HermitianFormData.map_orthogonalSum,map_zeroData]
    have he := map_doubledLiftMatrix g hg X hU'
    have he' := map_doubledLiftInverse g hg X hU'
    rw [hX] at he he'
    simp only [he,he']
    exact (transport_doubled _ U hU).trans
      (congrArg (fun q => q.orthogonalSum (HermitianFormData.zeroForm (R := C) (ι ⊕ κ))) (transport_swap h))
  have hs0 : Witt.ofData s=0 := by
    simp only [s,Witt.ofData_sum,Witt.ofData_zeroForm,hz0,add_zero]
  obtain ⟨x,hx⟩ := liftKernelData_relative f d s hs hs0
  refine ⟨x,hx.trans ?_⟩
  rw [← Witt.ofData_isometry a' d (transportDataIso a' _ _ _ _)]
  simp [a',a,Witt.ofData_sum,Witt.ofData_zeroForm]

theorem integral_kernel_double_lift [Nontrivial C] [Algebra ℝ C] [StarModule ℝ C]
    (f : B →⋆ₐ[ℂ] C) (hf : Function.Surjective f) (b : HermitianForm B)
    (hb : Witt.map (NonUnitalStarRingHom.ofClass f) (Witt.of b)=0) :
    ∃ x : ReducedWitt (kernelAlgebra f),
      Witt.map (kernelUnitizationMap f) x.val=Witt.of b+Witt.of b := by
  classical
  let g : B →⋆ₙ+* C := NonUnitalStarRingHom.ofClass f
  have hg : g 1=1 := map_one f
  rw [Witt.map_of] at hb
  obtain ⟨H,K,⟨iso⟩⟩ := Witt.exists_hyperbolic_stabilization (b.map g) hb
  let r := 1-H.projection
  have hr : r*r=r := idempotent_complement H.projection H.projection_sq
  let q := fromBlocks K.projection 0 0 r
  have hq : q*q=q := by simp [q,fromBlocks_multiply,K.projection_sq,hr]
  let c := b.data.orthogonalSum (HermitianFormData.hyperbolic (1 : Matrix (Fin H.size) (Fin H.size) B) (one_mul _))
  have hmap : c.map g=(b.map g).data.orthogonalSum
      (HermitianFormData.hyperbolic (1 : Matrix (Fin H.size) (Fin H.size) C) (one_mul _)) := by
    simp [c,HermitianFormData.map_orthogonalSum,HermitianFormData.map_hyperbolic,
      Matrix.map_one _ (map_zero g) hg,HermitianForm.map]
    rfl
  let hc : (c.map g).Isometry (HermitianFormData.hyperbolic q hq) := by
    rw [hmap]
    have h₁ := (HermitianFormData.Isometry.refl ((b.map g).data)).orthogonalSum
      ((hyperbolicComplementIso H.projection H.projection_sq).symm)
    have h₂ := (HermitianFormData.sumAssoc (b.map g).data H.data (HermitianFormData.hyperbolic r hr)).symm
    have h₃ := iso.orthogonalSum (HermitianFormData.Isometry.refl (HermitianFormData.hyperbolic r hr))
    exact h₁.trans (h₂.trans (h₃.trans (HermitianFormData.hyperbolicSum K.projection r K.projection_sq hr)))
  let c₂ := c.orthogonalSum c
  let hc₂ : (c₂.map g).Isometry
      (HermitianFormData.hyperbolic (c.map g).projection (c.map g).projection_sq) := by
    rw [HermitianFormData.map_orthogonalSum]
    exact (hc.orthogonalSum hc).trans ((doubleHyperbolicIso q hq).trans
      (hyperbolicProjectionIso _ _ hc.symm))
  let p := c.projection
  have hp : p*p=p := c.projection_sq
  let t := c₂.orthogonalSum (HermitianFormData.hyperbolic (1-p) (idempotent_complement p hp))
  let z := HermitianFormData.hyperbolic (1 : Matrix (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size))
    (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) ℂ) (one_mul _)
  have ht : (t.map g).Isometry (z.map (scalarStar C)) := by
    have he : (1-p).map g=1-(c.map g).projection := by
      simp [p,Matrix.map_sub,Matrix.map_one _ (map_zero g) hg,HermitianFormData.map,map_sub]
    have hz : (1 : Matrix (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) ℂ).map (scalarStar C)=1 :=
      Matrix.map_one _ (map_zero _) (map_one (StarAlgHom.ofId ℂ C))
    have he' : (HermitianFormData.hyperbolic (1-p) (idempotent_complement p hp)).map g=
        HermitianFormData.hyperbolic (1-(c.map g).projection)
          (idempotent_complement (c.map g).projection (c.map g).projection_sq) := by
      simp only [HermitianFormData.map_hyperbolic]
      apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,he]
    have hz' : z.map (scalarStar C)=
        HermitianFormData.hyperbolic (1 : Matrix _ _ C) (one_mul _) := by
      dsimp only [z]
      simp only [HermitianFormData.map_hyperbolic]
      apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,hz]
    simp only [t,HermitianFormData.map_orthogonalSum,he',hz']
    exact (hc₂.orthogonalSum (HermitianFormData.Isometry.refl _)).trans
      (hyperbolicComplementIso (c.map g).projection (c.map g).projection_sq)
  obtain ⟨x,hx⟩ := relative_form_lift_of_scalar_isometry f hf t z ht (Witt.ofData_hyperbolic _ _)
  refine ⟨x,hx.trans ?_⟩
  simp [t,c₂,c,Witt.ofData_sum,Witt.ofData_hyperbolic,Witt.ofData_fin]

theorem rational_kernel_lift [Nontrivial C] [Algebra ℝ C] [StarModule ℝ C]
    [Algebra ℝ B] [StarModule ℝ B]
    (f : B →⋆ₐ[ℂ] C) (hf : Function.Surjective f) (x : RationalWitt B)
    (hx : RationalWitt.map (NonUnitalStarRingHom.ofClass f) x=0) :
    ∃ y : ReducedRationalWitt (kernelAlgebra f),
      RationalWitt.map (kernelUnitizationMap f) y.val=x := by
  let g := (Witt.map (NonUnitalStarRingHom.ofClass f)).toIntLinearMap
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have he : Function.Exact (g.ker.subtype.lTensor ℚ) (g.lTensor ℚ) :=
    Module.Flat.lTensor_exact ℚ (LinearMap.exact_subtype_ker_map g)
  have hh : (g.lTensor ℚ) x=0 := hx
  obtain ⟨z,hz⟩ := (he x).mp hh
  rw [← hz]
  clear hx hh hz x
  induction z using TensorProduct.inductionOn with
  | tmul q w =>
    obtain ⟨b,hb⟩ := Witt.exists_form w.val
    have hw : Witt.map (NonUnitalStarRingHom.ofClass f) (Witt.of b)=0 := by
      rw [hb]
      exact w.property
    obtain ⟨u,hu⟩ := integral_kernel_double_lift f hf b hw
    let y := (q/2) ⊗ₜ[ℤ] u.val
    have hy : RationalWitt.map (augmentation (kernelAlgebra f)) y=0 := by
      change RationalWitt.map (augmentation (kernelAlgebra f)) ((q/2) ⊗ₜ[ℤ] u.val)=0
      rw [RationalWitt.map_tmul]
      rw [show Witt.map (augmentation (kernelAlgebra f)) u.val=0 from u.property,TensorProduct.tmul_zero]
    refine ⟨⟨y,hy⟩,?_⟩
    change RationalWitt.map (kernelUnitizationMap f) y=q ⊗ₜ[ℤ] w.val
    rw [RationalWitt.map_tmul,hu,hb,TensorProduct.tmul_add,← TensorProduct.add_tmul]
    congr 1
    ring
  | add z w hz hw =>
    obtain ⟨u,hu⟩ := hz
    obtain ⟨v,hv⟩ := hw
    refine ⟨u+v,?_⟩
    change RationalWitt.map (kernelUnitizationMap f) (u.val+v.val)=
      (g.ker.subtype.lTensor ℚ) (z+w)
    rw [map_add,map_add,hu,hv]

theorem rational_kernel_exact [Nontrivial C] [Algebra ℝ C] [StarModule ℝ C]
    [Algebra ℝ B] [StarModule ℝ B]
    (f : B →⋆ₐ[ℂ] C) (hf : Function.Surjective f) (x : RationalWitt B) :
    RationalWitt.map (NonUnitalStarRingHom.ofClass f) x=0 ↔
    ∃ y : ReducedRationalWitt (kernelAlgebra f),
      RationalWitt.map (kernelUnitizationMap f) y.val=x := by
  constructor
  · exact rational_kernel_lift f hf x
  · intro ⟨y,hy⟩
    rw [← hy]
    exact kernel_image_zero f y

end Quotient

section NonUnitalQuotient

variable {A D : Type*}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

theorem unitizationKernel_fst (f : A →⋆ₙₐ[ℂ] D) (x : kernelAlgebra (Unitization.starMap f)) :
    (x.val : Unitization ℂ A).fst=0 := by
  have hx : Unitization.starMap f x.val=0 := x.property
  simpa [Unitization.algebraMap_eq_inl] using congrArg (fun a : Unitization ℂ D => a.fst) hx

theorem unitizationKernel_snd (f : A →⋆ₙₐ[ℂ] D) (x : kernelAlgebra (Unitization.starMap f)) :
    f (x.val : Unitization ℂ A).snd=0 := by
  have hx : Unitization.starMap f x.val=0 := x.property
  simpa [Unitization.algebraMap_eq_inl] using congrArg (fun a : Unitization ℂ D => a.snd) hx

def dropKernelScalar (f : A →⋆ₙₐ[ℂ] D) :
    kernelAlgebra (Unitization.starMap f) →⋆ₙₐ[ℂ] nonUnitalKernel f where
  toFun x := ⟨x.val.snd,unitizationKernel_snd f x⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply Subtype.ext
    change (x.val*y.val).snd=x.val.snd*y.val.snd
    simp [Unitization.snd_mul,unitizationKernel_fst f x,unitizationKernel_fst f y]
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem unitizationKernel_factor (f : A →⋆ₙₐ[ℂ] D) :
    unitizationStarMap ((nonUnitalKernelInclusion f).comp (dropKernelScalar f))=
      kernelUnitizationMap (Unitization.starMap f) := by
  apply NonUnitalStarRingHom.ext
  intro x
  have hx := unitizationKernel_fst f x.snd
  rw [kernelUnitization_apply]
  apply Unitization.ext
  · simp [unitizationStarMap,hx]
  · simp [unitizationStarMap,Unitization.algebraMap_eq_inl,nonUnitalKernelInclusion,dropKernelScalar]
    rfl

theorem nonUnital_kernel_image_zero (f : A →⋆ₙₐ[ℂ] D)
    (y : ReducedRationalWitt (nonUnitalKernel f)) :
    reducedRationalWittMap f (reducedRationalWittMap (nonUnitalKernelInclusion f) y)=0 := by
  have h : f.comp (nonUnitalKernelInclusion f)=0 := by
    ext x
    exact x.property
  rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,h]
  apply Subtype.ext
  change RationalWitt.map (unitizationStarMap (0 : nonUnitalKernel f →⋆ₙₐ[ℂ] D)) y.val=0
  have hm : unitizationStarMap (0 : nonUnitalKernel f →⋆ₙₐ[ℂ] D)=
      (scalarSection D).comp (augmentation (nonUnitalKernel f)) := by
    apply NonUnitalStarRingHom.ext
    intro x
    apply Unitization.ext <;>
      simp [unitizationStarMap,scalarSection,augmentation,Unitization.algebraMap_eq_inl] <;> rfl
  rw [hm,RationalWitt.map_comp,LinearMap.comp_apply]
  rw [show RationalWitt.map (augmentation (nonUnitalKernel f)) y.val=0 from y.property,map_zero]

theorem nonUnital_rational_kernel_exact (f : A →⋆ₙₐ[ℂ] D)
    (hf : Function.Surjective f) (x : ReducedRationalWitt A) :
    reducedRationalWittMap f x=0 ↔
    ∃ y : ReducedRationalWitt (nonUnitalKernel f), reducedRationalWittMap (nonUnitalKernelInclusion f) y=x := by
  constructor
  · intro hx
    let : Algebra ℝ (Unitization ℂ A) := Algebra.compHom _ (algebraMap ℝ ℂ)
    let : Algebra ℝ (Unitization ℂ D) := Algebra.compHom _ (algebraMap ℝ ℂ)
    let : StarModule ℝ (Unitization ℂ A) :=
      ⟨fun r a => by
        change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
        rw [star_smul,algebraMap_star_comm]⟩
    let : StarModule ℝ (Unitization ℂ D) :=
      ⟨fun r a => by
        change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
        rw [star_smul,algebraMap_star_comm]⟩
    have hx' : RationalWitt.map (unitizationStarMap f) x.val=0 := congrArg Subtype.val hx
    obtain ⟨z,hz⟩ := rational_kernel_lift (Unitization.starMap f) (Unitization.starMap_surjective hf) x.val hx'
    refine ⟨reducedRationalWittMap (dropKernelScalar f) z,?_⟩
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp]
    apply Subtype.ext
    change RationalWitt.map (unitizationStarMap ((nonUnitalKernelInclusion f).comp (dropKernelScalar f))) z.val=x.val
    rw [unitizationKernel_factor]
    exact hz
  · intro ⟨y,hy⟩
    rw [← hy]
    exact nonUnital_kernel_image_zero f y

end NonUnitalQuotient

end Novikov.LTheory
