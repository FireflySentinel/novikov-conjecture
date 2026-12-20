module

public import Novikov.LTheory

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix TensorProduct

namespace Novikov.LTheory

namespace SplitWitt

open HermitianFormData

section Data

variable {R S T : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S] [Ring T] [StarRing T]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem data_map_comp (a : HermitianFormData R ι) (f : R →⋆ₙ+* S) (g : S →⋆ₙ+* T) :
    (a.map f).map g = a.map (g.comp f) := by
  apply HermitianFormData.ext' <;> rfl

theorem data_map_id (a : HermitianFormData R ι) :
    a.map (NonUnitalStarRingHom.id R) = a := by
  apply HermitianFormData.ext' <;> rfl

def transportIso {a a' : HermitianFormData R ι} {b b' : HermitianFormData R κ}
    (ha : a=a') (hb : b=b') (h : a.Isometry b) : a'.Isometry b' :=
  ha ▸ hb ▸ h

@[simp] theorem transportIso_forward {a a' : HermitianFormData R ι} {b b' : HermitianFormData R κ}
    (ha : a=a') (hb : b=b') (h : a.Isometry b) : (transportIso ha hb h).forward=h.forward := by
  subst a'; subst b'; rfl

@[simp] theorem transportIso_backward {a a' : HermitianFormData R ι} {b b' : HermitianFormData R κ}
    (ha : a=a') (hb : b=b') (h : a.Isometry b) : (transportIso ha hb h).backward=h.backward := by
  subst a'; subst b'; rfl

end Data

variable {A D : Type*}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

variable (p : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)

local notation "I" => nonUnitalKernel p
local notation "j" => unitizationStarMap (nonUnitalKernelInclusion p)
local notation "P" => unitizationStarMap p
local notation "S" => unitizationStarMap s

omit [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D] in
theorem unitizationInclusion_injective : Function.Injective j :=
  Unitization.starMap_injective (φ:=nonUnitalKernelInclusion p) Subtype.val_injective

omit [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D] in
theorem augmentation_inclusion :
    (augmentation A).comp j = augmentation I :=
  augmentation_unitizationStarMap (nonUnitalKernelInclusion p)

omit [StarModule ℂ A] in
theorem unitizationMap_fst (f : A →⋆ₙₐ[ℂ] D) (a : Unitization ℂ A) :
    (unitizationStarMap f a).fst=a.fst := by
  change (Unitization.starMap f a).fst=a.fst
  induction a using Unitization.ind with
  | inl_add_inr r x =>
    rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,Unitization.algebraMap_eq_inl]
    rfl

omit [StarModule ℂ A] in
theorem unitizationMap_snd (f : A →⋆ₙₐ[ℂ] D) (a : Unitization ℂ A) :
    (unitizationStarMap f a).snd=f a.snd := by
  change (Unitization.starMap f a).snd=f a.snd
  induction a using Unitization.ind with
  | inl_add_inr r x =>
    rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,Unitization.algebraMap_eq_inl]
    simp

theorem mapInclusion_scalar :
    (P).comp j = (scalarSection D).comp (augmentation I) := by
  apply NonUnitalStarRingHom.ext
  intro a
  apply Unitization.ext
  · change (P (j a)).fst=a.fst
    rw [unitizationMap_fst,unitizationMap_fst]
  · change (P (j a)).snd=0
    rw [unitizationMap_snd,unitizationMap_snd]
    exact a.snd.property

omit [StarModule ℂ A] in
theorem map_scalarSection (f : A →⋆ₙₐ[ℂ] D) :
    (unitizationStarMap f).comp (scalarSection A) = scalarSection D := by
  apply NonUnitalStarRingHom.ext
  intro a
  change Unitization.starMap f (Unitization.inl a)=Unitization.inl a
  rw [Unitization.starMap_inl,Unitization.algebraMap_eq_inl]

theorem splitUnitization (hs : p.comp s = NonUnitalStarAlgHom.id ℂ D) :
    (P).comp S = NonUnitalStarRingHom.id (Unitization ℂ D) := by
  rw [← unitizationStarMap_comp,hs]
  apply NonUnitalStarRingHom.ext
  intro a
  apply Unitization.ext
  · exact unitizationMap_fst _ _
  · exact unitizationMap_snd _ _

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def descendMatrix (m : Matrix ι κ (Unitization ℂ A))
    (h : ∀ i k, (P (m i k)).snd=0) : Matrix ι κ (Unitization ℂ I) :=
  fun i k=>Unitization.mk ((m i k).fst,⟨(m i k).snd,(unitizationMap_snd p (m i k)).symm.trans (h i k)⟩)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem descendMatrix_map (m : Matrix ι κ (Unitization ℂ A))
    (h : ∀ i k, (P (m i k)).snd=0) :
    (descendMatrix p m h).map j=m := by
  apply Matrix.ext
  intro i k
  apply Unitization.ext
  · exact unitizationMap_fst _ _
  · exact unitizationMap_snd _ _

def isometry_descend_to_scalar (hs : p.comp s = NonUnitalStarAlgHom.id ℂ D) (a : HermitianFormData (Unitization ℂ I) ι)
    (b : HermitianFormData ℂ κ) (h : (a.map j).Isometry (b.map (scalarSection A))) :
    a.Isometry (b.map (scalarSection I)) := by
  let a₀ := a.map (augmentation I)
  have h₀a : (a.map j).map (augmentation A)=a₀ := by
    rw [data_map_comp,augmentation_inclusion]
  have h₀b : (b.map (scalarSection A)).map (augmentation A)=b := by
    rw [data_map_comp,augmentation_scalarSection,data_map_id]
  let h₀ := transportIso h₀a h₀b (h.map (augmentation A))
  have hQa : (a.map j).map P = a₀.map (scalarSection D) := by
    rw [data_map_comp,mapInclusion_scalar,← data_map_comp]
  have hQb : (b.map (scalarSection A)).map P = b.map (scalarSection D) := by
    rw [data_map_comp,map_scalarSection]
  let hQ := transportIso hQa hQb (h.map P)
  let h₀Q := h₀.map (scalarSection D)
  let uQ := hQ.symm.trans h₀Q
  have hB : (b.map (scalarSection D)).map S=b.map (scalarSection A) := by
    rw [data_map_comp,map_scalarSection]
  let uB := transportIso hB hB (uQ.map S)
  let v := h.trans uB
  have hsection (M : Matrix κ κ (Unitization ℂ D)) :
      (M.map S).map P = M := by
    apply Matrix.ext
    intro i k
    change P (S (M i k)) = M i k
    exact DFunLike.congr_fun (splitUnitization p s hs) (M i k)
  have hforward : v.forward.map P = h₀Q.forward := by
    change (uB.forward * h.forward).map P=_
    rw [Matrix.map_mul]
    have hfirst : uB.forward.map P=uQ.forward := by
      simp only [uB,transportIso_forward,Isometry.map]
      exact hsection uQ.forward
    have hsecond : h.forward.map P=hQ.forward := by simp only [hQ,transportIso_forward,Isometry.map]
    rw [hfirst,hsecond]
    change (h₀Q.forward * hQ.backward)*hQ.forward=h₀Q.forward
    rw [Matrix.mul_assoc,hQ.backward_forward,h₀Q.forward_projection]
  have hbackward : v.backward.map P = h₀Q.backward := by
    change (h.backward*uB.backward).map P=_
    rw [Matrix.map_mul]
    have hfirst : h.backward.map P=hQ.backward := by simp only [hQ,transportIso_backward,Isometry.map]
    have hsecond : uB.backward.map P=uQ.backward := by
      simp only [uB,transportIso_backward,Isometry.map]
      exact hsection uQ.backward
    rw [hfirst,hsecond]
    change hQ.backward*(hQ.forward*h₀Q.backward)=h₀Q.backward
    rw [← Matrix.mul_assoc,hQ.backward_forward,h₀Q.projection_backward]
  have hF (i : κ) (k : ι) : (P (v.forward i k)).snd=0 := by
    have h := congrArg (fun M : Matrix κ ι (Unitization ℂ D)=>(M i k).snd) hforward
    exact h
  have hV (i : ι) (k : κ) : (P (v.backward i k)).snd=0 := by
    have h := congrArg (fun M : Matrix ι κ (Unitization ℂ D)=>(M i k).snd) hbackward
    exact h
  let l := descendMatrix p v.forward hF
  let r := descendMatrix p v.backward hV
  have hb : (b.map (scalarSection I)).map j=b.map (scalarSection A) := by
    rw [data_map_comp,map_scalarSection]
  let w := transportIso rfl hb.symm v
  have hl : l.map j=w.forward := by simp only [l,descendMatrix_map,w,transportIso_forward]
  have hr : r.map j=w.backward := by simp only [r,descendMatrix_map,w,transportIso_backward]
  refine ⟨l,r,?_,?_,?_,?_,?_⟩
  all_goals
    apply Matrix.map_injective (unitizationInclusion_injective p)
    simp only [Matrix.map_mul,HermitianFormData.map_conjTranspose,hl,hr]
    first
    | exact w.forward_corner
    | exact w.backward_corner
    | exact w.backward_forward
    | exact w.forward_backward
    | exact w.preserves_gram

theorem integral_split_kernel_double (hs : p.comp s = NonUnitalStarAlgHom.id ℂ D) (b : HermitianForm (Unitization ℂ I))
    (hb : Witt.map j (Witt.of b)=0) :
    Witt.of b+Witt.of b=0 := by
  classical
  let _ : Algebra ℝ (Unitization ℂ I) := Algebra.compHom _ (algebraMap ℝ ℂ)
  let _ : Algebra ℝ (Unitization ℂ A) := Algebra.compHom _ (algebraMap ℝ ℂ)
  let _ : StarModule ℝ (Unitization ℂ I) :=
    ⟨fun r a=>by
      change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
      rw [star_smul,algebraMap_star_comm]⟩
  let _ : StarModule ℝ (Unitization ℂ A) :=
    ⟨fun r a=>by
      change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
      rw [star_smul,algebraMap_star_comm]⟩
  let g := j
  have hg : g 1=1 := map_one (Unitization.starMap (nonUnitalKernelInclusion p))
  rw [Witt.map_of] at hb
  obtain ⟨H,K,⟨iso⟩⟩ := Witt.exists_hyperbolic_stabilization (b.map g) hb
  let r := 1-H.projection
  have hr : r*r=r := idempotent_complement H.projection H.projection_sq
  let q := fromBlocks K.projection 0 0 r
  have hq : q*q=q := by simp [q,fromBlocks_multiply,K.projection_sq,hr]
  let c := b.data.orthogonalSum (HermitianFormData.hyperbolic (1 : Matrix (Fin H.size) (Fin H.size) (Unitization ℂ I)) (one_mul _))
  have hmap : c.map g=(b.map g).data.orthogonalSum
      (HermitianFormData.hyperbolic (1 : Matrix (Fin H.size) (Fin H.size) (Unitization ℂ A)) (one_mul _)) := by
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
  let e := c.projection
  have hp : e*e=e := c.projection_sq
  let t := c₂.orthogonalSum (HermitianFormData.hyperbolic (1-e) (idempotent_complement e hp))
  let z := HermitianFormData.hyperbolic (1 : Matrix (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size))
    (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) ℂ) (one_mul _)
  have ht : (t.map g).Isometry (z.map (scalarSection A)) := by
    have he : (1-e).map g=1-(c.map g).projection := by
      simp [e,Matrix.map_sub,Matrix.map_one _ (map_zero g) hg,HermitianFormData.map,map_sub]
    have hz : (1 : Matrix (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) (Fin b.size ⊕ (Fin H.size ⊕ Fin H.size)) ℂ).map (scalarSection A)=1 :=
      Matrix.map_one _ (map_zero _) (by rfl)
    have he' : (HermitianFormData.hyperbolic (1-e) (idempotent_complement e hp)).map g=
        HermitianFormData.hyperbolic (1-(c.map g).projection)
          (idempotent_complement (c.map g).projection (c.map g).projection_sq) := by
      simp only [HermitianFormData.map_hyperbolic]
      apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,he]
    have hz' : z.map (scalarSection A)=
        HermitianFormData.hyperbolic (1 : Matrix _ _ (Unitization ℂ A)) (one_mul _) := by
      dsimp only [z]
      simp only [HermitianFormData.map_hyperbolic]
      apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,hz]
    simp only [t,HermitianFormData.map_orthogonalSum,he',hz']
    exact (hc₂.orthogonalSum (HermitianFormData.Isometry.refl _)).trans
      (hyperbolicComplementIso (c.map g).projection (c.map g).projection_sq)
  have hv := isometry_descend_to_scalar p s hs t z ht
  have hz0 : Witt.ofData (z.map (scalarSection I))=0 := by
    rw [← Witt.map_ofData,Witt.ofData_hyperbolic,map_zero]
  have ht0 : Witt.ofData t=0 := (Witt.ofData_isometry _ _ hv).trans hz0
  simpa [t,c₂,c,Witt.ofData_sum,Witt.ofData_hyperbolic,Witt.ofData_fin] using ht0

theorem rational_split_kernel_injective (hs : p.comp s = NonUnitalStarAlgHom.id ℂ D) :
    Function.Injective (RationalWitt.map j) := by
  let _ : Algebra ℝ (Unitization ℂ I) := Algebra.compHom _ (algebraMap ℝ ℂ)
  let _ : StarModule ℝ (Unitization ℂ I) :=
    ⟨fun r a=>by
      change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
      rw [star_smul,algebraMap_star_comm]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let g := (Witt.map j).toIntLinearMap
  let _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have he : Function.Exact (g.ker.subtype.lTensor ℚ) (g.lTensor ℚ) :=
    Module.Flat.lTensor_exact ℚ (LinearMap.exact_subtype_ker_map g)
  have hh : (g.lTensor ℚ) x=0 := hx
  obtain ⟨z,hz⟩ := (he x).mp hh
  rw [← hz]
  clear hx hh hz x
  induction z using TensorProduct.inductionOn with
  | tmul q w =>
    obtain ⟨b,hb⟩ := Witt.exists_form w.val
    have hw : Witt.map j (Witt.of b)=0 := by rw [hb]; exact w.property
    have hd : w.val+w.val=0 := by rw [← hb]; exact integral_split_kernel_double p s hs b hw
    change q ⊗ₜ[ℤ] w.val=0
    calc
      q ⊗ₜ[ℤ] w.val = (q/2+q/2) ⊗ₜ[ℤ] w.val := by congr 1; ring
      _ = (q/2) ⊗ₜ[ℤ] (w.val+w.val) := by rw [TensorProduct.add_tmul,TensorProduct.tmul_add]
      _ = 0 := by rw [hd,TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add,hx,hy,add_zero]

theorem reduced_split_kernel_injective (hs : p.comp s = NonUnitalStarAlgHom.id ℂ D) :
    Function.Injective (reducedRationalWittMap (nonUnitalKernelInclusion p)) := by
  intro a b hab
  apply Subtype.ext
  exact rational_split_kernel_injective p s hs (congrArg Subtype.val hab)

end SplitWitt

end Novikov.LTheory
