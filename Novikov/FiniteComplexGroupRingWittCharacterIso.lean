module

public import Novikov.FiniteComplexGroupRingStarWedderburn
public import Novikov.GroupRingCocenter
public import Novikov.WittFiniteProduct
public import Novikov.WittPositiveProjectionTrace

@[expose] public section

noncomputable section

open scoped Classical BigOperators TensorProduct Matrix

namespace Novikov

namespace Witt

def starRingEquiv {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (e : A ≃⋆+* B) : Witt A ≃+ Witt B :=
  AddEquiv.ofBijective (Witt.map e.toNonUnitalStarRingHom) ⟨map_starEquiv_injective e, fun b => by
    refine ⟨Witt.map e.symm.toNonUnitalStarRingHom b,?_⟩
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp]
    have he : e.toNonUnitalStarRingHom.comp e.symm.toNonUnitalStarRingHom =
        NonUnitalStarRingHom.id B := by
      apply NonUnitalStarRingHom.ext
      exact e.apply_symm_apply
    rw [he,Witt.map_id,AddMonoidHom.id_apply]⟩

@[simp] theorem starRingEquiv_apply {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (e : A ≃⋆+* B) (x : Witt A) :
    starRingEquiv e x = Witt.map e.toNonUnitalStarRingHom x := rfl

end Witt

structure FiniteComplexGroupRingDecomposition (G : Type*) [Group G] where
  count : ℕ
  dim : Fin count → ℕ
  dim_ne_zero : ∀ i, NeZero (dim i)
  equiv : MonoidAlgebra ℂ G ≃⋆ₐ[ℂ] ∀ i : Fin count, Matrix (Fin (dim i)) (Fin (dim i)) ℂ

instance {G : Type*} [Group G] (D : FiniteComplexGroupRingDecomposition G) (i : Fin D.count) :
    NeZero (D.dim i) := D.dim_ne_zero i

def finiteComplexGroupRingDecomposition (G : Type*) [Group G] [Fintype G] :
    FiniteComplexGroupRingDecomposition G := Classical.choice (by
  obtain ⟨n,d,hd,⟨e⟩⟩ := exists_finiteComplexGroupRingStarWedderburn G
  exact ⟨⟨n,d,hd,e⟩⟩)

variable {G : Type*} [Group G]

def finiteGroupWittCoordinates (D : FiniteComplexGroupRingDecomposition G) :
    Witt (MonoidAlgebra ℂ G) ≃+ (Fin D.count → ℤ) :=
  (Witt.starRingEquiv D.equiv.toStarRingEquiv).trans (Witt.matrixProductWittSignatureEquiv D.dim)

def finiteGroupWittCharacterIsoOfDecomposition (D : FiniteComplexGroupRingDecomposition G) :
    ℂ ⊗[ℤ] Witt (MonoidAlgebra ℂ G) ≃ₗ[ℂ] (ConjClasses G →₀ ℂ) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) (finiteGroupWittCoordinates D).toIntLinearEquiv).trans
    ((TensorProduct.piScalarRight ℤ ℂ ℂ (Fin D.count)).trans
      (matrixTraceGroupClassEquiv (d := fun i => Fin (D.dim i)) D.equiv.toAlgEquiv))

def finiteComplexGroupRingWittCharacterIso (G : Type*) [Group G] [Fintype G] :
    ℂ ⊗[ℤ] Witt (MonoidAlgebra ℂ G) ≃ₗ[ℂ] (ConjClasses G →₀ ℂ) :=
  finiteGroupWittCharacterIsoOfDecomposition (finiteComplexGroupRingDecomposition G)

theorem finiteGroupWittCharacterIsoOfDecomposition_tmul
    (D : FiniteComplexGroupRingDecomposition G) (z : ℂ) (x : Witt (MonoidAlgebra ℂ G)) :
    finiteGroupWittCharacterIsoOfDecomposition D (z ⊗ₜ[ℤ] x) =
      matrixTraceGroupClassEquiv (d := fun i => Fin (D.dim i)) D.equiv.toAlgEquiv
        (fun i => z * ((finiteGroupWittCoordinates D x i : ℤ) : ℂ)) := by
  change matrixTraceGroupClassEquiv (d := fun i => Fin (D.dim i)) D.equiv.toAlgEquiv
      (TensorProduct.piScalarRight ℤ ℂ ℂ (Fin D.count)
        ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
          (finiteGroupWittCoordinates D).toIntLinearEquiv) (z ⊗ₜ[ℤ] x))) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul]
  congr 1
  funext i
  change (finiteGroupWittCoordinates D x i) • z = z * ((finiteGroupWittCoordinates D x i : ℤ) : ℂ)
  rw [zsmul_eq_mul,mul_comm]

open HermitianFormData Matrix

theorem finiteGroupWittCoordinates_projection (D : FiniteComplexGroupRingDecomposition G)
    (p : MonoidAlgebra ℂ G) (hp : p*p=p) (hs : star p=p) (i : Fin D.count) :
    (finiteGroupWittCoordinates D (Witt.ofData (singletonPositiveProjection p hp hs)) i : ℂ) =
      Matrix.trace (D.equiv p i) := by
  let f := (Witt.evalPiStar (fun j => Matrix (Fin (D.dim j)) (Fin (D.dim j)) ℂ) i).comp
    D.equiv.toStarRingEquiv.toNonUnitalStarRingHom
  let a := ((singletonPositiveProjection p hp hs).map f).flatten
  have ha1 : a.projection= a.gram := rfl
  have ha2 : a.inverse=a.gram := rfl
  have hsq : a.gram*a.gram=a.gram := ha1 ▸ a.projection_sq
  have hh : a = positiveProjection a.gram hsq a.gram_selfAdjoint :=
    HermitianFormData.ext' ha1 rfl ha2
  change (complexWittSignature (Witt.flatten ℂ (Fin (D.dim i))
    (Witt.map (Witt.evalPiStar _ i) (Witt.map D.equiv.toStarRingEquiv.toNonUnitalStarRingHom
       (Witt.ofData (singletonPositiveProjection p hp hs))))) : ℂ) = _
  have he := DFunLike.congr_fun (Witt.map_comp D.equiv.toStarRingEquiv.toNonUnitalStarRingHom
    (Witt.evalPiStar (fun j => Matrix (Fin (D.dim j)) (Fin (D.dim j)) ℂ) i))
      (Witt.ofData (singletonPositiveProjection p hp hs))
  change Witt.map f (Witt.ofData (singletonPositiveProjection p hp hs)) =
    Witt.map (Witt.evalPiStar (fun j => Matrix (Fin (D.dim j)) (Fin (D.dim j)) ℂ) i)
      (Witt.map D.equiv.toStarRingEquiv.toNonUnitalStarRingHom
        (Witt.ofData (singletonPositiveProjection p hp hs))) at he
  rw [← he,Witt.map_ofData,Witt.flatten_ofData]
  change (complexWittSignature (Witt.ofData a) : ℂ) = _
  rw [hh,complexWittSignature_positiveProjection_trace]
  change (∑ j : Fin 1 × Fin (D.dim i), D.equiv p i j.2 j.2) = Matrix.trace (D.equiv p i)
  rw [Fintype.sum_prod_type,Fin.sum_univ_one]
  rfl

theorem finiteGroupWittCharacterIsoOfDecomposition_projection
    (D : FiniteComplexGroupRingDecomposition G) (p : MonoidAlgebra ℂ G)
    (hp : p*p=p) (hs : star p=p) :
    finiteGroupWittCharacterIsoOfDecomposition D ((1:ℂ) ⊗ₜ[ℤ] Witt.ofData (singletonPositiveProjection p hp hs)) =
      groupRingClassTrace G p := by
  rw [finiteGroupWittCharacterIsoOfDecomposition_tmul]
  simp only [one_mul]
  have h : (fun i => (finiteGroupWittCoordinates D (Witt.ofData (singletonPositiveProjection p hp hs)) i : ℂ)) =
      matrixProductTrace (fun i => Fin (D.dim i)) (D.equiv p) :=
    funext (finiteGroupWittCoordinates_projection D p hp hs)
  rw [h]
  exact matrixTraceToGroupClass_apply D.equiv.toAlgEquiv p

theorem finiteComplexGroupRingWittCharacterIso_projection [Fintype G] (p : MonoidAlgebra ℂ G)
    (hp : p*p=p) (hs : star p=p) :
    finiteComplexGroupRingWittCharacterIso G ((1:ℂ) ⊗ₜ[ℤ] Witt.ofData (singletonPositiveProjection p hp hs)) =
      groupRingClassTrace G p :=
  finiteGroupWittCharacterIsoOfDecomposition_projection (finiteComplexGroupRingDecomposition G) p hp hs

def finiteGroupWittBlockProjection (D : FiniteComplexGroupRingDecomposition G) (i : Fin D.count) :
    MonoidAlgebra ℂ G :=
  D.equiv.symm (Pi.single i (Matrix.single (0 : Fin (D.dim i)) 0 1))

theorem finiteGroupWittBlockProjection_sq (D : FiniteComplexGroupRingDecomposition G) (i : Fin D.count) :
    finiteGroupWittBlockProjection D i * finiteGroupWittBlockProjection D i =
      finiteGroupWittBlockProjection D i := by
  apply D.equiv.injective
  change D.equiv (finiteGroupWittBlockProjection D i * finiteGroupWittBlockProjection D i) =
    D.equiv (finiteGroupWittBlockProjection D i)
  rw [map_mul]
  have he : D.equiv (finiteGroupWittBlockProjection D i) =
      Pi.single i (Matrix.single (0 : Fin (D.dim i)) 0 1) := D.equiv.apply_symm_apply _
  rw [he]
  funext j
  by_cases hj : j=i
  · subst j
    simp [Matrix.single_mul_single_same]
  · simp [hj]

theorem finiteGroupWittBlockProjection_star (D : FiniteComplexGroupRingDecomposition G) (i : Fin D.count) :
    star (finiteGroupWittBlockProjection D i) = finiteGroupWittBlockProjection D i := by
  apply D.equiv.injective
  change D.equiv (star (finiteGroupWittBlockProjection D i)) =
    D.equiv (finiteGroupWittBlockProjection D i)
  rw [map_star]
  have he : D.equiv (finiteGroupWittBlockProjection D i) =
      Pi.single i (Matrix.single (0 : Fin (D.dim i)) 0 1) := D.equiv.apply_symm_apply _
  rw [he]
  funext j
  by_cases hj : j=i
  · subst j
    simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single]
  · simp [hj]

def finiteGroupWittBlockGenerator (D : FiniteComplexGroupRingDecomposition G) (i : Fin D.count) :
    Witt (MonoidAlgebra ℂ G) :=
  Witt.ofData (singletonPositiveProjection (finiteGroupWittBlockProjection D i)
    (finiteGroupWittBlockProjection_sq D i) (finiteGroupWittBlockProjection_star D i))

theorem finiteGroupWittCoordinates_blockGenerator (D : FiniteComplexGroupRingDecomposition G)
    (i : Fin D.count) : finiteGroupWittCoordinates D (finiteGroupWittBlockGenerator D i) =
      Pi.single i (1:ℤ) := by
  funext j
  have h := finiteGroupWittCoordinates_projection D (finiteGroupWittBlockProjection D i)
    (finiteGroupWittBlockProjection_sq D i) (finiteGroupWittBlockProjection_star D i) j
  change (finiteGroupWittCoordinates D (finiteGroupWittBlockGenerator D i) j : ℂ) =
    Matrix.trace (D.equiv (finiteGroupWittBlockProjection D i) j) at h
  simp only [finiteGroupWittBlockProjection,StarAlgEquiv.apply_symm_apply] at h
  by_cases hj : j=i
  · subst j
    rw [Pi.single_eq_same,Matrix.trace_single_eq_same] at h
    rw [Pi.single_eq_same]
    exact_mod_cast h
  · rw [Pi.single_eq_of_ne hj,Matrix.trace_zero] at h
    rw [Pi.single_eq_of_ne hj]
    exact_mod_cast h

theorem finiteGroupWitt_eq_sum_blockGenerator (D : FiniteComplexGroupRingDecomposition G)
    (x : Witt (MonoidAlgebra ℂ G)) :
    x = ∑ i, (finiteGroupWittCoordinates D x i) • finiteGroupWittBlockGenerator D i := by
  apply (finiteGroupWittCoordinates D).injective
  simp only [map_sum,map_zsmul,finiteGroupWittCoordinates_blockGenerator]
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

section Naturality

variable {H : Type*} [Group H] (f : G →* H)

theorem groupRingStar_single_eq {K : Type*} [Group K] (g : K) (r : ℂ) :
    star (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ (star r) := by
  ext h
  change (groupRingInvolution K (MonoidAlgebra.single g r)).coeff h = _
  rw [groupRingInvolution_apply,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single,
    Finsupp.single_apply,Finsupp.single_apply]
  by_cases he : g=h⁻¹
  · simp [he]
  · have hn : g⁻¹ ≠ h := fun h' => he (by rw [← h',inv_inv])
    simp [he,hn]

def groupRingStarHom : MonoidAlgebra ℂ G →⋆ₙ+* MonoidAlgebra ℂ H where
  __ := (MonoidAlgebra.mapDomainRingHom ℂ f).toNonUnitalRingHom
  map_star' a := by
    change MonoidAlgebra.mapDomainRingHom ℂ f (star a) =
      star (MonoidAlgebra.mapDomainRingHom ℂ f a)
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [star_add,map_add,ha,hb]
    | single g r =>
      simp [groupRingStar_single_eq,MonoidAlgebra.mapDomainRingHom,MonoidAlgebra.mapDomain_single,map_inv]

@[simp] theorem groupRingStarHom_single (g : G) (r : ℂ) :
    groupRingStarHom f (MonoidAlgebra.single g r) = MonoidAlgebra.single (f g) r :=
  MonoidAlgebra.mapDomain_single

theorem groupRingClassTrace_natural (a : MonoidAlgebra ℂ G) :
    groupRingClassTrace H (groupRingStarHom f a) =
      Finsupp.lmapDomain ℂ ℂ (ConjClasses.map f) (groupRingClassTrace G a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single g r =>
    rw [groupRingStarHom_single,groupRingClassTrace_single,groupRingClassTrace_single,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rfl

def complexWittGroupMap :
    (ℂ ⊗[ℤ] Witt (MonoidAlgebra ℂ G)) →ₗ[ℂ] (ℂ ⊗[ℤ] Witt (MonoidAlgebra ℂ H)) :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (Witt.map (groupRingStarHom f)).toIntLinearMap

@[simp] theorem complexWittGroupMap_tmul (z : ℂ) (x : Witt (MonoidAlgebra ℂ G)) :
    complexWittGroupMap f (z ⊗ₜ[ℤ] x) = z ⊗ₜ[ℤ] Witt.map (groupRingStarHom f) x := rfl

variable [Fintype G] [Fintype H]

theorem finiteComplexGroupRingWittCharacterIso_projection_natural (p : MonoidAlgebra ℂ G)
    (hp : p*p=p) (hs : star p=p) :
    finiteComplexGroupRingWittCharacterIso H
      (complexWittGroupMap f ((1:ℂ) ⊗ₜ[ℤ] Witt.ofData (singletonPositiveProjection p hp hs))) =
      Finsupp.lmapDomain ℂ ℂ (ConjClasses.map f)
        (finiteComplexGroupRingWittCharacterIso G
          ((1:ℂ) ⊗ₜ[ℤ] Witt.ofData (singletonPositiveProjection p hp hs))) := by
  rw [complexWittGroupMap_tmul,Witt.map_ofData,map_singletonPositiveProjection,
    finiteComplexGroupRingWittCharacterIso_projection,finiteComplexGroupRingWittCharacterIso_projection]
  exact groupRingClassTrace_natural f p

theorem finiteComplexGroupRingWittCharacterIso_natural (x : ℂ ⊗[ℤ] Witt (MonoidAlgebra ℂ G)) :
    finiteComplexGroupRingWittCharacterIso H (complexWittGroupMap f x) =
      Finsupp.lmapDomain ℂ ℂ (ConjClasses.map f) (finiteComplexGroupRingWittCharacterIso G x) := by
  let A := (finiteComplexGroupRingWittCharacterIso H).toLinearMap.comp (complexWittGroupMap f)
  let B := (Finsupp.lmapDomain ℂ ℂ (ConjClasses.map f)).comp (finiteComplexGroupRingWittCharacterIso G).toLinearMap
  change A x=B x
  let D := finiteComplexGroupRingDecomposition G
  have hbase (i : Fin D.count) :
      A ((1:ℂ) ⊗ₜ[ℤ] finiteGroupWittBlockGenerator D i) =
        B ((1:ℂ) ⊗ₜ[ℤ] finiteGroupWittBlockGenerator D i) :=
    finiteComplexGroupRingWittCharacterIso_projection_natural f (finiteGroupWittBlockProjection D i)
      (finiteGroupWittBlockProjection_sq D i) (finiteGroupWittBlockProjection_star D i)
  have htmul (z : ℂ) (a : Witt (MonoidAlgebra ℂ G)) : A (z ⊗ₜ[ℤ] a)=B (z ⊗ₜ[ℤ] a) := by
    have hz : z ⊗ₜ[ℤ] a = z • ((1:ℂ) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul]
    congr 1
    rw [finiteGroupWitt_eq_sum_blockGenerator D a,TensorProduct.tmul_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.tmul_smul,map_zsmul,map_zsmul,hbase]
  induction x using TensorProduct.inductionOn with
  | tmul z a => exact htmul z a
  | add a b ha hb => simp only [map_add,ha,hb]

theorem finiteComplexGroupRingWittCharacterIso_naturality :
    (finiteComplexGroupRingWittCharacterIso H).toLinearMap.comp (complexWittGroupMap f) =
      (Finsupp.lmapDomain ℂ ℂ (ConjClasses.map f)).comp
        (finiteComplexGroupRingWittCharacterIso G).toLinearMap :=
  LinearMap.ext (finiteComplexGroupRingWittCharacterIso_natural f)

end Naturality

end Novikov
