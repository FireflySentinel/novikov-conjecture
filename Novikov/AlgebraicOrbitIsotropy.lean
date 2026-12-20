module

public import Novikov.RelativeAssemblyBar
public import Novikov.FiniteComplexGroupRingWittCharacterIso

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical TensorProduct

namespace Novikov

universe u

variable {G : Type u} [Group G] (K : Subgroup G)

abbrev orbitBase : AlgebraicTransport.Obj G (G ⧸ K) := ⟨((1:G) : G ⧸ K)⟩

def algebraicSubgroupRingMap : MonoidAlgebra ℂ K →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapDomainRingHom ℂ K.subtype

theorem algebraicSubgroupRingMap_injective :
    Function.Injective (algebraicSubgroupRingMap K) := by
  intro a b h
  apply MonoidAlgebra.coeffLinearEquiv ℂ |>.injective
  exact Finsupp.mapDomain_injective Subtype.val_injective (congrArg MonoidAlgebra.coeff h)

theorem algebraicSubgroupRingMap_star (a : MonoidAlgebra ℂ K) :
    algebraicSubgroupRingMap K (star a) = star (algebraicSubgroupRingMap K a) :=
  map_star (groupRingStarHom K.subtype) a

theorem algebraicSubgroupRingMap_support (a : MonoidAlgebra ℂ K) :
    AlgebraicTransport.Matches (orbitBase K).point (orbitBase K).point (algebraicSubgroupRingMap K a) := by
  intro g hg
  have hg' : g ∉ K := fun h => hg (show g ∈ MulAction.stabilizer G (orbitBase K).point from
    (MulAction.stabilizer_quotient K).symm ▸ h)
  change (Finsupp.mapDomain (fun x : K => (x:G)) a.coeff) g = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  exact fun ⟨k,hk⟩ => hg' (hk ▸ k.property)

theorem algebraicSubgroupRingMap_surjective (a : orbitBase K ⟶ orbitBase K) :
    ∃ b : MonoidAlgebra ℂ K, algebraicSubgroupRingMap K b = a.val := by
  let b := MonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun x : K => (x:G)) a.val.coeff
    Subtype.val_injective.injOn)
  refine ⟨b,?_⟩
  apply MonoidAlgebra.coeffLinearEquiv ℂ |>.injective
  change Finsupp.mapDomain (fun x : K => (x:G))
    (Finsupp.comapDomain (fun x : K => (x:G)) a.val.coeff _) = a.val.coeff
  apply Finsupp.mapDomain_comapDomain _ Subtype.val_injective
  intro g hg
  have hg' : g ∈ K := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hg) (a.property g (fun he => hn
      ((MulAction.stabilizer_quotient K) ▸ (show g ∈ MulAction.stabilizer G (orbitBase K).point from he))))
  exact ⟨⟨g,hg'⟩,rfl⟩

def algebraicOrbitIsotropyFunctor :
    SingleObj (MonoidAlgebra ℂ K) ⥤ AlgebraicTransport.Obj G (G ⧸ K) where
  obj _ := orbitBase K
  map a := ⟨algebraicSubgroupRingMap K a,algebraicSubgroupRingMap_support K a⟩
  map_id _ := Subtype.ext (map_one _)
  map_comp _ _ := Subtype.ext (map_mul _ _ _)

instance : (algebraicOrbitIsotropyFunctor K).Additive where
  map_add {_ _} _ _ := Subtype.ext (map_add _ _ _)

instance : (algebraicOrbitIsotropyFunctor K).Faithful where
  map_injective h := algebraicSubgroupRingMap_injective K (congrArg Subtype.val h)

instance : (algebraicOrbitIsotropyFunctor K).Full where
  map_surjective f := by
    obtain ⟨b,hb⟩ := algebraicSubgroupRingMap_surjective K f
    exact ⟨b,Subtype.ext hb⟩

theorem algebraicOrbitIsotropyFunctor_adjoint {X Y : SingleObj (MonoidAlgebra ℂ K)}
    (f : X ⟶ Y) :
    (algebraicOrbitIsotropyFunctor K).map ((singleObjAdjointData _).adj X Y f) =
      AlgebraicTransport.adjoint ((algebraicOrbitIsotropyFunctor K).map f) :=
  Subtype.ext (algebraicSubgroupRingMap_star K f)


def algebraicOrbitRepresentativeIso (t : AlgebraicTransport.Obj G (G ⧸ K)) : orbitBase K ≅ t :=
  if h : t = orbitBase K then (Iso.refl _).trans (eqToIso h.symm) else
    algebraicArrowIso (chosenOrbitLabel (orbitBase K).point t.point)
      (chosenOrbitLabel_smul (orbitBase K).point t.point)

@[simp] theorem algebraicOrbitRepresentativeIso_self :
    algebraicOrbitRepresentativeIso K (orbitBase K) = Iso.refl _ := by
  simp [algebraicOrbitRepresentativeIso]

theorem algebraicOrbitRepresentativeIso_unitary (t : AlgebraicTransport.Obj G (G ⧸ K)) :
    AlgebraicTransport.adjoint (algebraicOrbitRepresentativeIso K t).hom =
      (algebraicOrbitRepresentativeIso K t).inv := by
  by_cases h : t = orbitBase K
  · subst t
    rw [algebraicOrbitRepresentativeIso_self]
    exact Subtype.ext (star_one (MonoidAlgebra ℂ G))
  · simp only [algebraicOrbitRepresentativeIso,dite_eq_right h]
    rfl

def algebraicOrbitIsotropyLMap (n : ℤ) :
    RingProjectiveL (MonoidAlgebra ℂ K) n →+ AlgebraicTransportProjectiveL G (G ⧸ K) n :=
  projectiveSymmetricLMap (algebraicOrbitIsotropyFunctor K) (singleObjAdjointData _)
    (algebraicAdjointData G (G ⧸ K)) (fun f => algebraicOrbitIsotropyFunctor_adjoint K f) n

set_option backward.isDefEq.respectTransparency false in
def algebraicOrbitIsotropyInverse :
    AlgebraicTransport.Obj G (G ⧸ K) ⥤ SingleObj (MonoidAlgebra ℂ K) where
  obj _ := SingleObj.star _
  map {t u} f := (algebraicOrbitIsotropyFunctor K).preimage
    ((algebraicOrbitRepresentativeIso K t).hom ≫ f ≫ (algebraicOrbitRepresentativeIso K u).inv)
  map_id t := by
    apply (algebraicOrbitIsotropyFunctor K).map_injective
    rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
    change (algebraicOrbitRepresentativeIso K t).hom ≫ 𝟙 t ≫ (algebraicOrbitRepresentativeIso K t).inv = 𝟙 (orbitBase K)
    simp
  map_comp {t u v} f g := by
    apply (algebraicOrbitIsotropyFunctor K).map_injective
    rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
    change (algebraicOrbitRepresentativeIso K t).hom ≫ (f ≫ g) ≫ (algebraicOrbitRepresentativeIso K v).inv =
      ((algebraicOrbitRepresentativeIso K t).hom ≫ f ≫ (algebraicOrbitRepresentativeIso K u).inv) ≫
        ((algebraicOrbitRepresentativeIso K u).hom ≫ g ≫ (algebraicOrbitRepresentativeIso K v).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem algebraicOrbitIsotropyInverse_map {t u : AlgebraicTransport.Obj G (G ⧸ K)} (f : t ⟶ u) :
    (algebraicOrbitIsotropyFunctor K).map ((algebraicOrbitIsotropyInverse K).map f) =
      (algebraicOrbitRepresentativeIso K t).hom ≫ f ≫ (algebraicOrbitRepresentativeIso K u).inv :=
  (algebraicOrbitIsotropyFunctor K).map_preimage _

instance algebraicOrbitIsotropyInverse_additive : (algebraicOrbitIsotropyInverse K).Additive where
  map_add {_ _} f g := by
    apply (algebraicOrbitIsotropyFunctor K).map_injective
    rw [algebraicOrbitIsotropyInverse_map, Functor.map_add, algebraicOrbitIsotropyInverse_map, algebraicOrbitIsotropyInverse_map,
      CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.comp_add]
    rfl

theorem algebraicOrbit_adjoint_comp {t u v : AlgebraicTransport.Obj G (G ⧸ K)}
    (f : t ⟶ u) (h : u ⟶ v) :
    AlgebraicTransport.adjoint (f ≫ h) =
      AlgebraicTransport.adjoint h ≫ AlgebraicTransport.adjoint f :=
  Subtype.ext (star_mul _ _)

theorem algebraicOrbit_adjoint_adjoint {t u : AlgebraicTransport.Obj G (G ⧸ K)} (f : t ⟶ u) :
    AlgebraicTransport.adjoint (AlgebraicTransport.adjoint f) = f :=
  Subtype.ext (star_star _)

theorem algebraicOrbitIsotropyInverse_adjoint {t u : AlgebraicTransport.Obj G (G ⧸ K)} (f : t ⟶ u) :
    (algebraicOrbitIsotropyInverse K).map (AlgebraicTransport.adjoint f) =
      (singleObjAdjointData (MonoidAlgebra ℂ K)).adj
        ((algebraicOrbitIsotropyInverse K).obj t) ((algebraicOrbitIsotropyInverse K).obj u) ((algebraicOrbitIsotropyInverse K).map f) := by
  apply (algebraicOrbitIsotropyFunctor K).map_injective
  rw [algebraicOrbitIsotropyInverse_map, algebraicOrbitIsotropyFunctor_adjoint, algebraicOrbitIsotropyInverse_map]
  change (algebraicOrbitRepresentativeIso K u).hom ≫ AlgebraicTransport.adjoint f ≫ (algebraicOrbitRepresentativeIso K t).inv =
    AlgebraicTransport.adjoint ((algebraicOrbitRepresentativeIso K t).hom ≫ f ≫ (algebraicOrbitRepresentativeIso K u).inv)
  rw [algebraicOrbit_adjoint_comp, algebraicOrbit_adjoint_comp, algebraicOrbitRepresentativeIso_unitary]
  rw [← algebraicOrbitRepresentativeIso_unitary K u, algebraicOrbit_adjoint_adjoint]
  simp only [Category.assoc]

theorem algebraicOrbitIsotropyInverse_comp :
    algebraicOrbitIsotropyFunctor K ⋙ algebraicOrbitIsotropyInverse K =
      𝟭 (SingleObj (MonoidAlgebra ℂ K)) := by
  fapply CategoryTheory.Functor.ext
  · intro X
    exact Subsingleton.elim _ _
  · intro X Y f
    cases X
    cases Y
    change (algebraicOrbitIsotropyInverse K).map ((algebraicOrbitIsotropyFunctor K).map f) =
      eqToHom (rfl : SingleObj.star _ = SingleObj.star _) ≫ f ≫ eqToHom (rfl : SingleObj.star _ = SingleObj.star _)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply (algebraicOrbitIsotropyFunctor K).map_injective
    rw [algebraicOrbitIsotropyInverse_map]
    change (algebraicOrbitRepresentativeIso K (orbitBase K)).hom ≫ (algebraicOrbitIsotropyFunctor K).map f ≫
      (algebraicOrbitRepresentativeIso K (orbitBase K)).inv = (algebraicOrbitIsotropyFunctor K).map f
    rw [algebraicOrbitRepresentativeIso_self]
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    exact Category.comp_id _

def algebraicOrbitIsotropyCompInverseIso :
    algebraicOrbitIsotropyInverse K ⋙ algebraicOrbitIsotropyFunctor K ≅ 𝟭 (AlgebraicTransport.Obj G (G ⧸ K)) :=
  NatIso.ofComponents (algebraicOrbitRepresentativeIso K) (by
    intro t u f
    change (algebraicOrbitIsotropyFunctor K).map ((algebraicOrbitIsotropyInverse K).map f) ≫
      (algebraicOrbitRepresentativeIso K u).hom = (algebraicOrbitRepresentativeIso K t).hom ≫ f
    rw [algebraicOrbitIsotropyInverse_map]
    change ((algebraicOrbitRepresentativeIso K t).hom ≫ f ≫ (algebraicOrbitRepresentativeIso K u).inv) ≫
      (algebraicOrbitRepresentativeIso K u).hom = (algebraicOrbitRepresentativeIso K t).hom ≫ f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

def algebraicOrbitIsotropyInverseLMap (n : ℤ) :
    AlgebraicTransportProjectiveL G (G ⧸ K) n →+
      RingProjectiveL (MonoidAlgebra ℂ K) n :=
  projectiveSymmetricLMap (algebraicOrbitIsotropyInverse K) (algebraicAdjointData G (G ⧸ K))
    (singleObjAdjointData _) (fun f => algebraicOrbitIsotropyInverse_adjoint K f) n

theorem algebraicOrbitIsotropyLMap_leftInv (n : ℤ) :
    (algebraicOrbitIsotropyInverseLMap K n).comp (algebraicOrbitIsotropyLMap K n) =
      AddMonoidHom.id (RingProjectiveL (MonoidAlgebra ℂ K) n) := by
  let F := algebraicOrbitIsotropyFunctor K
  let I := algebraicOrbitIsotropyInverse K
  let d := singleObjAdjointData (MonoidAlgebra ℂ K)
  let d' := algebraicAdjointData G (G ⧸ K)
  have hF : ∀ {X Y : SingleObj (MonoidAlgebra ℂ K)}
    (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => algebraicOrbitIsotropyFunctor_adjoint K f
  have hK : ∀ {X Y : AlgebraicTransport.Obj G (G ⧸ K)} (f : X ⟶ Y),
    I.map (d'.adj X Y f) = d.adj (I.obj X) (I.obj Y) (I.map f) :=
    fun f => algebraicOrbitIsotropyInverse_adjoint K f
  let : F.Additive := inferInstanceAs (algebraicOrbitIsotropyFunctor K).Additive
  let : I.Additive := inferInstanceAs (algebraicOrbitIsotropyInverse K).Additive
  have hc := projectiveSymmetricLMap_comp d F I d' d hF hK n
  have he := projectiveSymmetricLMap_congr d (algebraicOrbitIsotropyInverse_comp K) d
    (compAdjointCompatible d F I d' d hF hK) (idAdjointCompatible d) n
  exact hc.symm.trans (he.trans (projectiveSymmetricLMap_id d n))

theorem algebraicOrbitIsotropyLMap_rightInv (n : ℤ) :
    (algebraicOrbitIsotropyLMap K n).comp (algebraicOrbitIsotropyInverseLMap K n) =
      AddMonoidHom.id (AlgebraicTransportProjectiveL G (G ⧸ K) n) := by
  let F := algebraicOrbitIsotropyFunctor K
  let I := algebraicOrbitIsotropyInverse K
  let d := singleObjAdjointData (MonoidAlgebra ℂ K)
  let d' := algebraicAdjointData G (G ⧸ K)
  have hF : ∀ {X Y : SingleObj (MonoidAlgebra ℂ K)}
    (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => algebraicOrbitIsotropyFunctor_adjoint K f
  have hK : ∀ {X Y : AlgebraicTransport.Obj G (G ⧸ K)} (f : X ⟶ Y),
    I.map (d'.adj X Y f) = d.adj (I.obj X) (I.obj Y) (I.map f) :=
    fun f => algebraicOrbitIsotropyInverse_adjoint K f
  let : F.Additive := inferInstanceAs (algebraicOrbitIsotropyFunctor K).Additive
  let : I.Additive := inferInstanceAs (algebraicOrbitIsotropyInverse K).Additive
  have hc := projectiveSymmetricLMap_comp d' I F d d' hK hF n
  have he := projectiveSymmetricLMap_unitaryNatIso (I⋙F) (𝟭 (AlgebraicTransport.Obj G (G ⧸ K)))
    (algebraicOrbitIsotropyCompInverseIso K) d' d' (compAdjointCompatible d' I F d d' hK hF)
    (idAdjointCompatible d') (algebraicOrbitRepresentativeIso_unitary K) n
  exact hc.symm.trans (he.trans (projectiveSymmetricLMap_id d' n))

def algebraicOrbitIsotropyLGroupEquiv (n : ℤ) :
    RingProjectiveL (MonoidAlgebra ℂ K) n ≃+
      AlgebraicTransportProjectiveL G (G ⧸ K) n where
  toFun := algebraicOrbitIsotropyLMap K n
  invFun := algebraicOrbitIsotropyInverseLMap K n
  map_add' := map_add _
  left_inv x := DFunLike.congr_fun (algebraicOrbitIsotropyLMap_leftInv K n) x
  right_inv x := DFunLike.congr_fun (algebraicOrbitIsotropyLMap_rightInv K n) x

section OrbitMap

variable {K} {L : Subgroup G} (f : (G ⧸ K) →[G] (G ⧸ L))

def algebraicOrbitMapLabel : G := (f (orbitBase K).point).out

theorem algebraicOrbitMapLabel_coset :
    ((algebraicOrbitMapLabel f : G) : G ⧸ L) = f (orbitBase K).point :=
  Quotient.out_eq _

theorem algebraicOrbitMapLabel_conj_mem (k : K) :
    (algebraicOrbitMapLabel f)⁻¹ * k.val * algebraicOrbitMapLabel f ∈ L := by
  have hk : k.val • (orbitBase K).point = (orbitBase K).point := by
    change k.val ∈ MulAction.stabilizer G ((1:G) : G ⧸ K)
    rw [MulAction.stabilizer_quotient]
    exact k.property
  have h : k.val • ((algebraicOrbitMapLabel f : G) : G ⧸ L) =
      ((algebraicOrbitMapLabel f : G) : G ⧸ L) := by
    rw [algebraicOrbitMapLabel_coset,←map_smul,hk]
  rw [MulAction.Quotient.smul_coe,smul_eq_mul] at h
  have hh := (QuotientGroup.eq (s:=L)).mp h.symm
  simpa only [mul_assoc] using hh

def algebraicOrbitMapSubgroupHom : K →* L where
  toFun k := ⟨(algebraicOrbitMapLabel f)⁻¹ * k.val * algebraicOrbitMapLabel f,
    algebraicOrbitMapLabel_conj_mem f k⟩
  map_one' := Subtype.ext (by simp)
  map_mul' k h := Subtype.ext (by simp [mul_assoc])

def algebraicOrbitMapGroupRingHom : MonoidAlgebra ℂ K →+* MonoidAlgebra ℂ L :=
  MonoidAlgebra.mapDomainRingHom ℂ (algebraicOrbitMapSubgroupHom f)

theorem algebraicOrbitMapGroupRingHom_star (a : MonoidAlgebra ℂ K) :
    algebraicOrbitMapGroupRingHom f (star a) = star (algebraicOrbitMapGroupRingHom f a) :=
  map_star (groupRingStarHom (algebraicOrbitMapSubgroupHom f)) a

def algebraicOrbitMapBaseIso :
    (AlgebraicTransport.mapObjects f).obj (orbitBase K) ≅ orbitBase L :=
  algebraicArrowIso (algebraicOrbitMapLabel f)⁻¹ (by
    change (algebraicOrbitMapLabel f)⁻¹ • f (orbitBase K).point = (orbitBase L).point
    rw [←algebraicOrbitMapLabel_coset]
    change (algebraicOrbitMapLabel f)⁻¹ •
      ((algebraicOrbitMapLabel f : G) : G ⧸ L) = ((1:G) : G ⧸ L)
    rw [MulAction.Quotient.smul_coe,smul_eq_mul,inv_mul_cancel])

theorem algebraicOrbitMapBaseIso_unitary :
    AlgebraicTransport.adjoint (algebraicOrbitMapBaseIso f).hom = (algebraicOrbitMapBaseIso f).inv := rfl

theorem algebraicOrbitMapGroupRing_conj (a : MonoidAlgebra ℂ K) :
    MonoidAlgebra.single (algebraicOrbitMapLabel f)⁻¹ (1:ℂ) * algebraicSubgroupRingMap K a =
      algebraicSubgroupRingMap L (algebraicOrbitMapGroupRingHom f a) *
        MonoidAlgebra.single (algebraicOrbitMapLabel f)⁻¹ (1:ℂ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,mul_add,add_mul,ha,hb]
  | single k r =>
    change MonoidAlgebra.single (algebraicOrbitMapLabel f)⁻¹ (1:ℂ) * groupRingStarHom K.subtype (MonoidAlgebra.single k r) =
      groupRingStarHom L.subtype (groupRingStarHom (algebraicOrbitMapSubgroupHom f) (MonoidAlgebra.single k r)) *
        MonoidAlgebra.single (algebraicOrbitMapLabel f)⁻¹ (1:ℂ)
    rw [groupRingStarHom_single,groupRingStarHom_single,groupRingStarHom_single]
    rw [MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single]
    simp [algebraicOrbitMapSubgroupHom,mul_assoc]

def algebraicOrbitMapIsotropyIso :
    algebraicOrbitIsotropyFunctor K ⋙ AlgebraicTransport.mapObjects f ≅
      ringFunctor (algebraicOrbitMapGroupRingHom f) ⋙ algebraicOrbitIsotropyFunctor L :=
  NatIso.ofComponents (fun _ => algebraicOrbitMapBaseIso f)
    fun {_ _} a => Subtype.ext (algebraicOrbitMapGroupRing_conj f a)

theorem algebraicOrbitMapIsotropyIso_unitary (x : SingleObj (MonoidAlgebra ℂ K)) :
    AlgebraicTransport.adjoint ((algebraicOrbitMapIsotropyIso f).hom.app x) =
      (algebraicOrbitMapIsotropyIso f).inv.app x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem algebraicOrbitIsotropyLMap_natural (q : ℤ) :
    (algebraicTransportLMap G (G ⧸ K) f q).comp (algebraicOrbitIsotropyLMap K q) =
      (algebraicOrbitIsotropyLMap L q).comp
        (projectiveRingLMap (algebraicOrbitMapGroupRingHom f) (algebraicOrbitMapGroupRingHom_star f) q) := by
  let F := algebraicOrbitIsotropyFunctor K
  let M := AlgebraicTransport.mapObjects f
  let N := ringFunctor (algebraicOrbitMapGroupRingHom f)
  let U := algebraicOrbitIsotropyFunctor L
  let d := singleObjAdjointData (MonoidAlgebra ℂ K)
  let e := algebraicAdjointData G (G ⧸ K)
  let d' := singleObjAdjointData (MonoidAlgebra ℂ L)
  let e' := algebraicAdjointData G (G ⧸ L)
  let hF : ∀ {X Y} (a : X ⟶ Y), F.map (d.adj X Y a) = e.adj (F.obj X) (F.obj Y) (F.map a) :=
    fun a => algebraicOrbitIsotropyFunctor_adjoint K a
  let hM : ∀ {X Y} (a : X ⟶ Y), M.map (e.adj X Y a) = e'.adj (M.obj X) (M.obj Y) (M.map a) :=
    fun _ => Subtype.ext rfl
  let hN : ∀ {X Y} (a : X ⟶ Y), N.map (d.adj X Y a) = d'.adj (N.obj X) (N.obj Y) (N.map a) :=
    fun a => algebraicOrbitMapGroupRingHom_star f a
  let hU : ∀ {X Y} (a : X ⟶ Y), U.map (d'.adj X Y a) = e'.adj (U.obj X) (U.obj Y) (U.map a) :=
    fun a => algebraicOrbitIsotropyFunctor_adjoint L a
  change (projectiveSymmetricLMap M e e' hM q).comp (projectiveSymmetricLMap F d e hF q) =
    (projectiveSymmetricLMap U d' e' hU q).comp (projectiveSymmetricLMap N d d' hN q)
  rw [←projectiveSymmetricLMap_comp d F M e e' hF hM q,
    ←projectiveSymmetricLMap_comp d N U d' e' hN hU q]
  exact projectiveSymmetricLMap_unitaryNatIso (F⋙M) (N⋙U) (algebraicOrbitMapIsotropyIso f)
    d e' (compAdjointCompatible d F M e e' hF hM)
    (compAdjointCompatible d N U d' e' hN hU) (algebraicOrbitMapIsotropyIso_unitary f) q

theorem algebraicOrbitIsotropyInverseLMap_natural (q : ℤ) :
    (algebraicOrbitIsotropyInverseLMap L q).comp (algebraicTransportLMap G (G ⧸ K) f q) =
      (projectiveRingLMap (algebraicOrbitMapGroupRingHom f) (algebraicOrbitMapGroupRingHom_star f) q).comp
        (algebraicOrbitIsotropyInverseLMap K q) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (algebraicOrbitIsotropyLGroupEquiv K q).surjective x
  change algebraicOrbitIsotropyInverseLMap L q
    (algebraicTransportLMap G (G ⧸ K) f q (algebraicOrbitIsotropyLMap K q y)) =
    projectiveRingLMap (algebraicOrbitMapGroupRingHom f) (algebraicOrbitMapGroupRingHom_star f) q
      (algebraicOrbitIsotropyInverseLMap K q (algebraicOrbitIsotropyLMap K q y))
  have h := DFunLike.congr_fun (algebraicOrbitIsotropyLMap_natural f q) y
  change algebraicTransportLMap G (G ⧸ K) f q (algebraicOrbitIsotropyLMap K q y) =
    algebraicOrbitIsotropyLMap L q (projectiveRingLMap (algebraicOrbitMapGroupRingHom f)
      (algebraicOrbitMapGroupRingHom_star f) q y) at h
  rw [h]
  exact (DFunLike.congr_fun (algebraicOrbitIsotropyLMap_leftInv L q) _).trans
    (congrArg (projectiveRingLMap (algebraicOrbitMapGroupRingHom f) (algebraicOrbitMapGroupRingHom_star f) q)
      (DFunLike.congr_fun (algebraicOrbitIsotropyLMap_leftInv K q) y).symm)

end OrbitMap

end Novikov
