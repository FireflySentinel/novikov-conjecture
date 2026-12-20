module

public import Novikov.GroupRingCapComplex

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite Representation
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

def groupRingCapMapSupported (p q n : ℕ) (h : p+q=n) (z : freeSimplicialChain T n) :
    Rep.of (groupRingDualAction A p) ⟶ faceSupportCoverDegree P n z q :=
  Rep.ofHom ⟨{
    toFun := fun φ=>⟨groupRingCap P p q n h φ z,groupRingCap_supported P p q n h φ z⟩
    map_add' := fun φ ψ => Subtype.ext (groupRingOrbitCap_add A p q φ ψ _)
    map_smul' := fun r φ => Subtype.ext (groupRingOrbitCap_smul A p q φ r _) }, by
      intro g
      apply LinearMap.ext
      intro φ
      apply Subtype.ext
      exact groupRingOrbitCap_action A p q φ g _⟩

theorem groupRingCapMapSupported_comp (p q n : ℕ) (h : p+q=n) (z : freeSimplicialChain T n) :
    groupRingCapMapSupported P p q n h z ≫ (faceSupportCoverInclusion P n z).f q =
      groupRingCapMap P p q n h z := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  rfl

theorem faceSupportCoverInclusion_component_mono (n : ℕ) (z : freeSimplicialChain T n) (q : ℕ) :
    Mono ((faceSupportCoverInclusion P n z).f q) := by
  apply (Rep.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

abbrev groupRingCapFiniteTarget (n : ℕ) (z : freeSimplicialChain T n) :
    CochainComplex (Rep.{u} ℚ G) ℤ :=
  (faceSupportCoverChain P n z).extend (ComplexShape.embeddingUpIntLE n)

def groupRingCapFiniteInclusion (n : ℕ) (z : freeSimplicialChain T n) :
    groupRingCapFiniteTarget P n z ⟶ groupRingCapTarget A n :=
  HomologicalComplex.extendMap (faceSupportCoverInclusion P n z) (ComplexShape.embeddingUpIntLE n)

theorem groupRingCapFiniteInclusion_mono (n : ℕ) (z : freeSimplicialChain T n) (i : ℤ) :
    Mono ((groupRingCapFiniteInclusion P n z).f i) := by
  by_cases hi : i≤n
  · obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi : 0≤(n:ℤ)-i)
    have h : (ComplexShape.embeddingUpIntLE n).f q=i := by
      change (n:ℤ)-q=i
      omega
    rw [groupRingCapFiniteInclusion,HomologicalComplex.extendMap_f _ _ h]
    let _ := faceSupportCoverInclusion_component_mono P n z q
    infer_instance
  · have h0 : IsZero ((groupRingCapFiniteTarget P n z).X i) :=
      (faceSupportCoverChain P n z).isZero_extend_X (ComplexShape.embeddingUpIntLE n) i
        (fun q hq=>by change (n:ℤ)-q=i at hq; omega)
    refine ⟨fun a b _=>h0.eq_of_tgt a b⟩

def groupRingCapFiniteComponent (n : ℕ) (z : freeSimplicialChain T n) (i : ℤ) :
    (groupRingCapSource A).X i ⟶ (groupRingCapFiniteTarget P n z).X i :=
  if h : (0 ≤ i ∧ i ≤ n) then
    let p := i.toNat
    let q := (n-i).toNat
    have hp : (ComplexShape.embeddingUpIntGE 0).f p=i := by
      change (0:ℤ)+p=i
      rw [zero_add,Int.toNat_of_nonneg h.1]
    have hq : (ComplexShape.embeddingUpIntLE n).f q=i := by
      change (n:ℤ)-q=i
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h.2)]
      omega
    have hn : p+q=n := by
      have hp' : (p:ℤ)=i := Int.toNat_of_nonneg h.1
      have hq' : (q:ℤ)=n-i := Int.toNat_of_nonneg (sub_nonneg.mpr h.2)
      omega
    ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp).hom ≫
      groupRingCapMapSupported P p q n hn z ≫
      ((faceSupportCoverChain P n z).extendXIso (ComplexShape.embeddingUpIntLE n) hq).inv
  else 0

theorem conjugatedFactor {J : Type*} [Category J] {a b c a' b' c' : J}
    (ia : a' ≅ a) (ib : b' ≅ b) (ic : c' ≅ c)
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (he : f ≫ g = h) :
    (ia.hom ≫ f ≫ ib.inv) ≫ (ib.hom ≫ g ≫ ic.inv) = ia.hom ≫ h ≫ ic.inv := by
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc f g,he]

theorem groupRingCapFiniteComponent_comp (n : ℕ) (z : freeSimplicialChain T n) (i : ℤ) :
    groupRingCapFiniteComponent P n z i ≫ (groupRingCapFiniteInclusion P n z).f i =
      groupRingCapComponent P n z i := by
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · rw [groupRingCapFiniteComponent,dite_eq_left hi,groupRingCapComponent,dite_eq_left hi]
    dsimp only
    have h : (ComplexShape.embeddingUpIntLE n).f ((n-i).toNat)=i := by
      change (n:ℤ)-(n-i).toNat=i
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hi.2)]
      omega
    rw [groupRingCapFiniteInclusion,HomologicalComplex.extendMap_f _ _ h]
    have hp : (ComplexShape.embeddingUpIntGE 0).f i.toNat=i := by
      change (0:ℤ)+i.toNat=i
      rw [zero_add,Int.toNat_of_nonneg hi.1]
    have hn : i.toNat+((n:ℤ)-i).toNat=n := by omega
    exact conjugatedFactor
      ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp)
      ((faceSupportCoverChain P n z).extendXIso (ComplexShape.embeddingUpIntLE n) h)
      ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n) h)
      _ _ _ (groupRingCapMapSupported_comp P _ _ _ hn z)
  · rw [groupRingCapFiniteComponent,dite_eq_right hi,groupRingCapComponent,dite_eq_right hi,zero_comp]

theorem groupRingCapFiniteComponent_comm (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0) (i j : ℤ) (hij : j=i+1) :
    groupRingCapFiniteComponent P n z i ≫ (groupRingCapFiniteTarget P n z).d i j =
      (groupRingCapSource A).d i j ≫ groupRingCapFiniteComponent P n z j := by
  let _ := groupRingCapFiniteInclusion_mono P n z j
  apply (cancel_mono ((groupRingCapFiniteInclusion P n z).f j)).mp
  rw [Category.assoc,← (groupRingCapFiniteInclusion P n z).comm,← Category.assoc,
    groupRingCapFiniteComponent_comp,Category.assoc,groupRingCapFiniteComponent_comp]
  exact groupRingCapComponent_comm P n z hz i j hij

def groupRingCapFiniteMap (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0) :
    groupRingCapSource A ⟶ groupRingCapFiniteTarget P n z where
  f := groupRingCapFiniteComponent P n z
  comm' i j hij := groupRingCapFiniteComponent_comm P n z hz i j (by simpa [eq_comm] using hij)

theorem groupRingCapComplexMap_factor (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0) :
    groupRingCapComplexMap P n z hz = groupRingCapFiniteMap P n z hz ≫ groupRingCapFiniteInclusion P n z := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact (groupRingCapFiniteComponent_comp P n z i).symm

end Novikov
