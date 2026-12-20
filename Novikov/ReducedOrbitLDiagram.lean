module

public import Novikov.ReducedTransportCoefficient
public import Novikov.TransportCoefficientComposition

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A : Type} [Group G] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]
variable {S T U : Type} [MulAction G S] [MulAction G T] [MulAction G U]

theorem rationalTransportLMap_id (n : ℤ) :
    rationalTransportLMap α (MulActionHom.id G : S →[G] S) n=LinearMap.id := by
  apply TensorProduct.ext'
  intro q x
  change q ⊗ₜ[ℤ] transportLMap α (MulActionHom.id G) n x=q ⊗ₜ[ℤ] x
  rw [transportLMap_id]
  rfl

theorem rationalTransportLMap_comp (f : S →[G] T) (g : T →[G] U) (n : ℤ) :
    rationalTransportLMap α (g.comp f) n=(rationalTransportLMap α g n).comp (rationalTransportLMap α f n) := by
  apply TensorProduct.ext'
  intro q x
  change q ⊗ₜ[ℤ] transportLMap α (g.comp f) n x=q ⊗ₜ[ℤ] transportLMap α g n (transportLMap α f n x)
  rw [transportLMap_comp]
  rfl

section Reduced

variable {D : Type} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ G D) [β.PreservesStar]

theorem reducedTransportLMap_id (n : ℤ) :
    reducedTransportLMap β (MulActionHom.id G : S →[G] S) n=LinearMap.id := by
  ext x
  change rationalTransportLMap (cstarUnitizationAction β) (MulActionHom.id G) n x.val=x.val
  rw [rationalTransportLMap_id]
  rfl

theorem reducedTransportLMap_comp (f : S →[G] T) (g : T →[G] U) (n : ℤ) :
    reducedTransportLMap β (g.comp f) n=(reducedTransportLMap β g n).comp (reducedTransportLMap β f n) := by
  ext x
  change rationalTransportLMap (cstarUnitizationAction β) (g.comp f) n x.val=
    rationalTransportLMap (cstarUnitizationAction β) g n (rationalTransportLMap (cstarUnitizationAction β) f n x.val)
  rw [rationalTransportLMap_comp]
  rfl

def reducedOrbitLDiagram (n : ℤ) : Orbit G ⥤ AddCommGrpCat where
  obj K := AddCommGrpCat.of (ReducedTransportRationalL (S:=G ⧸ K.subgroup) β n)
  map f := AddCommGrpCat.ofHom (reducedTransportLMap β f n).toAddMonoidHom
  map_id K := by
    change AddCommGrpCat.ofHom (reducedTransportLMap β (MulActionHom.id G : (G ⧸ K.subgroup) →[G] _) n).toAddMonoidHom=_
    rw [reducedTransportLMap_id]
    rfl
  map_comp {K L M} f g := by
    change AddCommGrpCat.ofHom (reducedTransportLMap β (g.comp f) n).toAddMonoidHom=_
    rw [reducedTransportLMap_comp]
    rfl

end Reduced


section CoefficientFunctor

variable {A₀ A₁ A₂ : Type} [CStarAlgebra A₀] [CStarAlgebra A₁] [CStarAlgebra A₂]
    (a : IsometricAction ℂ G A₀) (b : IsometricAction ℂ G A₁)
    (c : IsometricAction ℂ G A₂) [a.PreservesStar] [b.PreservesStar] [c.PreservesStar]
    (f : A₀ →⋆ₐ[ℂ] A₁) (hf : ∀ g x, f (a g x) = b g (f x))
    (k : A₁ →⋆ₐ[ℂ] A₂) (hk : ∀ g x, k (b g x) = c g (k x))

theorem rationalTransportCoefficientLMap_comp (n : ℤ) :
    (rationalTransportCoefficientLMap (S:=S) b c k hk n).comp
      (rationalTransportCoefficientLMap (S:=S) a b f hf n) =
    rationalTransportCoefficientLMap (S:=S) a c (k.comp f)
      (coefficientCompositeEquivariant a b c f hf k hk) n := by
  apply TensorProduct.ext'
  intro q x
  exact congrArg (fun z => q ⊗ₜ[ℤ] z) (DFunLike.congr_fun
    (transportCoefficientLMap_comp (S:=S) a b c f hf k hk n) x)

theorem rationalTransportCoefficientLMap_id (n : ℤ) :
    rationalTransportCoefficientLMap (S:=S) a a (StarAlgHom.id ℂ A₀) (fun _ _ => rfl) n =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro q x
  exact congrArg (fun z => q ⊗ₜ[ℤ] z)
    (DFunLike.congr_fun (transportCoefficientLMap_id (S:=S) a n) x)

theorem rationalTransportCoefficientLMap_congr {f₁ f₂ : A₀ →⋆ₐ[ℂ] A₁}
    (h₁ : ∀ g x, f₁ (a g x) = b g (f₁ x))
    (h₂ : ∀ g x, f₂ (a g x) = b g (f₂ x)) (e : f₁ = f₂) (n : ℤ) :
    rationalTransportCoefficientLMap (S:=S) a b f₁ h₁ n =
      rationalTransportCoefficientLMap (S:=S) a b f₂ h₂ n := by
  subst f₂
  rfl

end CoefficientFunctor

section ReducedCoefficient

variable {A₀ A₁ A₂ : Type}
    [NonUnitalCStarAlgebra A₀] [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (a : IsometricAction ℂ G A₀) (b : IsometricAction ℂ G A₁)
    (c : IsometricAction ℂ G A₂) [a.PreservesStar] [b.PreservesStar] [c.PreservesStar]
    (f : A₀ →⋆ₙₐ[ℂ] A₁) (hf : ∀ g x, f (a g x) = b g (f x))
    (k : A₁ →⋆ₙₐ[ℂ] A₂) (hk : ∀ g x, k (b g x) = c g (k x))

theorem unitizationStarMap_fst_snd (x : Unitization ℂ A₀) :
    (Unitization.starMap f x).fst = x.fst ∧
      (Unitization.starMap f x).snd = f x.snd := by
  induction x using Unitization.ind with
  | inl_add_inr r x =>
    constructor <;> simp [Unitization.algebraMap_eq_inl]

include hf in
theorem unitizationCoefficientMap_equivariant (g : G) (x : Unitization ℂ A₀) :
    Unitization.starMap f (cstarUnitizationAction a g x) =
      cstarUnitizationAction b g (Unitization.starMap f x) := by
  apply Unitization.ext
  · change (Unitization.starMap f (cstarUnitizationActionHom a g x)).fst =
      (cstarUnitizationActionHom b g (Unitization.starMap f x)).fst
    rw [(unitizationStarMap_fst_snd f _).1, cstarUnitizationActionHom_fst,
      cstarUnitizationActionHom_fst, (unitizationStarMap_fst_snd f _).1]
  · change (Unitization.starMap f (cstarUnitizationActionHom a g x)).snd =
      (cstarUnitizationActionHom b g (Unitization.starMap f x)).snd
    rw [(unitizationStarMap_fst_snd f _).2, cstarUnitizationActionHom_snd,
      cstarUnitizationActionHom_snd, (unitizationStarMap_fst_snd f _).2, hf]

theorem unitizationCoefficientMap_augmentation :
    (transportUnitizationAugmentation (A:=A₁)).comp (Unitization.starMap f) =
      transportUnitizationAugmentation (A:=A₀) := by
  ext x
  exact (unitizationStarMap_fst_snd f x).1

def unitizationTransportCoefficientLMap (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction a) n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction b) n) :=
  rationalTransportCoefficientLMap (cstarUnitizationAction a) (cstarUnitizationAction b)
    (Unitization.starMap f) (unitizationCoefficientMap_equivariant a b f hf) n

theorem unitizationTransportCoefficientLMap_aug (n : ℤ) :
    (transportAugmentationLMap (S:=S) b n).comp
      (unitizationTransportCoefficientLMap (S:=S) a b f hf n) =
      transportAugmentationLMap (S:=S) a n := by
  unfold transportAugmentationLMap unitizationTransportCoefficientLMap
  rw [rationalTransportCoefficientLMap_comp]
  exact rationalTransportCoefficientLMap_congr (cstarUnitizationAction a)
    (AlgebraicTransport.trivialAction (G:=G)) _ _
    (unitizationCoefficientMap_augmentation f) n

def reducedTransportCoefficientLMap (n : ℤ) :
    ReducedTransportRationalL (S:=S) a n →ₗ[ℤ] ReducedTransportRationalL (S:=S) b n :=
  (unitizationTransportCoefficientLMap (S:=S) a b f hf n).restrict (fun x hx => by
    change transportAugmentationLMap (S:=S) b n
      (unitizationTransportCoefficientLMap (S:=S) a b f hf n x) = 0
    have h := DFunLike.congr_fun (unitizationTransportCoefficientLMap_aug (S:=S) a b f hf n) x
    exact h.trans hx)

theorem reducedTransportCoefficientLMap_natural (m : S →[G] T) (n : ℤ) :
    (reducedTransportLMap b m n).comp (reducedTransportCoefficientLMap (S:=S) a b f hf n) =
      (reducedTransportCoefficientLMap (S:=T) a b f hf n).comp (reducedTransportLMap a m n) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (rationalTransportCoefficientLMap_natural (cstarUnitizationAction a)
    (cstarUnitizationAction b) (Unitization.starMap f)
      (unitizationCoefficientMap_equivariant a b f hf) m n) x.val

theorem reducedTransportCoefficientLMap_id (n : ℤ) :
    reducedTransportCoefficientLMap (S:=S) a a (NonUnitalStarAlgHom.id ℂ A₀)
      (fun _ _ => rfl) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change unitizationTransportCoefficientLMap (S:=S) a a (NonUnitalStarAlgHom.id ℂ A₀)
      (fun _ _ => rfl) n x.val = x.val
  unfold unitizationTransportCoefficientLMap
  have h := rationalTransportCoefficientLMap_congr (S:=S) (cstarUnitizationAction a)
    (cstarUnitizationAction a) (unitizationCoefficientMap_equivariant a a (NonUnitalStarAlgHom.id ℂ A₀)
      (fun _ _ => rfl)) (fun _ _ => rfl) (Unitization.starMap_id (R:=ℂ) (B:=A₀)) n
  rw [h, rationalTransportCoefficientLMap_id]
  rfl

include hf hk in
omit [a.PreservesStar] [b.PreservesStar] [c.PreservesStar] in
theorem reducedCoefficientCompositeEquivariant (g : G) (x : A₀) :
    (k.comp f) (a g x) = c g ((k.comp f) x) := by
  change k (f (a g x)) = c g (k (f x))
  rw [hf, hk]

theorem reducedTransportCoefficientLMap_comp (n : ℤ) :
    (reducedTransportCoefficientLMap (S:=S) b c k hk n).comp
      (reducedTransportCoefficientLMap (S:=S) a b f hf n) =
    reducedTransportCoefficientLMap (S:=S) a c (k.comp f)
      (reducedCoefficientCompositeEquivariant a b c f hf k hk) n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (unitizationTransportCoefficientLMap (S:=S) b c k hk n)
    (unitizationTransportCoefficientLMap (S:=S) a b f hf n x.val) =
    unitizationTransportCoefficientLMap (S:=S) a c (k.comp f)
      (reducedCoefficientCompositeEquivariant a b c f hf k hk) n x.val
  unfold unitizationTransportCoefficientLMap
  rw [← LinearMap.comp_apply, rationalTransportCoefficientLMap_comp]
  exact DFunLike.congr_fun (rationalTransportCoefficientLMap_congr (S:=S)
    (cstarUnitizationAction a) (cstarUnitizationAction c) _ _
      Unitization.starMap_comp.symm n) x.val

def reducedOrbitCoefficientNatural (n : ℤ) : reducedOrbitLDiagram a n ⟶ reducedOrbitLDiagram b n where
  app K := AddCommGrpCat.ofHom
    (reducedTransportCoefficientLMap (S:=G ⧸ K.subgroup) a b f hf n).toAddMonoidHom
  naturality K L m := by
    change AddCommGrpCat.ofHom ((reducedTransportCoefficientLMap (S:=G ⧸ L.subgroup) a b f hf n).comp
      (reducedTransportLMap a m n)).toAddMonoidHom =
      AddCommGrpCat.ofHom ((reducedTransportLMap b m n).comp
        (reducedTransportCoefficientLMap (S:=G ⧸ K.subgroup) a b f hf n)).toAddMonoidHom
    rw [reducedTransportCoefficientLMap_natural]

theorem reducedOrbitCoefficientNatural_id (n : ℤ) :
    reducedOrbitCoefficientNatural a a (NonUnitalStarAlgHom.id ℂ A₀) (fun _ _ => rfl) n =
      𝟙 (reducedOrbitLDiagram a n) := by
  apply NatTrans.ext
  funext K
  change AddCommGrpCat.ofHom (reducedTransportCoefficientLMap (S:=G ⧸ K.subgroup) a a
    (NonUnitalStarAlgHom.id ℂ A₀) (fun _ _ => rfl) n).toAddMonoidHom = _
  rw [reducedTransportCoefficientLMap_id]
  rfl

theorem reducedOrbitCoefficientNatural_comp (n : ℤ) :
    reducedOrbitCoefficientNatural a b f hf n ≫ reducedOrbitCoefficientNatural b c k hk n =
      reducedOrbitCoefficientNatural a c (k.comp f)
        (reducedCoefficientCompositeEquivariant a b c f hf k hk) n := by
  apply NatTrans.ext
  funext K
  change AddCommGrpCat.ofHom ((reducedTransportCoefficientLMap (S:=G ⧸ K.subgroup) b c k hk n).comp
    (reducedTransportCoefficientLMap (S:=G ⧸ K.subgroup) a b f hf n)).toAddMonoidHom = _
  rw [reducedTransportCoefficientLMap_comp]
  rfl

end ReducedCoefficient

end Novikov
