module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex

namespace Novikov

universe u v u' v'

variable {A : Type u} [Category.{v} A] [Preadditive A]

theorem exists_strict_homotopy_extension {ι : Type*} {c : ComplexShape ι}
    {X Y Z : HomologicalComplex A c} (i : X ⟶ Y) (r : ∀ q, Y.X q ⟶ X.X q)
    (hr : ∀ q, i.f q ≫ r q = 𝟙 _) (f : Y ⟶ Z) (g : X ⟶ Z) (H : Homotopy (i ≫ f) g) :
    ∃ f' : Y ⟶ Z, i ≫ f' = g ∧ Nonempty (Homotopy f' f) := by
  classical
  let h : ∀ p q, c.Rel q p → (Y.X p ⟶ Z.X q) := fun p q _ => r p ≫ H.hom p q
  refine ⟨f - Homotopy.nullHomotopicMap' h, ?_, ⟨?_⟩⟩
  · have e₁ : (fun p q (hpq : c.Rel q p) => i.f p ≫ h p q hpq) = fun p q _ => H.hom p q := by
      funext p q hpq
      change i.f p ≫ r p ≫ H.hom p q = H.hom p q
      rw [← Category.assoc, hr, Category.id_comp]
    have e₂ : Homotopy.nullHomotopicMap' (fun p q (_ : c.Rel q p) => H.hom p q) =
        Homotopy.nullHomotopicMap H.hom := by
      unfold Homotopy.nullHomotopicMap'
      congr 1
      funext p q
      split_ifs with hpq
      · rfl
      · exact (H.zero p q hpq).symm
    have e₃ : i ≫ f = Homotopy.nullHomotopicMap H.hom + g := by
      apply HomologicalComplex.Hom.ext
      funext q
      exact H.comm q
    rw [comp_sub, Homotopy.comp_nullHomotopicMap', e₁, e₂]
    exact (congrArg (· - Homotopy.nullHomotopicMap H.hom) e₃).trans (add_sub_cancel_left _ _)
  · have e : f - Homotopy.nullHomotopicMap' h - f = 0 - Homotopy.nullHomotopicMap' h := by abel
    exact Homotopy.equivSubZero.symm
      ((Homotopy.ofEq e).trans (Homotopy.equivSubZero (Homotopy.nullHomotopy' h).symm))

section IdentityCone

variable [HasBinaryBiproducts A]


variable (K : ChainComplex A ℤ)

def identityConeContraction (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    (homotopyCofiber (𝟙 K)).X i ⟶ (homotopyCofiber (𝟙 K)).X j :=
  homotopyCofiber.sndX (𝟙 K) i ≫ homotopyCofiber.inlX (𝟙 K) i j hij

theorem identityConeContraction_nullHomotopicMap :
    Homotopy.nullHomotopicMap' (identityConeContraction K) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  have h₀ : (ComplexShape.down ℤ).Rel q (q-1) := by simp
  have h₁ : (ComplexShape.down ℤ).Rel (q+1) q := by simp
  rw [Homotopy.nullHomotopicMap'_f h₁ h₀]
  change homotopyCofiber.d (𝟙 K) q (q-1) ≫
        (homotopyCofiber.sndX (𝟙 K) (q-1) ≫ homotopyCofiber.inlX (𝟙 K) (q-1) q h₀) +
      (homotopyCofiber.sndX (𝟙 K) q ≫ homotopyCofiber.inlX (𝟙 K) q (q+1) h₁) ≫
        homotopyCofiber.d (𝟙 K) (q+1) q = 𝟙 _
  rw [← Category.assoc (homotopyCofiber.d (𝟙 K) q (q-1)), homotopyCofiber.d_sndX (𝟙 K) q (q-1) h₀]
  apply homotopyCofiber.ext_from_X (𝟙 K) (q-1) q h₀
  · simp only [HomologicalComplex.id_f, comp_add, add_comp, Category.assoc, Category.comp_id,
      homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero]
  · simp only [HomologicalComplex.id_f, comp_add, add_comp, Category.assoc, Category.comp_id,
      homotopyCofiber.inrX_fstX_assoc, homotopyCofiber.inrX_sndX_assoc, zero_comp, zero_add]
    rw [homotopyCofiber.inlX_d (𝟙 K) (q+1) q (q-1) h₁ h₀, HomologicalComplex.id_f, Category.id_comp]
    simp only [add_neg_cancel_left]

def identityConeContractible : Homotopy (𝟙 (homotopyCofiber (𝟙 K))) 0 :=
  (Homotopy.ofEq (identityConeContraction_nullHomotopicMap K).symm).trans
    (Homotopy.nullHomotopy' _)

def biprodIdentityConeEquiv (L : ChainComplex A ℤ) :
    HomotopyEquiv L (L ⊞ homotopyCofiber (𝟙 K)) where
  hom := biprod.inl
  inv := biprod.fst
  homotopyHomInvId := Homotopy.ofEq biprod.inl_fst
  homotopyInvHomId := by
    have h : Homotopy (biprod.snd ≫ biprod.inr :
        L ⊞ homotopyCofiber (𝟙 K) ⟶ L ⊞ homotopyCofiber (𝟙 K)) 0 :=
      (Homotopy.ofEq (by rw [Category.id_comp])).trans
        ((((identityConeContractible K).compRight biprod.inr).compLeft biprod.snd).trans
          (Homotopy.ofEq (by rw [zero_comp, comp_zero])))
    exact (Homotopy.ofEq (add_zero _).symm).trans
      (((Homotopy.refl _).add h.symm).trans (Homotopy.ofEq biprod.total))

end IdentityCone

variable {M : Type u'} [Category.{v'} M] [Preadditive M] (F : A ⥤ M) [F.Additive] [F.Full]
  [F.Faithful]

def preimageChainMap {ι : Type*} {c : ComplexShape ι} {X Y : HomologicalComplex A c}
    (f : (F.mapHomologicalComplex c).obj X ⟶ (F.mapHomologicalComplex c).obj Y) : X ⟶ Y where
  f q := F.preimage (f.f q)
  comm' p q _ := F.map_injective (by
    rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage]
    exact f.comm p q)

theorem map_preimageChainMap {ι : Type*} {c : ComplexShape ι} {X Y : HomologicalComplex A c}
    (f : (F.mapHomologicalComplex c).obj X ⟶ (F.mapHomologicalComplex c).obj Y) :
    (F.mapHomologicalComplex c).map (preimageChainMap F f) = f := by
  apply HomologicalComplex.Hom.ext
  funext q
  exact F.map_preimage (f.f q)

theorem exists_model_extension [HasBinaryBiproducts A] {C₀ C : ChainComplex M ℤ} {B D : ChainComplex A ℤ}
    (j : C₀ ⟶ C) (r : ∀ q, C.X q ⟶ C₀.X q) (hr : ∀ q, j.f q ≫ r q = 𝟙 _)
    (v₀ : HomotopyEquiv C₀ ((F.mapHomologicalComplex _).obj B))
    (e : HomotopyEquiv C ((F.mapHomologicalComplex _).obj D)) :
    ∃ (i : B ⟶ D ⊞ homotopyCofiber (𝟙 B))
      (s : ∀ q, (D ⊞ homotopyCofiber (𝟙 B)).X q ⟶ B.X q), (∀ q, i.f q ≫ s q = 𝟙 _) ∧
      ∃ v : HomotopyEquiv C ((F.mapHomologicalComplex _).obj (D ⊞ homotopyCofiber (𝟙 B))),
        j ≫ v.hom = v₀.hom ≫ (F.mapHomologicalComplex _).map i := by
  let G := F.mapHomologicalComplex (ComplexShape.down ℤ)
  let φ : B ⟶ D := preimageChainMap F (v₀.inv ≫ j ≫ e.hom)
  let i : B ⟶ D ⊞ homotopyCofiber (𝟙 B) := biprod.lift φ (homotopyCofiber.inr (𝟙 B))
  refine ⟨i, fun q => (biprod.snd : D ⊞ homotopyCofiber (𝟙 B) ⟶ homotopyCofiber (𝟙 B)).f q ≫
    homotopyCofiber.sndX (𝟙 B) q, fun q => ?_, ?_⟩
  · have h : i.f q ≫ (biprod.snd : D ⊞ homotopyCofiber (𝟙 B) ⟶ homotopyCofiber (𝟙 B)).f q =
        (homotopyCofiber.inr (𝟙 B)).f q := by
      rw [← HomologicalComplex.comp_f, biprod.lift_snd]
    rw [← Category.assoc, h]
    exact homotopyCofiber.inrX_sndX (𝟙 B) q
  have hinr : Homotopy (homotopyCofiber.inr (𝟙 B)) 0 :=
    (Homotopy.ofEq (Category.id_comp _).symm).trans
      (homotopyCofiber.inrCompHomotopy (𝟙 B) fun q => ⟨q+1, by simp⟩)
  have hi : Homotopy i (φ ≫ biprod.inl) := by
    have e₁ : i = φ ≫ biprod.inl + homotopyCofiber.inr (𝟙 B) ≫ biprod.inr := by
      refine biprod.hom_ext _ _ ?_ ?_
      · rw [biprod.lift_fst, add_comp, Category.assoc, Category.assoc, biprod.inl_fst,
          biprod.inr_fst, Category.comp_id, comp_zero, add_zero]
      · rw [biprod.lift_snd, add_comp, Category.assoc, Category.assoc, biprod.inl_snd,
          biprod.inr_snd, Category.comp_id, comp_zero, zero_add]
    exact (Homotopy.ofEq e₁).trans (((Homotopy.refl _).add
      ((hinr.compRight biprod.inr).trans (Homotopy.ofEq zero_comp))).trans
        (Homotopy.ofEq (add_zero _)))
  let E := e.trans (F.mapHomotopyEquiv (biprodIdentityConeEquiv B D))
  have H : Homotopy (j ≫ E.hom) (v₀.hom ≫ G.map i) := by
    have h₁ : Homotopy (v₀.hom ≫ G.map φ) (j ≫ e.hom) := by
      rw [show G.map φ = v₀.inv ≫ j ≫ e.hom from map_preimageChainMap F _]
      exact (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
        ((v₀.homotopyHomInvId.compRight _).trans (Homotopy.ofEq (Category.id_comp _)))
    have h₂ : Homotopy (v₀.hom ≫ G.map i) (v₀.hom ≫ G.map φ ≫ G.map biprod.inl) :=
      (((F.mapHomotopy hi).trans (Homotopy.ofEq (G.map_comp _ _))).compLeft v₀.hom)
    have h₃ : Homotopy (v₀.hom ≫ G.map φ ≫ G.map (biprod.inl : D ⟶ D ⊞ homotopyCofiber (𝟙 B)))
        (j ≫ E.hom) :=
      (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
        ((h₁.compRight _).trans (Homotopy.ofEq (Category.assoc _ _ _)))
    exact (h₂.trans h₃).symm
  obtain ⟨u, hu, ⟨K⟩⟩ := exists_strict_homotopy_extension j r hr E.hom (v₀.hom ≫ G.map i) H
  exact ⟨{
    hom := u
    inv := E.inv
    homotopyHomInvId := (K.compRight E.inv).trans E.homotopyHomInvId
    homotopyInvHomId := (K.compLeft E.inv).trans E.homotopyInvHomId }, hu⟩

end Novikov
