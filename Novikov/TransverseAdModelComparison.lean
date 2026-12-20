module

public import Novikov.TransverseAdBoundary
public import Novikov.TransverseAdTransfer
public import Novikov.TransverseAdComparison
public import Novikov.TransverseAdQuasiIso
public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
  HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Classical ZeroObject

namespace Novikov

variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))

section Maps

variable {W : Type} [TopologicalSpace W] (g : C(W, Z))

def coverSimplicialMap : coverSimplicial (f.comp g) ⟶ coverSimplicial f where
  app n := Sigma.desc fun σ => coverInclusion f (g.comp σ)
  naturality a b θ := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    change coverInclusion (f.comp g) σ ≫ coverMap (f.comp g) θ.unop.toOrderHom ≫
        Sigma.desc (fun τ => coverInclusion f (g.comp τ)) =
      coverInclusion (f.comp g) σ ≫ Sigma.desc (fun τ => coverInclusion f (g.comp τ)) ≫
        coverMap f θ.unop.toOrderHom
    have h₁ (p : ℕ) (τ : C(Simplex p, W)) : coverInclusion (f.comp g) τ ≫
        Sigma.desc (fun ρ => coverInclusion f (g.comp ρ)) = coverInclusion f (g.comp τ) :=
      Sigma.ι_comp_desc _ _
    rw [← Category.assoc, coverInclusion_map, ← Category.assoc (coverInclusion (f.comp g) σ)]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (h₁ _ _)).trans ?_
    refine Eq.symm ?_
    exact (congrArg (· ≫ coverMap f θ.unop.toOrderHom) (h₁ _ σ)).trans
      (coverInclusion_map f _ (g.comp σ))

theorem coverInclusion_coverSimplicialMap (p : ℕ) (σ : C(Simplex p, W)) :
    coverInclusion (f.comp g) σ ≫ (coverSimplicialMap f g).app (op ⦋p⦌) =
      coverInclusion f (g.comp σ) :=
  Sigma.ι_comp_desc _ _

def coverChainsMap : coverChains (f.comp g) ⟶ coverChains f :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).map (coverSimplicialMap f g)

theorem coverInclusion_coverChainsMap (p : ℕ) (σ : C(Simplex p, W)) :
    coverInclusion (f.comp g) σ ≫ (coverChainsMap f g).f p = coverInclusion f (g.comp σ) :=
  Sigma.ι_comp_desc _ _

variable (Q : CoverSieve Z) (h : ∀ (p : ℕ) (σ : C(Simplex p, W)), Q.mem p (g.comp σ))

def sieveLiftSimplicial : coverSimplicial (f.comp g) ⟶ sieveSimplicial f Q where
  app n := Sigma.desc fun σ => sieveInclusion f Q ⟨g.comp σ, h _ σ⟩
  naturality a b θ := by
    refine (cancel_mono (sieveToCover f Q b.unop.len)).mp ?_
    have h₁ (p : ℕ) : (Sigma.desc fun σ => sieveInclusion f Q ⟨g.comp σ, h p σ⟩) ≫
        sieveToCover f Q p = (coverSimplicialMap f g).app (op ⦋p⦌) := by
      refine Sigma.hom_ext _ _ fun σ => ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sieveToCover f Q p)
        (Sigma.ι_comp_desc _ _)).trans ?_)
      exact (sieveInclusion_toCover f Q _).trans (coverInclusion_coverSimplicialMap f g p σ).symm
    have h₂ : (sieveSimplicial f Q).map θ ≫ sieveToCover f Q b.unop.len =
        sieveToCover f Q a.unop.len ≫ (coverSimplicial f).map θ :=
      sieveMap_toCover f Q θ.unop.toOrderHom θ.unop.toOrderHom.monotone
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ _)).trans ?_)
    refine ((coverSimplicialMap f g).naturality θ).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (coverSimplicial f).map θ) (h₁ _))

def sieveLift : coverChains (f.comp g) ⟶ sieveChains f Q :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).map (sieveLiftSimplicial f g Q h)

theorem coverInclusion_sieveLift (p : ℕ) (σ : C(Simplex p, W)) :
    coverInclusion (f.comp g) σ ≫ (sieveLift f g Q h).f p =
      sieveInclusion f Q ⟨g.comp σ, h p σ⟩ :=
  Sigma.ι_comp_desc _ _

theorem sieveLift_toCover : sieveLift f g Q h ≫ sieveChainsToCover f Q = coverChainsMap f g := by
  refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sieveToCover f Q p)
    (coverInclusion_sieveLift f g Q h p σ)).trans ?_)
  exact (sieveInclusion_toCover f Q _).trans (coverInclusion_coverChainsMap f g p σ).symm

end Maps

section Subspace

variable (V : Set Z) (Q : CoverSieve Z)
  (hQ : ∀ (p : ℕ) (σ : C(Simplex p, Z)), Q.mem p σ → ∀ a, σ a ∈ V)

abbrev subspaceVal : C(V, Z) := ⟨Subtype.val, continuous_subtype_val⟩

def sieveCorestrict {p : ℕ} (σ : C(Simplex p, Z)) (h : Q.mem p σ) : C(Simplex p, V) :=
  ⟨fun a => ⟨σ a, hQ p σ h a⟩, σ.continuous.subtype_mk _⟩

def sieveToSubspaceSimplicial : sieveSimplicial f Q ⟶ coverSimplicial (f.comp (subspaceVal V)) where
  app n := Sigma.desc fun σ =>
    coverInclusion (f.comp (subspaceVal V)) (sieveCorestrict V Q hQ σ.1 σ.2)
  naturality a b θ := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    have h₁ (p : ℕ) (τ : {τ : C(Simplex p, Z) // Q.mem p τ}) : sieveInclusion f Q τ ≫
        Sigma.desc (fun ρ : {ρ : C(Simplex p, Z) // Q.mem p ρ} =>
          coverInclusion (f.comp (subspaceVal V)) (sieveCorestrict V Q hQ ρ.1 ρ.2)) =
          coverInclusion (f.comp (subspaceVal V)) (sieveCorestrict V Q hQ τ.1 τ.2) :=
      Sigma.ι_comp_desc _ _
    have h₂ : sieveInclusion f Q σ ≫ sieveMap f Q θ.unop.toOrderHom θ.unop.toOrderHom.monotone =
        (pathYoneda Y).map (coverEdge f σ.1 θ.unop.toOrderHom) ≫
          sieveInclusion f Q ⟨σ.1.comp (simplexMap θ.unop.toOrderHom),
            Q.closed _ θ.unop.toOrderHom.monotone σ.1 σ.2⟩ :=
      Sigma.ι_comp_desc _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ _ _)).trans (Eq.symm ?_))
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ coverMap (f.comp (subspaceVal V)) θ.unop.toOrderHom) (h₁ _ σ)).trans ?_)
    exact coverInclusion_map (f.comp (subspaceVal V)) _ (sieveCorestrict V Q hQ σ.1 σ.2)

def sieveToSubspace : sieveChains f Q ⟶ coverChains (f.comp (subspaceVal V)) :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).map
    (sieveToSubspaceSimplicial f V Q hQ)

theorem sieveInclusion_toSubspace {p : ℕ} (σ : {σ : C(Simplex p, Z) // Q.mem p σ}) :
    sieveInclusion f Q σ ≫ (sieveToSubspace f V Q hQ).f p =
      coverInclusion (f.comp (subspaceVal V)) (sieveCorestrict V Q hQ σ.1 σ.2) :=
  Sigma.ι_comp_desc _ _

variable {W : Type} [TopologicalSpace W] (π : C(W, V))
  (h : ∀ (p : ℕ) (σ : C(Simplex p, W)), Q.mem p (((subspaceVal V).comp π).comp σ))

theorem sieveLift_toSubspace :
    sieveLift f ((subspaceVal V).comp π) Q h ≫ sieveToSubspace f V Q hQ =
      coverChainsMap (f.comp (subspaceVal V)) π := by
  refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (sieveToSubspace f V Q hQ).f p)
    (coverInclusion_sieveLift f _ Q h p σ)).trans ?_)
  exact (sieveInclusion_toSubspace f V Q hQ _).trans
    (coverInclusion_coverChainsMap (f.comp (subspaceVal V)) π p σ).symm

end Subspace

section Extend

theorem naturalModuleExtend_naturality {K L : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    (g : K ⟶ L) (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j)) (hL : ∀ j : ℤ, j < 0 → IsZero (L.X j)) :
    extendMap (naturalModuleMap g) naturalChainEmbedding ≫ naturalModuleExtend L hL =
      naturalModuleExtend K hK ≫
        ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map g := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  by_cases hq : q < 0
  · exact IsZero.eq_of_src ((naturalModule K).isZero_extend_X naturalChainEmbedding q fun n h => by
      rw [naturalChainEmbedding_apply] at h
      omega) _ _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
    have hn : naturalChainEmbedding.f n = (n : ℤ) := naturalChainEmbedding_apply n
    have h₁ : (extendMap (naturalModuleMap g) naturalChainEmbedding).f n =
        ((naturalModule K).extendXIso naturalChainEmbedding hn).hom ≫ (naturalModuleMap g).f n ≫
          ((naturalModule L).extendXIso naturalChainEmbedding hn).inv := extendMap_f _ _ hn
    have h₂ : (naturalModuleExtend L hL).f n =
        ((naturalModule L).extendXIso naturalChainEmbedding hn).hom := rfl
    have h₃ : (naturalModuleExtend K hK).f n =
        ((naturalModule K).extendXIso naturalChainEmbedding hn).hom := rfl
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, h₁, h₂, h₃]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

theorem extendMap_sieveToCover_split (Q : CoverSieve Z) (q : ℤ) :
    IsSplitMono ((extendMap (sieveChainsToCover f Q) naturalChainEmbedding).f q) := by
  by_cases hq : q < 0
  · refine IsSplitMono.mk' ⟨0, IsZero.eq_of_src ?_ _ _⟩
    exact (sieveChains f Q).isZero_extend_X naturalChainEmbedding q fun n h => by
      rw [naturalChainEmbedding_apply] at h
      omega
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
    have hn : naturalChainEmbedding.f n = (n : ℤ) := naturalChainEmbedding_apply n
    refine IsSplitMono.mk' ⟨((coverChains f).extendXIso naturalChainEmbedding hn).hom ≫
      coverToSieve f Q n ≫ ((sieveChains f Q).extendXIso naturalChainEmbedding hn).inv, ?_⟩
    have h₁ : (extendMap (sieveChainsToCover f Q) naturalChainEmbedding).f n =
        ((sieveChains f Q).extendXIso naturalChainEmbedding hn).hom ≫
          sieveToCover f Q n ≫ ((coverChains f).extendXIso naturalChainEmbedding hn).inv :=
      extendMap_f _ _ hn
    rw [h₁, Category.assoc]
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (CategoryStruct.comp _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun w => CategoryStruct.comp w
        ((sieveChains f Q).extendXIso naturalChainEmbedding hn).inv)
        (sieveToCover_coverToSieve f Q n)).trans (Category.id_comp _)))).trans
        (Iso.hom_inv_id _)

theorem extend_coverChains_projective (q : ℤ) :
    Projective (((coverChains f).extend naturalChainEmbedding).X q) := by
  by_cases hq : q < 0
  · have hz : IsZero (((coverChains f).extend naturalChainEmbedding).X q) :=
      (coverChains f).isZero_extend_X naturalChainEmbedding q fun n h => by
        rw [naturalChainEmbedding_apply] at h
        omega
    exact Projective.of_iso (hz.iso (isZero_zero _)).symm inferInstance
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
    have : Projective ((coverChains f).X n) :=
      inferInstanceAs (Projective (∐ fun σ : C(Simplex n, Z) => coverComponent f σ))
    exact Projective.of_iso
      ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply n)).symm
      inferInstance

end Extend

theorem comp_comp_add_sub {C D : Type*} [Category C] [Category D] [Preadditive D] (F : C ⥤ D)
    {P Q R : C} {B E G : D} (v : P ⟶ Q) (d : Q ⟶ R) (a : F.obj P ⟶ B) (b : B ⟶ E) (x : E ⟶ G)
    (x' : G ⟶ F.obj R) (y : E ⟶ F.obj Q) (w : E ⟶ F.obj R) (hv : F.map v = a ≫ b ≫ y) :
    a ≫ b ≫ (x ≫ x' + y ≫ F.map d + w) - a ≫ b ≫ w =
      a ≫ b ≫ x ≫ x' + F.map (v ≫ d) := by
  rw [F.map_comp, hv]
  simp

theorem add_map_eq {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {P Q : C} (m n : P ⟶ Q) (x : F.obj P ⟶ F.obj Q) (h : x = F.map n) :
    x + F.map m = F.map (m + n) := by
  rw [h, F.map_add, add_comm]

theorem comp_square_transfer {C : Type*} [Category C] {A B D E F G K L : C} (a : A ⟶ B)
    (b : B ⟶ D) (c : A ⟶ E) (d : E ⟶ F) (e : F ⟶ G) (i : G ⟶ D) (H : D ⟶ K) (h : G ⟶ L)
    (g : L ⟶ K) (h₂ : a ≫ b = c ≫ d ≫ e ≫ i) (h₃ : i ≫ H = h ≫ g) :
    a ≫ b ≫ H = (c ≫ d ≫ e ≫ h) ≫ g := by
  rw [← Category.assoc, h₂]
  simp only [Category.assoc, h₃]

theorem comp_iso_conj {C : Type*} [Category C] {A B B' D D' E : C} (a : A ⟶ B) (e : B' ≅ B)
    (d : B ⟶ D) (e' : D' ≅ D) (m : B' ⟶ D') (h : D' ⟶ E) (hm : m = e.hom ≫ d ≫ e'.inv) :
    a ≫ e.inv ≫ m ≫ h = (a ≫ d) ≫ e'.inv ≫ h := by
  subst hm
  simp

section Homotopy

variable {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}

def homotopyVertex
    (H : ∀ i j : ℤ, ((coverChains f).extend naturalChainEmbedding).X i ⟶
      (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).X j)
    (p : ℕ) (σ : C(Simplex p, Z)) :
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X (p+1) :=
  (pathYoneda Y).preimage (coverInclusion f σ ≫
    ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
      H p ((p:ℤ)+1))

theorem map_homotopyVertex
    (H : ∀ i j : ℤ, ((coverChains f).extend naturalChainEmbedding).X i ⟶
      (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).X j)
    (p : ℕ) (σ : C(Simplex p, Z)) :
    (pathYoneda Y).map (homotopyVertex f H p σ) = coverInclusion f σ ≫
      ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
        H p ((p:ℤ)+1) :=
  (pathYoneda Y).map_preimage _

theorem isVertexHomotopy_of_homotopy (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j))
    (φ₁ φ₂ : coverChains f ⟶ naturalModule K)
    (H : Homotopy (extendMap φ₁ naturalChainEmbedding ≫ naturalModuleExtend K hK)
      (extendMap φ₂ naturalChainEmbedding ≫ naturalModuleExtend K hK)) :
    IsVertexHomotopy (f := f) (chainMapVertex f K φ₁) (chainMapVertex f K φ₂)
      (homotopyVertex f H.hom) := by
  have key (φ : coverChains f ⟶ naturalModule K) (p : ℕ) (σ : C(Simplex p, Z)) :
      coverInclusion f σ ≫
        ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
          (extendMap φ naturalChainEmbedding ≫ naturalModuleExtend K hK).f p =
        (pathYoneda Y).map (chainMapVertex f K φ p σ) := by
    have hn : naturalChainEmbedding.f p = (p : ℤ) := naturalChainEmbedding_apply p
    have h₁ : (extendMap φ naturalChainEmbedding).f p =
        ((coverChains f).extendXIso naturalChainEmbedding hn).hom ≫ φ.f p ≫
          ((naturalModule K).extendXIso naturalChainEmbedding hn).inv := extendMap_f _ _ hn
    have h₂ : (naturalModuleExtend K hK).f p =
        ((naturalModule K).extendXIso naturalChainEmbedding hn).hom := rfl
    rw [HomologicalComplex.comp_f, h₁, h₂, map_chainMapVertex]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rfl
  have comm (p : ℕ) (σ : C(Simplex p, Z)) :
      (pathYoneda Y).map (chainMapVertex f K φ₁ p σ) -
          (pathYoneda Y).map (chainMapVertex f K φ₂ p σ) =
        (coverInclusion f σ ≫
          ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
          ((coverChains f).extend naturalChainEmbedding).d p ((p:ℤ)-1) ≫
            H.hom ((p:ℤ)-1) p : (pathYoneda Y).obj (pathObj (f (σ
              (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ (pathYoneda Y).obj (K.X p)) +
          (pathYoneda Y).map (homotopyVertex f H.hom p σ ≫ K.d ((p:ℤ)+1) p) := by
    have h₁ := H.comm (p:ℤ)
    have h₂ : (ComplexShape.down ℤ).Rel p ((p:ℤ)-1) := by simp
    have h₃ : (ComplexShape.down ℤ).Rel ((p:ℤ)+1) p := by simp
    rw [dNext_eq _ h₂, prevD_eq _ h₃] at h₁
    rw [← key φ₁, ← key φ₂, h₁]
    exact comp_comp_add_sub (pathYoneda Y) _ _ _ _ _ _ _ _ (map_homotopyVertex f H.hom p σ)
  constructor
  · intro σ
    refine (pathYoneda Y).map_injective ?_
    refine (pathYoneda Y).map_sub.trans ((comm 0 σ).trans ?_)
    have h₁ : ((coverChains f).extend naturalChainEmbedding).d ((0:ℕ):ℤ) (((0:ℕ):ℤ)-1) = 0 :=
      IsZero.eq_of_tgt ((coverChains f).isZero_extend_X naturalChainEmbedding _ fun n h => by
        rw [naturalChainEmbedding_apply] at h
        omega) _ _
    rw [h₁]
    refine (congrArg (· + _) ?_).trans (zero_add _)
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) zero_comp).trans comp_zero)).trans comp_zero
  · intro p σ
    refine (pathYoneda Y).map_injective ?_
    refine (pathYoneda Y).map_sub.trans ((comm (p+1) σ).trans ?_)
    have e : (((p+1 : ℕ)) : ℤ) - 1 = (p : ℤ) := by omega
    have h₁ : ((coverChains f).extend naturalChainEmbedding).d ((p+1 : ℕ) : ℤ) (p : ℤ) =
        ((coverChains f).extendXIso naturalChainEmbedding
          (naturalChainEmbedding_apply (p+1))).hom ≫ (coverChains f).d (p+1) p ≫
        ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv :=
      (coverChains f).extend_d_eq naturalChainEmbedding (naturalChainEmbedding_apply (p+1))
        (naturalChainEmbedding_apply p)
    have h₂ : ((coverChains f).extend naturalChainEmbedding).d ((p+1 : ℕ) : ℤ)
          (((p+1 : ℕ) : ℤ)-1) ≫ H.hom (((p+1 : ℕ) : ℤ)-1) ((p+1 : ℕ) : ℤ) =
        ((coverChains f).extend naturalChainEmbedding).d ((p+1 : ℕ) : ℤ) (p : ℤ) ≫
          H.hom (p : ℤ) ((p : ℤ)+1) := by
      rw [e]
      rfl
    have h₃ : coverInclusion f σ ≫
        ((coverChains f).extendXIso naturalChainEmbedding
          (naturalChainEmbedding_apply (p+1))).inv ≫
          (((coverChains f).extend naturalChainEmbedding).d ((p+1 : ℕ) : ℤ) (p : ℤ) ≫
            H.hom (p : ℤ) ((p : ℤ)+1)) =
        ∑ i : Fin (p+2), (-1 : ℤ)^i.val • ((pathYoneda Y).map (coverEdge f σ i.succAbove) ≫
          (pathYoneda Y).map (homotopyVertex f H.hom p (σ.comp (simplexMap i.succAbove)))) := by
      refine (comp_iso_conj _ _ _ _ _ _ h₁).trans ?_
      refine (congrArg (fun m => (coverInclusion f σ ≫ m) ≫
        ((coverChains f).extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
          H.hom (p : ℤ) ((p : ℤ)+1)) (coverChains_d f p)).trans ?_
      refine (congrArg (· ≫ _) (Preadditive.comp_sum _ _ _)).trans
        ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      refine (congrArg (· ≫ _) (Preadditive.comp_zsmul _ _ _)).trans
        ((Preadditive.zsmul_comp _ _ _).trans (congrArg _ ?_))
      rw [map_homotopyVertex]
      exact (congrArg (· ≫ _) (coverInclusion_map f i.succAbove σ)).trans (Category.assoc _ _ _)
    refine add_map_eq (pathYoneda Y) _ _ _ (((congrArg (fun m => coverInclusion f σ ≫
      ((coverChains f).extendXIso naturalChainEmbedding
        (naturalChainEmbedding_apply (p+1))).inv ≫ m) h₂).trans h₃).trans ?_)
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Functor.map_zsmul, (pathYoneda Y).map_comp]
    rfl

end Homotopy

section Domain

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (κ : C(V, Z)) (π : C(W, V))
  (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (u : ∀ (p : ℕ) (σ : C(Simplex p, V)),
    pathObj (f (κ (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p)

theorem averageDiagonal_comp (n : ℤ) (y : ∀ p : ℕ, Chains ℤ W p) :
    averageDiagonal (f.comp (κ.comp π)) B (fun p σ => u p (π.comp σ)) n y =
      averageDiagonal (f.comp κ) B u n (fun p => push ℤ π p (y p)) := by
  have e := pushPairing_averageDiagonal (f.comp κ) B u π B
    (fun p σ => u p (π.comp σ)) (𝟙 B) (fun p σ => (Category.comp_id _).symm) n y
  exact (AdditiveAdjoint.pushPairing_id (pathMatrixAdjoint Y) B n _).symm.trans e

theorem isNondegeneratePair_comp {K : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    {v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p} {g : B ⟶ K}
    (h₀ : VertexPair f κ K v B u g)
    (h₂ : VertexPair f (κ.comp π) K v B (fun p σ => u p (π.comp σ)) g) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ Z p) (y : ∀ p : ℕ, Chains ℤ W p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = push ℤ (κ.comp π) p (y p))
    (hz₀ : ∀ p : ℕ, (p : ℤ) = n-1 →
      boundary ℤ p (z (p+1)) = push ℤ κ p (push ℤ π p (y p))) :
    IsNondegeneratePair h₂ n z y hz ↔
      IsNondegeneratePair h₀ n z (fun p => push ℤ π p (y p)) hz₀ := by
  refine (AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_boundary (pathMatrixAdjoint Y)
    (vertexStructure h₀ n z (fun p => push ℤ π p (y p)) hz₀)
    (vertexStructure h₂ n z y hz) 0 ?_ ?_).symm
  · change averageDiagonal (f.comp (κ.comp π)) B (fun p σ => u p (π.comp σ)) (n-1) y =
      averageDiagonal (f.comp κ) B u (n-1) (fun p => push ℤ π p (y p)) +
        AdditiveAdjoint.pairingBoundary (pathMatrixAdjoint Y) B n 0
    rw [map_zero, add_zero]
    exact averageDiagonal_comp f κ π B u (n-1) y
  · change averageDiagonal f K v n z = averageDiagonal f K v n z +
      AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n 0
    rw [map_zero, add_zero]

end Domain

section Comparison

variable (V : Set Z) (Q : CoverSieve Z)
  (hQ : ∀ (p : ℕ) (σ : C(Simplex p, Z)), Q.mem p σ → ∀ a, σ a ∈ V)
  {W : Type} [TopologicalSpace W] (π : C(W, V))
  (hW : ∀ (p : ℕ) (σ : C(Simplex p, W)), Q.mem p (((subspaceVal V).comp π).comp σ))

def sieveVertex (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (Φ : sieveChains f Q ⟶ naturalModule B) (p : ℕ) (σ : C(Simplex p, W)) :
    pathObj (f (((subspaceVal V).comp π) (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p :=
  chainMapVertex (f.comp ((subspaceVal V).comp π)) B
    (sieveLift f ((subspaceVal V).comp π) Q hW ≫ Φ) p σ

include hW in
theorem vertexPair_sieveVertex
    (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (vt : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p)
    (hv : IsVertexChain f T vt)
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (hB0 : ∀ j : ℤ, j < 0 → IsZero (B.X j))
    (g : B ⟶ T) (hg : ∀ i, IsSplitMono (g.f i))
    (Φ : sieveChains f Q ⟶ naturalModule B)
    (sq : Φ ≫ naturalModuleMap g = sieveChainsToCover f Q ≫ coverChainMap f T vt hv.1) :
    VertexPair f ((subspaceVal V).comp π) T vt B (sieveVertex f V Q π hW B Φ) g := by
  let ι := (subspaceVal V).comp π
  let k := sieveLift f ι Q hW
  have hu := chainMapVertex_boundary (f.comp ι) B (k ≫ Φ)
  have compat (p : ℕ) (σ : C(Simplex p, W)) :
      vt p (ι.comp σ) = sieveVertex f V Q π hW B Φ p σ ≫ g.f p := by
    refine (pathYoneda Y).map_injective ?_
    rw [(pathYoneda Y).map_comp]
    unfold sieveVertex
    rw [map_chainMapVertex]
    have h₁ : coverInclusion f (ι.comp σ) ≫ (coverChainMap f T vt hv.1).f p =
        (pathYoneda Y).map (vt p (ι.comp σ)) := Sigma.ι_comp_desc _ _
    have h₂ : (k ≫ Φ).f p ≫ (pathYoneda Y).map (g.f p) =
        (coverChainsMap f ι).f p ≫ (coverChainMap f T vt hv.1).f p := by
      have h₃ := congrArg (fun m => (k ≫ m).f p) sq
      have h₄ := sieveLift_toCover f ι Q hW
      change (k ≫ (Φ ≫ naturalModuleMap g)).f p = _ at h₃
      rw [← Category.assoc k (sieveChainsToCover f Q), h₄] at h₃
      exact h₃
    refine h₁.symm.trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (coverChainMap f T vt hv.1).f p)
          (coverInclusion_coverChainsMap f ι p σ))))))
  exact ⟨hv, ⟨hu, fun σ => (hB0 (-1) (by omega)).eq_of_tgt _ _⟩, hg, compat⟩

theorem isVertexChain_map {S : Type} [TopologicalSpace S] (f' : C(S, Y))
    {K L : ChainComplex (Karoubi (PathMatrix Y)) ℤ} (m : K ⟶ L)
    (hL : ∀ j : ℤ, j < 0 → IsZero (L.X j))
    (w : ∀ (p : ℕ) (σ : C(Simplex p, S)),
      pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (hw : IsVertexChain f' K w) : IsVertexChain f' L (fun p σ => w p σ ≫ m.f p) := by
  refine ⟨fun p σ => ?_, fun σ => (hL (-1) (by omega)).eq_of_tgt _ _⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (m.comm _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hw.1 p σ)).trans ?_)))
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine (Preadditive.zsmul_comp _ _ _).trans (congrArg _ ?_)
  exact Category.assoc _ _ _

include hW in
theorem exists_sieveModel_comparison
    [QuasiIso (sieveToSubspace f V Q hQ)]
    (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (vt : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p)
    (hv : IsVertexChain f T vt) (hcm : IsCoverModel f T vt)
    (hT0 : ∀ j : ℤ, j < 0 → IsZero (T.X j))
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (hB0 : ∀ j : ℤ, j < 0 → IsZero (B.X j))
    (g : B ⟶ T) (hg : ∀ i, IsSplitMono (g.f i))
    (Φ : sieveChains f Q ⟶ naturalModule B) [QuasiIso Φ]
    (sq : Φ ≫ naturalModuleMap g = sieveChainsToCover f Q ≫ coverChainMap f T vt hv.1)
    (C₀ : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v₀ : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ C₀.X p)
    (B₀ : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (u₀ : ∀ (p : ℕ) (σ : C(Simplex p, V)),
      pathObj (f (subspaceVal V (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B₀.X p)
    (g₀ : B₀ ⟶ C₀) (pair₀ : VertexPair f (subspaceVal V) C₀ v₀ B₀ u₀ g₀)
    (hcm₀ : IsCoverModel f C₀ v₀) (hbm₀ : IsCoverModel (f.comp (subspaceVal V)) B₀ u₀)
    (hC0 : ∀ j : ℤ, j < 0 → IsZero (C₀.X j)) (hB00 : ∀ j : ℤ, j < 0 → IsZero (B₀.X j)) :
    ∃ (a' : B ⟶ B₀) (b' : T ⟶ C₀), g ≫ b' = a' ≫ g₀ ∧ homotopyEquivalences _ _ a' ∧
      homotopyEquivalences _ _ b' ∧
      ∃ (H : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
          pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ C₀.X (p+1))
        (J : ∀ (p : ℕ) (σ : C(Simplex p, W)),
          pathObj (f (((subspaceVal V).comp π) (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶
            B₀.X (p+1)),
        IsVertexHomotopy (f := f) (fun p σ => vt p σ ≫ b'.f p) v₀ H ∧
        IsVertexHomotopy (f := f.comp ((subspaceVal V).comp π))
          (fun p σ => sieveVertex f V Q π hW B Φ p σ ≫ a'.f p) (fun p σ => u₀ p (π.comp σ)) J ∧
        ∀ p σ, H p (((subspaceVal V).comp π).comp σ) = J p σ ≫ g₀.f (p+1) := by
  let ι := (subspaceVal V).comp π
  let k := sieveLift f ι Q hW
  let ρ := sieveToSubspace f V Q hQ
  have hproj : ∀ p, Projective ((sieveChains f Q).X p) := fun p =>
    inferInstanceAs (Projective (∐ fun σ : {σ : C(Simplex p, Z) // Q.mem p σ} =>
      coverComponent f σ.1))
  obtain ⟨φ, hφ⟩ := exists_extend_homotopyEquiv B hB0 (sieveChains f Q) hproj Φ
  obtain ⟨ψ, hψ⟩ := exists_coverModel_homotopyEquiv f T vt hv.1 hT0 hcm
  have _ : QuasiIso (coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1) :=
    quasiIso_coverChainMap _ _ _ _ (hB00 (-1) (by omega)) hbm₀
  obtain ⟨φ', hφ'⟩ := exists_extend_homotopyEquiv B₀ hB00 (sieveChains f Q) hproj
    (ρ ≫ coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1)
  obtain ⟨ψ', hψ'⟩ := exists_coverModel_homotopyEquiv f C₀ v₀ pair₀.chain.1 hC0 hcm₀
  let i := extendMap (sieveChainsToCover f Q) naturalChainEmbedding
  let gy := ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map g
  let gy₀ := ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map g₀
  have hgy : ∀ q, IsSplitMono (gy.f q) := fun q => by
    have := hg q
    exact inferInstanceAs (IsSplitMono ((pathYoneda Y).map (g.f q)))
  have sq₁ : i ≫ ψ.hom = φ.hom ≫ gy := by
    rw [hψ, hφ, ← Category.assoc, ← extendMap_comp, ← sq, extendMap_comp, Category.assoc,
      Category.assoc, naturalModuleExtend_naturality g hB0 hT0]
  have sq₀ : sieveChainsToCover f Q ≫ coverChainMap f C₀ v₀ pair₀.chain.1 =
      (ρ ≫ coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1) ≫
        naturalModuleMap g₀ := by
    refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
    let τ := sieveCorestrict V Q hQ σ.1 σ.2
    have h₁ : sieveInclusion f Q σ ≫ sieveToCover f Q p ≫
        (coverChainMap f C₀ v₀ pair₀.chain.1).f p = (pathYoneda Y).map (v₀ p σ.1) :=
      (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ (coverChainMap f C₀ v₀ pair₀.chain.1).f p) (sieveInclusion_toCover f Q σ)).trans
          (Sigma.ι_comp_desc _ _))
    have h₂ : sieveInclusion f Q σ ≫ ρ.f p ≫
        (coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1).f p =
          (pathYoneda Y).map (u₀ p τ) :=
      (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ (coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1).f p)
          (sieveInclusion_toSubspace f V Q hQ σ)).trans (Sigma.ι_comp_desc _ _))
    refine h₁.trans (Eq.symm ?_)
    refine (congrArg (sieveInclusion f Q σ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (CategoryStruct.comp (sieveInclusion f Q σ))
      (Category.assoc _ _ _).symm).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pathYoneda Y).map (g₀.f p))
      h₂).trans ?_)
    refine ((pathYoneda Y).map_comp _ _).symm.trans (congrArg (pathYoneda Y).map ?_)
    exact (pair₀.compatible p τ).symm
  have sq₂ : i ≫ ψ'.hom = φ'.hom ≫ gy₀ := by
    rw [hψ', hφ', ← Category.assoc, ← extendMap_comp, sq₀, extendMap_comp, Category.assoc,
      Category.assoc, naturalModuleExtend_naturality g₀ hB00 hC0]
  obtain ⟨a, b, h, H, ha, hb, hab, hH⟩ := exists_pair_comparison (i := i) (g := gy)
    (g' := gy₀) (fun q => extendMap_sieveToCover_split f Q q) hgy
    (fun q => extend_coverChains_projective f q)
    (fun q => inferInstanceAs (Projective ((pathYoneda Y).obj (T.X q))))
    (fun q hq => (coverChains f).isZero_extend_X naturalChainEmbedding q fun m h => by
      rw [naturalChainEmbedding_apply] at h
      omega)
    (fun q hq => (pathYoneda Y).map_isZero (hT0 q hq)) φ ψ sq₁ φ' ψ' sq₂
  let a' : B ⟶ B₀ := preimageChainMap (pathYoneda Y) a
  let b' : T ⟶ C₀ := preimageChainMap (pathYoneda Y) b
  have ea : ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map a' = a :=
    map_preimageChainMap _ _
  have eb : ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map b' = b :=
    map_preimageChainMap _ _
  have sq' : g ≫ b' = a' ≫ g₀ := by
    apply ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).map_injective
    rw [Functor.map_comp, Functor.map_comp, ea, eb]
    exact hab
  have ha' : homotopyEquivalences _ _ a' :=
    homotopyEquivalences_of_map (pathYoneda Y) a' (by rw [ea]; exact ha)
  have hb' : homotopyEquivalences _ _ b' :=
    homotopyEquivalences_of_map (pathYoneda Y) b' (by rw [eb]; exact hb)
  have m₁ : extendMap (coverChainMap f T vt hv.1 ≫ naturalModuleMap b') naturalChainEmbedding ≫
      naturalModuleExtend C₀ hC0 = ψ.hom ≫ b := by
    rw [extendMap_comp, Category.assoc, naturalModuleExtend_naturality b' hT0 hC0, eb, hψ,
      Category.assoc]
  have m₂ : extendMap (coverChainMap f C₀ v₀ pair₀.chain.1) naturalChainEmbedding ≫
      naturalModuleExtend C₀ hC0 = ψ'.hom := hψ'.symm
  let H₁ := (Homotopy.ofEq m₁).trans (H.trans (Homotopy.ofEq m₂.symm))
  have m₃ : extendMap ((k ≫ Φ) ≫ naturalModuleMap a') naturalChainEmbedding ≫
      naturalModuleExtend B₀ hB00 = extendMap k naturalChainEmbedding ≫ φ.hom ≫ a := by
    rw [extendMap_comp, extendMap_comp, Category.assoc, Category.assoc,
      naturalModuleExtend_naturality a' hB0 hB00, ea, hφ, Category.assoc]
  have m₄ : extendMap (coverChainsMap (f.comp (subspaceVal V)) π ≫
        coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1) naturalChainEmbedding ≫
      naturalModuleExtend B₀ hB00 = extendMap k naturalChainEmbedding ≫ φ'.hom := by
    rw [← sieveLift_toSubspace f V Q hQ π hW, Category.assoc, extendMap_comp, hφ',
      Category.assoc]
  let J₁ := (Homotopy.ofEq m₃).trans
    ((h.compLeft (extendMap k naturalChainEmbedding)).trans (Homotopy.ofEq m₄.symm))
  have eH : H₁.hom = H.hom := by
    funext i j
    simp [H₁, Homotopy.trans, Homotopy.ofEq]
  have eJ : J₁.hom = fun i j => (extendMap k naturalChainEmbedding).f i ≫ h.hom i j := by
    funext i j
    simp [J₁, Homotopy.trans, Homotopy.ofEq, Homotopy.compLeft]
  have v₁ : chainMapVertex f C₀ (coverChainMap f T vt hv.1 ≫ naturalModuleMap b') =
      fun p σ => vt p σ ≫ b'.f p := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    rw [map_chainMapVertex, (pathYoneda Y).map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Sigma.ι_comp_desc _ _))
  have v₂ : chainMapVertex f C₀ (coverChainMap f C₀ v₀ pair₀.chain.1) = v₀ := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    rw [map_chainMapVertex]
    exact Sigma.ι_comp_desc _ _
  have u₁ : chainMapVertex (f.comp ι) B₀ ((k ≫ Φ) ≫ naturalModuleMap a') =
      fun p σ => sieveVertex f V Q π hW B Φ p σ ≫ a'.f p := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    unfold sieveVertex
    rw [map_chainMapVertex, (pathYoneda Y).map_comp, map_chainMapVertex]
    exact (Category.assoc _ _ _).symm
  have u₂ : chainMapVertex (f.comp ι) B₀ (coverChainsMap (f.comp (subspaceVal V)) π ≫
        coverChainMap (f.comp (subspaceVal V)) B₀ u₀ pair₀.boundaryChain.1) =
      fun p σ => u₀ p (π.comp σ) := by
    funext p σ
    refine (pathYoneda Y).map_injective ?_
    rw [map_chainMapVertex]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coverInclusion_coverChainsMap (f.comp (subspaceVal V)) π p σ)).trans
      (Sigma.ι_comp_desc _ _))
  have hH₁ := isVertexHomotopy_of_homotopy f hC0 _ _ H₁
  rw [v₁, v₂, eH] at hH₁
  have hJ₁ := isVertexHomotopy_of_homotopy (f.comp ι) hB00 _ _ J₁
  rw [u₁, u₂, eJ] at hJ₁
  refine ⟨a', b', sq', ha', hb', _, _, hH₁, hJ₁, fun p σ => ?_⟩
  refine (pathYoneda Y).map_injective ?_
  rw [(pathYoneda Y).map_comp, map_homotopyVertex, map_homotopyVertex]
  have hn : naturalChainEmbedding.f p = (p : ℤ) := naturalChainEmbedding_apply p
  have h₁ : ((coverChains f).extendXIso naturalChainEmbedding hn).inv =
      ((coverChains f).extendXIso naturalChainEmbedding hn).inv := rfl
  have h₂ : coverInclusion f (ι.comp σ) ≫
      ((coverChains f).extendXIso naturalChainEmbedding hn).inv =
        coverInclusion (f.comp ι) σ ≫
          ((coverChains (f.comp ι)).extendXIso naturalChainEmbedding hn).inv ≫
            (extendMap k naturalChainEmbedding).f p ≫ i.f p := by
    have e : (extendMap k naturalChainEmbedding).f p ≫ i.f p =
        (extendMap (coverChainsMap f ι) naturalChainEmbedding).f p := by
      rw [← HomologicalComplex.comp_f, ← extendMap_comp, sieveLift_toCover]
    have e' : (extendMap (coverChainsMap f ι) naturalChainEmbedding).f p =
        ((coverChains (f.comp ι)).extendXIso naturalChainEmbedding hn).hom ≫
          (coverChainsMap f ι).f p ≫
            ((coverChains f).extendXIso naturalChainEmbedding hn).inv := extendMap_f _ _ hn
    rw [e, e']
    erw [Iso.inv_hom_id_assoc]
    exact (congrArg (· ≫ _) (coverInclusion_coverChainsMap f ι p σ).symm).trans
      (Category.assoc _ _ _)
  have h₃ : i.f p ≫ H.hom p ((p:ℤ)+1) = h.hom p ((p:ℤ)+1) ≫ gy₀.f ((p:ℤ)+1) := hH _ _
  exact comp_square_transfer _ _ _ _ _ _ _ _ _ h₂ h₃

include hW in
theorem isNondegeneratePair_iff_of_coverModels
    [QuasiIso (sieveToSubspace f V Q hQ)]
    (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (vt : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p)
    (hv : IsVertexChain f T vt) (hcm : IsCoverModel f T vt)
    (hT0 : ∀ j : ℤ, j < 0 → IsZero (T.X j))
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (hB0 : ∀ j : ℤ, j < 0 → IsZero (B.X j))
    (g : B ⟶ T) (hg : ∀ i, IsSplitMono (g.f i))
    (Φ : sieveChains f Q ⟶ naturalModule B) [QuasiIso Φ]
    (sq : Φ ≫ naturalModuleMap g = sieveChainsToCover f Q ≫ coverChainMap f T vt hv.1)
    (C₀ : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v₀ : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ C₀.X p)
    (B₀ : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (u₀ : ∀ (p : ℕ) (σ : C(Simplex p, V)),
      pathObj (f (subspaceVal V (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B₀.X p)
    (g₀ : B₀ ⟶ C₀) (pair₀ : VertexPair f (subspaceVal V) C₀ v₀ B₀ u₀ g₀)
    (hcm₀ : IsCoverModel f C₀ v₀) (hbm₀ : IsCoverModel (f.comp (subspaceVal V)) B₀ u₀)
    (hC0 : ∀ j : ℤ, j < 0 → IsZero (C₀.X j)) (hB00 : ∀ j : ℤ, j < 0 → IsZero (B₀.X j)) :
    ∃ pair : VertexPair f ((subspaceVal V).comp π) T vt B (sieveVertex f V Q π hW B Φ) g,
      ∀ (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) (y : ∀ p : ℕ, Chains ℤ W p)
        (hz : ∀ p : ℕ, (p : ℤ) = n-1 →
          boundary ℤ p (z (p+1)) = push ℤ ((subspaceVal V).comp π) p (y p))
        (hz₀ : ∀ p : ℕ, (p : ℤ) = n-1 →
          boundary ℤ p (z (p+1)) = push ℤ (subspaceVal V) p (push ℤ π p (y p))),
        IsNondegeneratePair pair n z y hz ↔
          IsNondegeneratePair pair₀ n z (fun p => push ℤ π p (y p)) hz₀ := by
  let ι := (subspaceVal V).comp π
  have pair := vertexPair_sieveVertex f V Q π hW T vt hv B hB0 g hg Φ sq
  refine ⟨pair, fun n z y hz hz₀ => ?_⟩
  obtain ⟨a', b', sq', ha', hb', H, J, hH, hJ, hc⟩ := exists_sieveModel_comparison f V Q hQ π hW
    T vt hv hcm hT0 B hB0 g hg Φ sq C₀ v₀ B₀ u₀ g₀ pair₀ hcm₀ hbm₀ hC0 hB00
  have pair₁ : VertexPair f ι C₀ (fun p σ => vt p σ ≫ b'.f p) B₀
      (fun p σ => sieveVertex f V Q π hW B Φ p σ ≫ a'.f p) g₀ := by
    refine ⟨isVertexChain_map f b' hC0 vt hv,
      isVertexChain_map (f.comp ι) a' hB00 _ pair.boundaryChain, pair₀.split, fun p σ => ?_⟩
    have e := congrArg (fun m : B ⟶ C₀ => m.f p) sq'
    change g.f p ≫ b'.f p = a'.f p ≫ g₀.f p at e
    rw [pair.compatible p σ, Category.assoc, e, Category.assoc]
  have pair₂ : VertexPair f ι C₀ v₀ B₀ (fun p σ => u₀ p (π.comp σ)) g₀ := by
    refine ⟨pair₀.chain, ?_, pair₀.split, fun p σ => pair₀.compatible p (π.comp σ)⟩
    exact ⟨fun p σ => pair₀.boundaryChain.1 p (π.comp σ),
      fun σ => pair₀.boundaryChain.2 (π.comp σ)⟩
  refine (isNondegeneratePair_iff_of_map pair pair₁ a' b' sq' ha' hb' (fun _ _ => rfl)
    (fun _ _ => rfl) n z y hz).trans ?_
  refine (isNondegeneratePair_iff_of_homotopy pair₁ pair₂ H J hH hJ hc n z y hz).trans ?_
  exact isNondegeneratePair_comp f (subspaceVal V) π B₀ u₀ pair₀ pair₂ n z y hz hz₀

end Comparison

end Novikov
