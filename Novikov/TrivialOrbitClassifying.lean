module

public import Novikov.RelativeAssemblyConstant
public import Novikov.ClassifyingHomologyComparison
public import Novikov.OrbitHomotopy
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Novikov

universe u v

variable (G : Type u) [Group G]

abbrev trivialOrbitObject : (Orbit.TrivialOrbits G).FullSubcategory := ⟨⟨⊥⟩, rfl⟩

theorem trivialOrbitObject_eq (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    trivialOrbitObject G = K := by
  rcases K with ⟨⟨H⟩, h⟩
  change H = ⊥ at h
  subst H
  rfl

theorem trivialOrbitPoint_fixed (x : G ⧸ (⊥ : Subgroup G)) :
    ∀ h ∈ (⊥ : Subgroup G), h • x = x := by
  intro h hh
  have e : h = 1 := Subgroup.mem_bot.mp hh
  subst h
  exact one_smul G _

def trivialOrbitArrow (g : G) :
    (trivialOrbitObject G) ⟶ (trivialOrbitObject G) :=
  ObjectProperty.homMk (mapFromFixedPoint (⊥ : Subgroup G) ((g⁻¹ : G) : G ⧸ (⊥ : Subgroup G))
    (trivialOrbitPoint_fixed G _))

abbrev trivialOrbitActionMap (f : trivialOrbitObject G ⟶ trivialOrbitObject G) :
    (G ⧸ (⊥ : Subgroup G)) →[G] (G ⧸ (⊥ : Subgroup G)) :=
  f.hom

@[simp]
theorem trivialOrbitArrow_apply (g a : G) :
    trivialOrbitActionMap G (trivialOrbitArrow G g) (a : G ⧸ (⊥ : Subgroup G)) =
      (↑(a * g⁻¹) : G ⧸ (⊥ : Subgroup G)) := by
  change mapFromFixedPoint (⊥ : Subgroup G) ((g⁻¹ : G) : G ⧸ (⊥ : Subgroup G))
    (trivialOrbitPoint_fixed G _) (a : G ⧸ (⊥ : Subgroup G)) = _
  rw [mapFromFixedPoint_apply, MulAction.Quotient.smul_coe]
  rfl

def groupToTrivialOrbit : SingleObj G ⥤ (Orbit.TrivialOrbits G).FullSubcategory where
  obj _ := trivialOrbitObject G
  map f := trivialOrbitArrow G f
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply orbitMap_base_ext (⊥ : Subgroup G)
    change trivialOrbitActionMap G (trivialOrbitArrow G (1 : G)) ((1 : G) : G ⧸ (⊥ : Subgroup G)) =
      ((1 : G) : G ⧸ (⊥ : Subgroup G))
    rw [trivialOrbitArrow_apply, inv_one, mul_one]
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply orbitMap_base_ext (⊥ : Subgroup G)
    change trivialOrbitActionMap G (trivialOrbitArrow G (g * f)) ((1 : G) : G ⧸ (⊥ : Subgroup G)) =
      trivialOrbitActionMap G (trivialOrbitArrow G g)
        (trivialOrbitActionMap G (trivialOrbitArrow G f) ((1 : G) : G ⧸ (⊥ : Subgroup G)))
    simp only [trivialOrbitArrow_apply, one_mul, mul_inv_rev]

instance groupToTrivialOrbit_faithful : (groupToTrivialOrbit G).Faithful where
  map_injective := by
    intro X Y f g h
    have e := congrArg
      (fun k : trivialOrbitObject G ⟶ trivialOrbitObject G =>
        trivialOrbitActionMap G k ((1 : G) : G ⧸ (⊥ : Subgroup G))) h
    change trivialOrbitActionMap G (trivialOrbitArrow G (f : G)) ((1 : G) : G ⧸ (⊥ : Subgroup G)) =
      trivialOrbitActionMap G (trivialOrbitArrow G (g : G)) ((1 : G) : G ⧸ (⊥ : Subgroup G)) at e
    simp only [trivialOrbitArrow_apply, one_mul] at e
    have he := congrArg (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) → G) e
    change (f : G)⁻¹ = (g : G)⁻¹ at he
    exact inv_injective he

instance groupToTrivialOrbit_full : (groupToTrivialOrbit G).Full where
  map_surjective := by
    intro X Y f
    change trivialOrbitObject G ⟶ trivialOrbitObject G at f
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (trivialOrbitActionMap G f ((1 : G) : G ⧸ (⊥ : Subgroup G)))
    refine ⟨g⁻¹, ?_⟩
    apply ObjectProperty.hom_ext
    apply orbitMap_base_ext (⊥ : Subgroup G)
    change trivialOrbitActionMap G (trivialOrbitArrow G g⁻¹) ((1 : G) : G ⧸ (⊥ : Subgroup G)) = _
    rw [trivialOrbitArrow_apply, inv_inv, one_mul]
    exact hg

instance groupToTrivialOrbit_essSurj : (groupToTrivialOrbit G).EssSurj := by
  apply Functor.essSurj_of_surj
  intro K
  have h : (groupToTrivialOrbit G).obj (SingleObj.star G) = K := by
    change trivialOrbitObject G = K
    exact trivialOrbitObject_eq G K
  exact ⟨SingleObj.star G, h⟩

instance groupToTrivialOrbit_isEquivalence : (groupToTrivialOrbit G).IsEquivalence where
  faithful := groupToTrivialOrbit_faithful G
  full := groupToTrivialOrbit_full G
  essSurj := groupToTrivialOrbit_essSurj G

def groupTrivialOrbitEquivalence : SingleObj G ≌ (Orbit.TrivialOrbits G).FullSubcategory :=
  (groupToTrivialOrbit G).asEquivalence

def trivialOrbitNerveHomologyIso (p : ℕ) (R : ModuleCat.{max u v} ℚ) :
    ((nerve (SingleObj G)).chainComplex R).homology p ≅
      ((nerve (Orbit.TrivialOrbits G).FullSubcategory).chainComplex R).homology p := by
  let e : SingleObj G ≌ (Orbit.TrivialOrbits G).FullSubcategory := groupTrivialOrbitEquivalence G
  let a : nerve (SingleObj G) ⟶ nerve (Orbit.TrivialOrbits G).FullSubcategory := {
    app _ := TypeCat.ofHom fun x => x ⋙ e.functor
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; rfl }
  let b : nerve (Orbit.TrivialOrbits G).FullSubcategory ⟶ nerve (SingleObj G) := {
    app _ := TypeCat.ofHom fun x => x ⋙ e.inverse
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; rfl }
  let H : SSet.{u} ⥤ ModuleCat.{max u v} ℚ := SSet.homologyFunctor R p
  have hab : H.map (a ≫ b) = H.map (𝟙 (nerve (SingleObj G))) :=
    (nerveNaturalHomotopy e.unitIso.inv).congr_homologyMap R p
  have hba : H.map (b ≫ a) = H.map (𝟙 (nerve (Orbit.TrivialOrbits G).FullSubcategory)) :=
    (nerveNaturalHomotopy e.counitIso.hom).congr_homologyMap R p
  refine ⟨H.map a, H.map b, ?_, ?_⟩
  · exact (H.map_comp a b).symm.trans (hab.trans (H.map_id _))
  · exact (H.map_comp b a).symm.trans (hba.trans (H.map_id _))

end Novikov
