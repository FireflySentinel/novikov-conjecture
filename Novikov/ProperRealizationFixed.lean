module

public import Novikov.ProperRealizationOrder
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial

namespace Novikov

universe u

variable {V W : Type u}

theorem codiscreteModelVertices_map (e : V ≃ W) (z : RealizationModel (codiscreteNerve V)) :
    codiscreteModelVertices (realizationModelMap (nerveMap (Codiscrete.functorOfFun e)) z) =
      (codiscreteModelVertices z).image e := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  change t.weights.support.image (fun i => e (x.obj i).as)=(t.weights.support.image (fun i => (x.obj i).as)).image e
  rw [Finset.image_image]
  rfl

theorem codiscreteModelPrecedes_map (e : V ≃ W) (z : RealizationModel (codiscreteNerve V)) (v w : V) :
    codiscreteModelPrecedes (e v) (e w) (realizationModelMap (nerveMap (Codiscrete.functorOfFun e)) z) ↔
      codiscreteModelPrecedes v w z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  change ((e w) ∈ (t.weights.support.image (fun i => e (x.obj i).as))) ∧
      (∃ i ∈ t.weights.support, e (x.obj i).as=e v ∧ ∀ j ∈ t.weights.support, e (x.obj j).as=e w → i<j) ↔
    w∈simplexVertices x t ∧ (∃ i ∈ t.weights.support, (x.obj i).as=v ∧ ∀ j ∈ t.weights.support, (x.obj j).as=w → i<j)
  simp only [simplexVertices,Finset.mem_image,e.apply_eq_iff_eq]

theorem codiscreteVertexRank_map (e : V ≃ W) (z : RealizationModel (codiscreteNerve V)) (v : V) :
    codiscreteVertexRank (realizationModelMap (nerveMap (Codiscrete.functorOfFun e)) z) (e v) = codiscreteVertexRank z v := by
  unfold codiscreteVertexRank
  rw [codiscreteModelVertices_map]
  have h : ((codiscreteModelVertices z).image e).filter (fun w =>
      codiscreteModelPrecedes w (e v) (realizationModelMap (nerveMap (Codiscrete.functorOfFun e)) z)) =
      ((codiscreteModelVertices z).filter (fun w => codiscreteModelPrecedes w v z)).image e := by
    ext w
    obtain ⟨a,rfl⟩ := e.surjective w
    simp only [Finset.mem_filter,Finset.mem_image,e.apply_eq_iff_eq,codiscreteModelPrecedes_map]
    aesop
  rw [h,Finset.card_image_of_injective _ e.injective]

variable {G : Type u} [Group G]

abbrev ProperModel := RealizationModel (properClassifyingSSet G)

def properModelAction (g : G) (z : ProperModel (G:=G)) : ProperModel (G:=G) :=
  realizationModelMap (properClassifyingAction G g) z

theorem properModelFixed_vertex (K : Subgroup G) (z : ProperModel (G:=G))
    (hz : ∀ g : K, properModelAction (g:G) z=z) {v : ProperOrbitVertex G}
    (hv : v∈codiscreteModelVertices z) (g : K) : (g:G) • v=v := by
  let e : ProperOrbitVertex G ≃ ProperOrbitVertex G := MulAction.toPerm (g:G)
  have hV := codiscreteModelVertices_map e z
  change codiscreteModelVertices (properModelAction (g:G) z)=(codiscreteModelVertices z).image e at hV
  rw [hz g] at hV
  have hv' : e v∈codiscreteModelVertices z := by rw [hV]; exact Finset.mem_image_of_mem e hv
  have hR := codiscreteVertexRank_map e z v
  change codiscreteVertexRank (properModelAction (g:G) z) (e v)=codiscreteVertexRank z v at hR
  rw [hz g] at hR
  change e v=v
  by_contra h
  rcases codiscreteModelPrecedes_total z hv' hv h with hlt|hgt
  · exact (ne_of_lt (codiscreteVertexRank_lt z hv' hlt)) hR
  · exact (ne_of_lt (codiscreteVertexRank_lt z hv hgt)) hR.symm

def properModelFixedSet (K : Subgroup G) : Set (ProperModel (G:=G)) :=
  {z | ∀ g : K, properModelAction (g:G) z=z}

theorem properModelFixed_range (K : Subgroup G) :
    Set.range (realizationModelMap (properFixedSubcomplex K).ι) = properModelFixedSet K := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩ g
    obtain ⟨⟨n,p,t⟩,rfl⟩ := Quot.mk_surjective x
    have hp : (properClassifyingAction G (g:G)).app (op n) p.val=p.val := by
      fapply CategoryTheory.Functor.ext
      · intro i
        exact congrArg Codiscrete.mk (p.property i g)
      · intro i j f
        exact Subsingleton.elim _ _
    change realizationModelMk _ n ((properClassifyingAction G (g:G)).app (op n) p.val) t=
      realizationModelMk _ n p.val t
    rw [hp]
  · intro hz
    change ∀ g : K, properModelAction (g:G) z=z at hz
    obtain ⟨⟨n,p,t⟩,rfl⟩ := Quot.mk_surjective z
    have h : realizationCarrierRaw (properFixedSubcomplex K) (realizationRawMk _ n p t) := by
      intro i g
      exact properModelFixed_vertex K _ hz (Finset.mem_image_of_mem _ (simplexSupportIncl_mem t i)) g
    exact ⟨realizationCarrierLiftRaw (properFixedSubcomplex K) _ h,realizationCarrierLiftRaw_map _ _ h⟩

def ProperClassifyingSpace (G : Type u) [Group G] := SSet.toTop.obj (properClassifyingSSet G)

instance : TopologicalSpace (ProperClassifyingSpace G) := inferInstanceAs (TopologicalSpace (SSet.toTop.obj (properClassifyingSSet G)))

def properClassifyingSpaceAction (g : G) (z : ProperClassifyingSpace G) : ProperClassifyingSpace G :=
  SSet.toTop.map (properClassifyingAction G g) z

def properClassifyingFixedSpace (K : Subgroup G) : Set (ProperClassifyingSpace G) :=
  {z | ∀ g : K, properClassifyingSpaceAction (g:G) z=z}

theorem properClassifyingFixedSpace_range (K : Subgroup G) :
    Set.range (SSet.toTop.map (properFixedSubcomplex K).ι) = properClassifyingFixedSpace K := by
  ext z
  let e := realizationModelIso (properClassifyingSSet G)
  have he : realizationFromModel (properClassifyingSSet G) (realizationToModel (properClassifyingSSet G) z)=z :=
    ConcreteCategory.congr_hom (realizationFromModel_toModel (properClassifyingSSet G)) z
  have hInj : Function.Injective (realizationFromModel (properClassifyingSSet G)) :=
    (TopCat.homeoOfIso e.symm).injective
  constructor
  · rintro ⟨x,rfl⟩ g
    let y := realizationToModel (properFixedSubcomplex K : SSet.{u}) x
    have hY : realizationFromModel (properFixedSubcomplex K : SSet.{u}) y=x :=
      ConcreteCategory.congr_hom (realizationFromModel_toModel (properFixedSubcomplex K : SSet.{u})) x
    have h := (Set.ext_iff.mp (properModelFixed_range K)) (realizationModelMap (properFixedSubcomplex K).ι y)
    have h' : ∀ g : K, properModelAction (g:G) (realizationModelMap (properFixedSubcomplex K).ι y)=
        realizationModelMap (properFixedSubcomplex K).ι y := h.mp ⟨y,rfl⟩
    have hNat := realizationModel_naturality (properClassifyingAction G (g:G)) (realizationModelMap (properFixedSubcomplex K).ι y)
    change realizationFromModel (properClassifyingSSet G) (properModelAction (g:G) (realizationModelMap (properFixedSubcomplex K).ι y)) = _ at hNat
    rw [h' g,realizationModel_naturality,hY] at hNat
    exact hNat.symm
  · intro hz
    have hFixed : ∀ g : K, properModelAction (g:G) (realizationToModel (properClassifyingSSet G) z)=
        realizationToModel (properClassifyingSSet G) z := by
      intro g
      apply hInj
      change realizationFromModel _ (realizationModelMap (properClassifyingAction G (g:G)) (realizationToModel (properClassifyingSSet G) z)) = realizationFromModel _ (realizationToModel (properClassifyingSSet G) z)
      rw [realizationModel_naturality,he]
      exact hz g
    obtain ⟨y,hy⟩ := (Set.ext_iff.mp (properModelFixed_range K) _).mpr hFixed
    refine ⟨realizationFromModel (properFixedSubcomplex K : SSet.{u}) y,?_⟩
    rw [← realizationModel_naturality,hy,he]

def properClassifyingFixedHomeomorph (K : Subgroup G) :
    SSet.toTop.obj (fixedProperNerve K) ≃ₜ properClassifyingFixedSpace K :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (fixedNerveSubcomplexIso K))).trans
    ((realization_subcomplex_closedEmbedding (properFixedSubcomplex K)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (properClassifyingFixedSpace_range K)))

end Novikov
