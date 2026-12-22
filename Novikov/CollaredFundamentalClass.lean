module

public import Novikov.ClosedFundamentalClass
public import Novikov.SymmetricSignatureAssemblyPreimage

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Set
open scoped _root_.Topology
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

def absoluteChainsIso (X : TopCat.{0}) :
    LocalHomology.Cycles.integralSingularChains X ≅ oaiIntegralChain (singularComplex ℤ X) :=
  RealLocalHomology.Cycles.coefficientIso.app X ≪≫ integralSingularOAI_iso X

theorem absoluteChainsIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    LocalHomology.Cycles.integralSingularChainFunctor.map f ≫ (absoluteChainsIso Y).hom =
      (absoluteChainsIso X).hom ≫ oaiIntegralChainMap (inducedMap ℤ f.hom) := by
  change LocalHomology.Cycles.integralSingularChainFunctor.map f ≫
      (RealLocalHomology.Cycles.coefficientIso.hom.app Y ≫ (integralSingularOAI_iso Y).hom) =
    (RealLocalHomology.Cycles.coefficientIso.hom.app X ≫ (integralSingularOAI_iso X).hom) ≫
      oaiIntegralChainMap (inducedMap ℤ f.hom)
  rw [← Category.assoc, RealLocalHomology.Cycles.coefficientIso.hom.naturality, Category.assoc,
    Category.assoc, integralSingularOAI_iso_natural]

def relativeChainsIso (X : TopCat.{0}) (U : Set X) :
    LocalHomology.Cycles.relativeSingularChains X U ≅ oaiIntegralChain (Relative.complex ℤ U) :=
  cokernel.mapIso _ (oaiIntegralRelativeInclusion X U) (absoluteChainsIso (TopCat.of U))
    (absoluteChainsIso X) (absoluteChainsIso_natural (LocalHomology.Cycles.subspaceInclusion X U)) ≪≫
      oaiIntegralRelativeCokernelIso X U

theorem relativeChainsIso_projection (X : TopCat.{0}) (U : Set X) :
    LocalHomology.Cycles.relativeChainProjection X U ≫ (relativeChainsIso X U).hom =
      (absoluteChainsIso X).hom ≫ oaiIntegralRelativeProjection X U := by
  rw [← oaiIntegralRelativeCokernelIso_projection, ← Category.assoc]
  unfold relativeChainsIso
  rw [Iso.trans_hom, ← Category.assoc]
  exact congrArg (· ≫ (oaiIntegralRelativeCokernelIso X U).hom) (cokernel.π_desc _ _ _)

theorem relativeChainsIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {U : Set X} {V : Set Y}
    (h : MapsTo f U V) :
    LocalHomology.Cycles.relativeSingularChainsMap f h ≫ (relativeChainsIso Y V).hom =
      (relativeChainsIso X U).hom ≫
        oaiIntegralChainMap (Relative.inducedMap ℤ U V f.hom h) := by
  apply (cancel_epi (LocalHomology.Cycles.relativeChainProjection X U)).mp
  have hsq : oaiIntegralChainMap (inducedMap ℤ f.hom) ≫ oaiIntegralRelativeProjection Y V =
      oaiIntegralRelativeProjection X U ≫
        oaiIntegralChainMap (Relative.inducedMap ℤ U V f.hom h) := by
    apply HomologicalComplex.Hom.ext
    funext n
    rfl
  rw [LocalHomology.Cycles.relativeChainProjection_naturality_assoc, relativeChainsIso_projection,
    ← Category.assoc, absoluteChainsIso_natural, Category.assoc, hsq,
    reassoc_of% (relativeChainsIso_projection X U)]

def relativeEquivChains (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    LocalHomology.Cycles.relativeSingularHomology X U n ≃ₗ[ℤ] Relative.Homology ℤ U n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (relativeChainsIso X U)).toLinearEquiv.trans (oaiIntegralHomologyEquiv (Relative.complex ℤ U) n)

theorem relativeEquivChains_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {U : Set X} {V : Set Y}
    (h : MapsTo f U V) (n : ℕ) (a : LocalHomology.Cycles.relativeSingularHomology X U n) :
    relativeEquivChains Y V n (LocalHomology.Cycles.relativeSingularHomologyMap f h n a) =
      (Relative.inducedMap ℤ U V f.hom h).homologyMap n (relativeEquivChains X U n a) := by
  have hm := congrArg (fun g => HomologicalComplex.homologyMap g n) (relativeChainsIso_natural f h)
  simp only [HomologicalComplex.homologyMap_comp] at hm
  refine Eq.trans ?_ (oaiIntegralHomologyEquiv_natural (Relative.inducedMap ℤ U V f.hom h) n _)
  exact congrArg (oaiIntegralHomologyEquiv (Relative.complex ℤ V) n) (ConcreteCategory.congr_hom hm a)

theorem relativeInducedMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {U : Set X} {V : Set Y} {T : Set Z} (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f U V) (hg : MapsTo g V T) (n : ℕ) (a : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ V T g hg).homologyMap n
        ((Relative.inducedMap ℤ U V f hf).homologyMap n a) =
      (Relative.inducedMap ℤ U T (g.comp f) (hg.comp hf)).homologyMap n a := by
  have h : (Relative.inducedMap ℤ V T g hg).comp (Relative.inducedMap ℤ U V f hf) =
      Relative.inducedMap ℤ U T (g.comp f) (hg.comp hf) := by
    apply ChainMap.ext
    funext k
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (Chains.supportedComplex ℤ U).shortExact.surjective k x
    change (Chains.supportedComplex ℤ T).projection.f k (Chains.push ℤ g k (Chains.push ℤ f k x)) =
      (Chains.supportedComplex ℤ T).projection.f k (Chains.push ℤ (g.comp f) k x)
    exact congrArg _ (push_comp ℤ f g k x)
  rw [← h, ChainMap.homologyMap_comp]
  rfl

theorem relativeExcision_of_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {U : Set X} {V : Set Y} (hU : U = f ⁻¹' V) (h : MapsTo f U V)
    (hV : IsOpen V) (hf : Topology.IsOpenEmbedding f) (hc : range f ∪ V = univ) :
    (Relative.inducedMap ℤ U V f h).QuasiIso := by
  subst hU
  exact Relative.excision ℤ f hV hf hc

section Interior

variable (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℝ) M]

def orientedChainClass (x : M) : Relative.Homology ℤ ({x}ᶜ : Set M) d :=
  relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) d (orientedLocalClass d x)

def orientedChainCoordinate (x : M) : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ :=
  (relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) d).symm.trans
    (chartIso d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x) d ≪≫
      RealLocalHomology.Cycles.topIso d).toLinearEquiv

theorem orientedChainCoordinate_class (x : M) :
    orientedChainCoordinate d x (orientedChainClass d x) = 1 := by
  have key {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ≅ M₂) (g : M₂ ≅ M₃) (y : M₃) :
      (f ≪≫ g).toLinearEquiv (f.inv (g.inv y)) = y :=
    ConcreteCategory.congr_hom (f ≪≫ g).inv_hom_id y
  have h : orientedLocalClass d x =
      (chartIso d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x) d).inv
        ((RealLocalHomology.Cycles.topIso d).inv (1 : ℤ)) := by
    unfold orientedLocalClass chartLocalClass
    rfl
  exact (congrArg (chartIso d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x) d ≪≫
      RealLocalHomology.Cycles.topIso d).toLinearEquiv
    (((relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) d).symm_apply_apply _).trans h)).trans
      (key (chartIso d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x) d)
        (RealLocalHomology.Cycles.topIso d) (1 : ℤ))

def CompatibleLocalClasses (o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) : Prop :=
  ∀ x : M, ∃ V ∈ 𝓝 x, ∀ C ⊆ V, IsCompact C → ∃ b : Relative.Homology ℤ Cᶜ d, ∀ y (hy : y ∈ C),
    (Relative.inducedMap ℤ Cᶜ ({y}ᶜ : Set M) (ContinuousMap.id M)
      (fun z hz (h : z = y) => hz (by rw [h]; exact hy))).homologyMap d b = o y

omit [T2Space M] [ChartedSpace (Fin d → ℝ) M] in
theorem relativeEquivChains_toPoint (K : Set M) (x : M) (hx : x ∈ K)
    (c : LocalHomology.Cycles.relativeSingularHomology (TopCat.of M) Kᶜ d) :
    (Relative.inducedMap ℤ Kᶜ ({x}ᶜ : Set M) (ContinuousMap.id M)
        (fun y hy (h : y = x) => hy (by rw [h]; exact hx))).homologyMap d
          (relativeEquivChains (TopCat.of M) Kᶜ d c) =
      relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) d
        (LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx d c) :=
  (relativeEquivChains_natural (𝟙 (TopCat.of M)) _ d c).symm

theorem existsUnique_chainClass_of_compatible
    (o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) (ho : CompatibleLocalClasses d o)
    (K : Set M) (hK : IsCompact K) :
    ∃! b : Relative.Homology ℤ Kᶜ d, ∀ x (hx : x ∈ K),
      (Relative.inducedMap ℤ Kᶜ ({x}ᶜ : Set M) (ContinuousMap.id M)
        (fun y hy (h : y = x) => hy (by rw [h]; exact hx))).homologyMap d b = o x := by
  have hμ : ∀ x : M, ∃ V ∈ 𝓝 x, ∀ C ⊆ V, IsCompact C →
      ∃ a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) C d,
        ∀ y (hy : y ∈ C),
          LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) C y hy d a =
            (relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) d).symm (o y) := by
    intro x
    obtain ⟨V, hV, h⟩ := ho x
    refine ⟨V, hV, fun C hCV hC => ?_⟩
    obtain ⟨b, hb⟩ := h C hCV hC
    refine ⟨(relativeEquivChains (TopCat.of M) Cᶜ d).symm b, fun y hy => ?_⟩
    apply (relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) d).injective
    rw [LinearEquiv.apply_symm_apply, ← hb y hy]
    refine (relativeEquivChains_toPoint d C y hy _).symm.trans ?_
    rw [LinearEquiv.apply_symm_apply]
  obtain ⟨a, ha, huniq⟩ := existsUnique_fundamentalClass_of_compatible d
    (fun x => (relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) d).symm (o x)) hμ K hK
  refine ⟨relativeEquivChains (TopCat.of M) Kᶜ d a, fun x hx => ?_, fun b hb => ?_⟩
  · rw [relativeEquivChains_toPoint d K x hx a, ha x hx, LinearEquiv.apply_symm_apply]
  · obtain ⟨c, rfl⟩ := (relativeEquivChains (TopCat.of M) Kᶜ d).surjective b
    refine congrArg _ (huniq c fun x hx => ?_)
    apply (relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) d).injective
    rw [LinearEquiv.apply_symm_apply, ← hb x hx]
    exact (relativeEquivChains_toPoint d K x hx c).symm

theorem compatibleLocalClasses_oriented (hpos : PositivelyOriented d M) :
    CompatibleLocalClasses d (orientedChainClass d (M := M)) := by
  intro x
  obtain ⟨V, hV, hVc⟩ := (ChartedSpace.locallyCompactSpace (Fin d → ℝ) M).local_compact_nhds x
    univ Filter.univ_mem
  refine ⟨V, hV, fun C _ hC => ?_⟩
  obtain ⟨a, ha, -⟩ := existsUnique_orientedFundamentalClass d (M := M) hpos C hC
  refine ⟨relativeEquivChains (TopCat.of M) Cᶜ d a, fun y hy => ?_⟩
  rw [relativeEquivChains_toPoint d C y hy a, ha y hy]
  rfl

theorem existsUnique_chainFundamentalClass (hpos : PositivelyOriented d M)
    (K : Set M) (hK : IsCompact K) :
    ∃! b : Relative.Homology ℤ Kᶜ d, ∀ x (hx : x ∈ K),
      (Relative.inducedMap ℤ Kᶜ ({x}ᶜ : Set M) (ContinuousMap.id M)
        (fun y hy (h : y = x) => hy (by rw [h]; exact hx))).homologyMap d b =
        orientedChainClass d x :=
  existsUnique_chainClass_of_compatible d _ (compatibleLocalClasses_oriented d hpos) K hK

end Interior

namespace ManifoldCollar

variable {W : TopCat.{0}} {A : Set W} (K : ManifoldCollar W A)

def lowSet (ε : ℝ) : Set W := {x | K.boundaryCoordinate x < ε}

theorem isOpen_lowSet (ε : ℝ) : IsOpen (K.lowSet ε) :=
  isOpen_lt K.boundaryCoordinate_continuous continuous_const

theorem subset_lowSet {ε : ℝ} (hε : 0 < ε) : A ⊆ K.lowSet ε := fun x hx => by
  change K.boundaryCoordinate x < ε
  rwa [(K.boundaryCoordinate_eq_zero_iff x).mpr hx]

theorem lowSet_subset_carrier {ε : ℝ} (hε : ε ≤ 1) : K.lowSet ε ⊆ K.carrier := by
  intro x hx
  by_contra h
  have h1 : K.boundaryCoordinate x = 1 := by
    rw [boundaryCoordinate, dite_eq_right h]
  change K.boundaryCoordinate x < ε at hx
  linarith

theorem embed_chart_symm (x : K.carrier) : K.embed (K.chart.symm x) = x.val := by
  change (K.chart (K.chart.symm x)).val = x.val
  rw [K.chart.apply_symm_apply]

theorem embed_zero (a : A) : K.embed (a, 0) = a.val := K.zero_apply a

theorem chart_symm_boundary (a : A) (h : a.val ∈ K.carrier) :
    K.chart.symm ⟨a.val, h⟩ = (a, 0) := by
  apply K.chart.injective
  rw [K.chart.apply_symm_apply]
  exact Subtype.ext (K.zero_apply a).symm

theorem quasiIso_lowSet {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Relative.inducedMap ℤ A (K.lowSet ε) (ContinuousMap.id W)
      (K.subset_lowSet hε)).QuasiIso := by
  have hcar : ∀ x : K.lowSet ε, x.val ∈ K.carrier := fun x => K.lowSet_subset_carrier hε1 x.property
  let q : C(K.lowSet ε, A × unitInterval) :=
    ⟨fun x => K.chart.symm ⟨x.val, hcar x⟩,
      K.chart.symm.continuous.comp (continuous_subtype_val.subtype_mk hcar)⟩
  have hq (x : K.lowSet ε) : ((q x).2 : ℝ) < ε := by
    have h : K.boundaryCoordinate x.val = ((q x).2 : ℝ) := by
      rw [boundaryCoordinate, dite_eq_left (hcar x)]
      rfl
    rw [← h]
    exact x.property
  let r : C(K.lowSet ε, A) := ⟨fun x => (q x).1, continuous_fst.comp q.continuous⟩
  let g := Relative.restrictMap A (K.lowSet ε) (ContinuousMap.id W) (K.subset_lowSet hε)
  have hrg : r.comp g = ContinuousMap.id A := by
    apply ContinuousMap.ext
    intro a
    exact congrArg Prod.fst (K.chart_symm_boundary a (hcar (g a)))
  have hH (p : unitInterval × K.lowSet ε) :
      K.embed ((q p.2).1, p.1 * (q p.2).2) ∈ K.lowSet ε := by
    change K.boundaryCoordinate (K.embed ((q p.2).1, p.1 * (q p.2).2)) < ε
    rw [K.boundaryCoordinate_embed]
    refine lt_of_le_of_lt ?_ (hq p.2)
    exact mul_le_of_le_one_left (q p.2).2.2.1 p.1.2.2
  have hgr : (g.comp r).Homotopic (ContinuousMap.id (K.lowSet ε)) := by
    refine ⟨{
      toFun := fun p => ⟨K.embed ((q p.2).1, p.1 * (q p.2).2), hH p⟩
      continuous_toFun := ?_
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · refine Continuous.subtype_mk ?_ hH
      exact (continuous_subtype_val.comp K.chart.continuous).comp
        ((continuous_fst.comp (q.continuous.comp continuous_snd)).prodMk
          (continuous_fst.mul (continuous_snd.comp (q.continuous.comp continuous_snd))))
    · apply Subtype.ext
      change K.embed ((q x).1, 0 * (q x).2) = ((q x).1).val
      rw [zero_mul]
      exact K.embed_zero _
    · apply Subtype.ext
      change K.embed ((q x).1, 1 * (q x).2) = x.val
      rw [one_mul]
      exact K.embed_chart_symm ⟨x.val, hcar x⟩
  refine Relative.quasiIso_of_pair ℤ A (K.lowSet ε) (ContinuousMap.id W) (K.subset_lowSet hε)
    (fun n => ?_) (Homology.quasiIso_of_homotopy_inverse ℤ g r (hrg ▸ .refl _) hgr)
  rw [inducedMap_id, ChainMap.homologyMap_id]
  exact Function.bijective_id

variable [T2Space W] [CompactSpace W]

include K in
theorem exists_collaredRelativeClass_of_compatible (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (o : ∀ x : ↥(Aᶜ), Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n+1))
    (ho : CompatibleLocalClasses (n+1) o) :
    ∃ β : Relative.Homology ℤ A (n+1), ∀ (x : W) (hx : x ∉ A),
      (Relative.inducedMap ℤ A ({x}ᶜ : Set W) (ContinuousMap.id W)
          (fun y hy (h : y = x) => hx (by rw [← h]; exact hy))).homologyMap (n+1) β =
        (Relative.inducedMap ℤ ({⟨x, hx⟩}ᶜ : Set (↥(Aᶜ))) ({x}ᶜ : Set W) (Chains.inclusion Aᶜ)
          (fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h)))).homologyMap (n+1)
            (o ⟨x, hx⟩) := by
  let f : C(↥(Aᶜ), W) := Chains.inclusion Aᶜ
  let L (ε : ℝ) : Set (↥(Aᶜ)) := f ⁻¹' K.lowSet ε
  have hcompact (ε : ℝ) (hε : 0 < ε) : IsCompact (L ε)ᶜ := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    have h : Subtype.val '' (L ε)ᶜ = (K.lowSet ε)ᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, fun h => hx (K.subset_lowSet hε h)⟩, hx, rfl⟩
    rw [h]
    exact (K.isOpen_lowSet ε).isClosed_compl.isCompact
  have hex (ε : ℝ) (hε : 0 < ε) : ∃ b : Relative.Homology ℤ (L ε) (n+1),
      ∀ x (hx : x ∉ L ε),
        (Relative.inducedMap ℤ (L ε) ({x}ᶜ : Set (↥(Aᶜ))) (ContinuousMap.id _)
          (fun y hy (h : y = x) => hx (by rw [← h]; exact hy))).homologyMap (n+1) b =
            o x := by
    obtain ⟨V, hV⟩ : ∃ V : Set (↥(Aᶜ)), L ε = Vᶜ := ⟨(L ε)ᶜ, (compl_compl _).symm⟩
    have hVc : IsCompact V := by
      have h := hcompact ε hε
      rwa [hV, compl_compl] at h
    obtain ⟨b, hb, -⟩ := existsUnique_chainClass_of_compatible (n+1) o ho V hVc
    rw [hV]
    exact ⟨b, fun x hx => hb x (not_not.mp hx)⟩
  have huniq (ε : ℝ) (hε : 0 < ε) (b b' : Relative.Homology ℤ (L ε) (n+1))
      (hb : ∀ x (hx : x ∉ L ε),
        (Relative.inducedMap ℤ (L ε) ({x}ᶜ : Set (↥(Aᶜ))) (ContinuousMap.id _)
          (fun y hy (h : y = x) => hx (by rw [← h]; exact hy))).homologyMap (n+1) b =
            o x)
      (hb' : ∀ x (hx : x ∉ L ε),
        (Relative.inducedMap ℤ (L ε) ({x}ᶜ : Set (↥(Aᶜ))) (ContinuousMap.id _)
          (fun y hy (h : y = x) => hx (by rw [← h]; exact hy))).homologyMap (n+1) b' =
            o x) : b = b' := by
    obtain ⟨V, hV⟩ : ∃ V : Set (↥(Aᶜ)), L ε = Vᶜ := ⟨(L ε)ᶜ, (compl_compl _).symm⟩
    have hVc : IsCompact V := by
      have h := hcompact ε hε
      rwa [hV, compl_compl] at h
    have h := existsUnique_chainClass_of_compatible (n+1) o ho V hVc
    revert b b'
    rw [hV]
    intro b b' hb hb'
    exact h.unique (fun x hx => hb x (not_not.mpr hx)) (fun x hx => hb' x (not_not.mpr hx))
  choose b hb using hex
  have hσ (ε : ℝ) (hε : 0 < ε) :
      (Relative.inducedMap ℤ (L ε) (K.lowSet ε) f (fun _ h => h)).QuasiIso := by
    refine relativeExcision_of_preimage f rfl _ (K.isOpen_lowSet ε)
      hA.isOpen_compl.isOpenEmbedding_subtypeVal ?_
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Or.inr (K.subset_lowSet hε hx)
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  let ρ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :=
    (Relative.inducedMap ℤ A (K.lowSet ε) (ContinuousMap.id W)
      (K.subset_lowSet hε)).homologyEquiv (K.quasiIso_lowSet hε hε1) (n+1)
  let β (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Relative.Homology ℤ A (n+1) :=
    (ρ ε hε hε1).symm
      ((Relative.inducedMap ℤ (L ε) (K.lowSet ε) f (fun _ h => h)).homologyMap (n+1) (b ε hε))
  have hρβ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      (Relative.inducedMap ℤ A (K.lowSet ε) (ContinuousMap.id W)
          (K.subset_lowSet hε)).homologyMap (n+1) (β ε hε hε1) =
        (Relative.inducedMap ℤ (L ε) (K.lowSet ε) f (fun _ h => h)).homologyMap (n+1) (b ε hε) :=
    (ρ ε hε hε1).apply_symm_apply _
  have hind (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (h : δ ≤ ε) :
      β δ hδ (h.trans hε1) = β ε hε hε1 := by
    have hN : K.lowSet δ ⊆ K.lowSet ε := fun _ hx => lt_of_lt_of_le hx h
    have hL : L δ ⊆ L ε := fun _ hx => hN hx
    have hb' : (Relative.inducedMap ℤ (L δ) (L ε) (ContinuousMap.id _) hL).homologyMap (n+1)
        (b δ hδ) = b ε hε := by
      refine huniq ε hε _ _ (fun x hx => ?_) (hb ε hε)
      exact (relativeInducedMap_comp (ContinuousMap.id _) (ContinuousMap.id _) hL _ (n+1) _).trans
        (hb δ hδ x (fun hxδ => hx (hL hxδ)))
    apply (ρ ε hε hε1).injective
    change (Relative.inducedMap ℤ A (K.lowSet ε) (ContinuousMap.id W)
        (K.subset_lowSet hε)).homologyMap (n+1) (β δ hδ (h.trans hε1)) =
      (Relative.inducedMap ℤ A (K.lowSet ε) (ContinuousMap.id W)
        (K.subset_lowSet hε)).homologyMap (n+1) (β ε hε hε1)
    rw [hρβ ε hε hε1, ← hb']
    have h1 := relativeInducedMap_comp (ContinuousMap.id W) (ContinuousMap.id W)
      (K.subset_lowSet hδ) (show MapsTo (ContinuousMap.id W) (K.lowSet δ) (K.lowSet ε) from hN)
      (n+1) (β δ hδ (h.trans hε1))
    refine h1.symm.trans ?_
    rw [hρβ δ hδ (h.trans hε1)]
    exact (relativeInducedMap_comp f (ContinuousMap.id W) (fun _ h => h) hN (n+1) _).trans
      (relativeInducedMap_comp (ContinuousMap.id _) f hL (fun _ h => h) (n+1) _).symm
  have h2 : (0 : ℝ) < 1/2 := by norm_num
  have h21 : (1/2 : ℝ) ≤ 1 := by norm_num
  refine ⟨β (1/2) h2 h21, fun x hx => ?_⟩
  have hbc : 0 < K.boundaryCoordinate x :=
    lt_of_le_of_ne (K.boundaryCoordinate_nonnegative x)
      (fun h => hx ((K.boundaryCoordinate_eq_zero_iff x).mp h.symm))
  let δ := min (1/2) (K.boundaryCoordinate x)
  have hδ : 0 < δ := lt_min h2 hbc
  have hδ2 : δ ≤ 1/2 := min_le_left _ _
  have hxN : x ∉ K.lowSet δ := fun h => by
    change K.boundaryCoordinate x < δ at h
    exact not_lt_of_ge (min_le_right _ _) h
  have hNx : MapsTo (ContinuousMap.id W) (K.lowSet δ) ({x}ᶜ : Set W) :=
    fun y hy (h : y = x) => hxN (by rw [← h]; exact hy)
  rw [← hind δ (1/2) hδ h2 h21 hδ2]
  have h1 := relativeInducedMap_comp (ContinuousMap.id W) (ContinuousMap.id W)
    (K.subset_lowSet hδ) hNx (n+1) (β δ hδ (hδ2.trans h21))
  refine h1.symm.trans ?_
  rw [hρβ δ hδ (hδ2.trans h21)]
  have hg := hb δ hδ ⟨x, hx⟩ hxN
  rw [← hg]
  exact (relativeInducedMap_comp f (ContinuousMap.id W) (fun _ h => h) hNx (n+1) _).trans
    (relativeInducedMap_comp (ContinuousMap.id _) f
      (show MapsTo (ContinuousMap.id (↥(Aᶜ))) (L δ) ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ) from
        fun y hy h => hxN (by
          change f y ∈ K.lowSet δ at hy
          rw [show y = ⟨x, hx⟩ from h] at hy
          exact hy))
      (show MapsTo f ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ) ({x}ᶜ : Set W) from
        fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h))) (n+1) _).symm

include K in
theorem exists_collaredRelativeClass (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] (hpos : PositivelyOriented (n+1) (↥(Aᶜ))) :
    ∃ β : Relative.Homology ℤ A (n+1), ∀ (x : W) (hx : x ∉ A),
      (Relative.inducedMap ℤ A ({x}ᶜ : Set W) (ContinuousMap.id W)
          (fun y hy (h : y = x) => hx (by rw [← h]; exact hy))).homologyMap (n+1) β =
        (Relative.inducedMap ℤ ({⟨x, hx⟩}ᶜ : Set (↥(Aᶜ))) ({x}ᶜ : Set W) (Chains.inclusion Aᶜ)
          (fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h)))).homologyMap (n+1)
            (orientedChainClass (n+1) (⟨x, hx⟩ : ↥(Aᶜ))) :=
  K.exists_collaredRelativeClass_of_compatible hA n _ (compatibleLocalClasses_oriented (n+1) hpos)

def pushedClass (n : ℕ) (x : W) (hx : x ∉ A)
    (b : Relative.Homology ℤ ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ : Set (↥(Aᶜ))) (n+1)) :
    Relative.Homology ℤ ({x}ᶜ : Set W) (n+1) :=
  (Relative.inducedMap ℤ ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ : Set (↥(Aᶜ))) ({x}ᶜ : Set W)
    (Chains.inclusion Aᶜ) (fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h)))).homologyMap
      (n+1) b

omit [CompactSpace W] in
theorem pushedClass_generator (hA : IsClosed A) (n : ℕ) (x : W) (hx : x ∉ A)
    (b : Relative.Homology ℤ ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ : Set (↥(Aᶜ))) (n+1))
    (hb : ∃ e : Relative.Homology ℤ ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ : Set (↥(Aᶜ))) (n+1) ≃ₗ[ℤ] ℤ,
      e b = 1) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (n+1) ≃ₗ[ℤ] ℤ, e (pushedClass n x hx b) = 1 := by
  let x' : ↥(Aᶜ) := ⟨x, hx⟩
  have hmaps : MapsTo (Chains.inclusion Aᶜ) ({x'}ᶜ : Set (↥(Aᶜ))) ({x}ᶜ : Set W) :=
    fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h))
  have hpre : ({x'}ᶜ : Set (↥(Aᶜ))) = Chains.inclusion Aᶜ ⁻¹' ({x}ᶜ : Set W) := by
    ext y
    exact ⟨fun h he => h (Subtype.ext he), fun h he => h (congrArg Subtype.val he)⟩
  have hcov : range (Chains.inclusion (X := W) Aᶜ) ∪ ({x}ᶜ : Set W) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : y = x
    · subst h
      exact Or.inl ⟨x', rfl⟩
    · exact Or.inr h
  let σ := (Relative.inducedMap ℤ ({x'}ᶜ : Set (↥(Aᶜ))) ({x}ᶜ : Set W) (Chains.inclusion Aᶜ)
    hmaps).homologyEquiv (relativeExcision_of_preimage _ hpre _ isOpen_compl_singleton
      hA.isOpen_compl.isOpenEmbedding_subtypeVal hcov) (n+1)
  obtain ⟨e, he⟩ := hb
  refine ⟨σ.symm.trans e, ?_⟩
  change e (σ.symm (σ b)) = 1
  rw [σ.symm_apply_apply]
  exact he

def interiorClass (n : ℕ) [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] (x : W) (hx : x ∉ A) :
    Relative.Homology ℤ ({x}ᶜ : Set W) (n+1) :=
  (Relative.inducedMap ℤ ({(⟨x, hx⟩ : ↥(Aᶜ))}ᶜ : Set (↥(Aᶜ))) ({x}ᶜ : Set W)
    (Chains.inclusion Aᶜ) (fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h)))).homologyMap (n+1)
      (orientedChainClass (n+1) (⟨x, hx⟩ : ↥(Aᶜ)))

omit [CompactSpace W] in
theorem interiorClass_generator (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] (x : W) (hx : x ∉ A) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (n+1) ≃ₗ[ℤ] ℤ, e (interiorClass n x hx) = 1 :=
  pushedClass_generator hA n x hx _
    ⟨orientedChainCoordinate (n+1) (⟨x, hx⟩ : ↥(Aᶜ)), orientedChainCoordinate_class (n+1) _⟩

include K in
theorem exists_collaredFundamentalCycle_of_compatible (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (o : ∀ x : ↥(Aᶜ), Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n+1))
    (ho : CompatibleLocalClasses (n+1) o)
    (hgen : ∀ x : ↥(Aᶜ), ∃ e : Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n+1) ≃ₗ[ℤ] ℤ,
      e (o x) = 1) :
    ∃ D : CollaredFundamentalCycle (W:=W) (A:=A) n, ∀ (x : W) (hx : x ∉ A),
      integralRelativeChainClass D.chain ({x}ᶜ : Set W)
        (integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx) =
          pushedClass n x hx (o ⟨x, hx⟩) := by
  obtain ⟨β, hβ⟩ := K.exists_collaredRelativeClass_of_compatible hA n o ho
  obtain ⟨q, hq, hqβ⟩ := (Relative.complex ℤ A).exists_representative (n+1) β
  obtain ⟨c, hc⟩ := (Chains.supportedComplex ℤ A).shortExact.surjective (n+1) q
  have hcyc : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ A n := by
    subst hc
    exact (Chains.supportedComplex ℤ A).projection_mem_cycles.mp hq
  have hmap : (Chains.supportedIn ℤ (univ : Set A) n).map (Chains.push ℤ (Chains.inclusion A) n) =
      Chains.supportedIn ℤ A n := by
    rw [Chains.map_supportedIn ℤ (Chains.inclusion A) Topology.IsInducing.subtypeVal, image_univ]
    exact congrArg (fun S => Chains.supportedIn ℤ S n) Subtype.range_coe
  rw [← hmap] at hcyc
  obtain ⟨z, -, hz⟩ := hcyc
  have hclass : ∀ (x : W) (hx : x ∉ A),
      integralRelativeChainClass c ({x}ᶜ : Set W)
        (integralRelativeChainClass_cycle c z hz.symm x hx) = pushedClass n x hx (o ⟨x, hx⟩) := by
    intro x hx
    refine Eq.trans ?_ (hβ x hx)
    rw [← hqβ, ChainMap.homologyMap_cycleClass]
    refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set W)).quotientMap (n+1)) (Subtype.ext ?_)
    change (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1) c =
      (Relative.inducedMap ℤ A ({x}ᶜ : Set W) (ContinuousMap.id W) _).f (n+1) q
    rw [← hc]
    change _ = (Chains.supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (n+1)
      (Chains.push ℤ (ContinuousMap.id W) (n+1) c)
    exact congrArg _ (push_id ℤ (n+1) c).symm
  refine ⟨⟨hA, c, z, hz.symm, fun x hx => ?_⟩, hclass⟩
  obtain ⟨e, he⟩ := pushedClass_generator hA n x hx _ (hgen _)
  exact ⟨e, (congrArg e (hclass x hx)).trans he⟩

include K in
theorem exists_collaredFundamentalCycle (hA : IsClosed A) (n : ℕ)
    [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] (hpos : PositivelyOriented (n+1) (↥(Aᶜ))) :
    ∃ D : CollaredFundamentalCycle (W:=W) (A:=A) n, ∀ (x : W) (hx : x ∉ A),
      integralRelativeChainClass D.chain ({x}ᶜ : Set W)
        (integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx) =
          interiorClass n x hx :=
  K.exists_collaredFundamentalCycle_of_compatible hA n _
    (compatibleLocalClasses_oriented (n+1) hpos)
    (fun x => ⟨orientedChainCoordinate (n+1) x, orientedChainCoordinate_class (n+1) x⟩)

end ManifoldCollar

end

end Novikov
