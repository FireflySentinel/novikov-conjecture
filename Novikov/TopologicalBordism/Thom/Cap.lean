module

public import Novikov.TopologicalBordism.Thom.Glue
public import Novikov.RelativeExcision
public import Novikov.CapLeibniz
public import Novikov.SingularMayerVietoris
public import Novikov.EuclideanLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set
open scoped Simplicial Classical

namespace Novikov

variable {X B : TopCat.{0}}

theorem relativeInside_boundary (A W : Set X) (n : ℕ) (c : relativeSingularDegree A (n + 1))
    (hc : c.1 ∈ insideChainDegree W (n + 1)) :
    (relativeSingularBoundary A n c).1 ∈ insideChainDegree W n := by
  have h := singularBoundary_preserves_inside W n c.1 hc
  refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
  change s ∈ (Finsupp.filter (fun x => x ∉ singularInside A n)
    (freeSimplicialBoundary (TopCat.toSSet.obj X) n c.1)).support at hs
  rw [Finsupp.support_filter] at hs
  exact (Finsupp.mem_supported ℚ _).mp h (Finset.mem_filter.mp hs).1

def relativeInside (A W : Set X) : ChainSubmodule (relativeSingularComplex A) where
  degree n := (insideChainDegree W n).comap (relativeSingularDegree A n).subtype
  boundary_mem n c hc := by
    change relativeSingularDegree A (n + 1) at c
    have e : (relativeSingularComplex A).d (n + 1) n c = relativeSingularBoundary A n c := by
      rw [relativeSingularComplex_d]
      rfl
    rw [e]
    exact relativeInside_boundary A W n c hc

theorem mem_relativeInside (A W : Set X) (n : ℕ) (c : relativeSingularDegree A n) :
    c ∈ (relativeInside A W).degree n ↔ c.1 ∈ insideChainDegree W n := Iff.rfl

theorem relativeSingularComplex_chainD (A : Set X) (n : ℕ) (c : relativeSingularDegree A (n + 1)) :
    chainD (relativeSingularComplex A) (n + 1) n c = relativeSingularBoundary A n c := by
  change (relativeSingularComplex A).d (n + 1) n c = _
  rw [relativeSingularComplex_d]
  rfl

theorem mem_sup_relativeInside (A U V : Set X) (n : ℕ) (x y : relativeSingularDegree A n)
    (hx : x.1 ∈ insideChainDegree U n) (hy : y.1 ∈ insideChainDegree V n) :
    (show (relativeSingularComplex A).X n from x + y) ∈
      ((relativeInside A U).sup (relativeInside A V)).degree n :=
  Submodule.add_mem_sup (show x ∈ (relativeInside A U).degree n from hx)
    (show y ∈ (relativeInside A V).degree n from hy)

theorem relativeInside_inter (A U V : Set X) :
    (relativeInside A U).inf (relativeInside A V) = relativeInside A (U ∩ V) := by
  refine ChainSubmodule.ext (funext fun n => ?_)
  change (insideChainDegree U n).comap (relativeSingularDegree A n).subtype ⊓
    (insideChainDegree V n).comap (relativeSingularDegree A n).subtype =
    (insideChainDegree (U ∩ V) n).comap (relativeSingularDegree A n).subtype
  rw [insideChainDegree_inter, Submodule.comap_inf]

theorem relativeSubspaceMap_mem_inside (A W : Set X) (n : ℕ)
    (c : relativeSingularDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' A) n) :
    (relativeSubspaceMap A W n c).1 ∈ insideChainDegree W n := by
  rw [relativeSubspaceMap_coe]
  change _ ∈ Finsupp.supported ℚ ℚ (singularInside W n)
  rw [← singularSubspaceChain_range W n]
  exact ⟨c.1, rfl⟩

theorem range_relativeSubspaceMap (A W : Set X) (n : ℕ) :
    LinearMap.range (relativeSubspaceMap A W n) = (relativeInside A W).degree n := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨c, rfl⟩
    exact relativeSubspaceMap_mem_inside A W n c
  · change z.1 ∈ Finsupp.supported ℚ ℚ (singularInside W n) at hz
    rw [← singularSubspaceChain_range W n] at hz
    obtain ⟨d, hd⟩ := hz
    refine ⟨relativeSingularProject (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' A) n d, ?_⟩
    rw [relativeSubspaceMap_project, hd]
    exact basisProjection_retract (singularInside A n) z

theorem relativeSubspaceMap_small_inside (A W U : Set X) (n : ℕ)
    (c : relativeSingularDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' A) n)
    (hc : c.1 ∈ insideChainDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' U) n) :
    relativeSubspaceMap A W n c ∈ (relativeInside A U).degree n := by
  rw [mem_relativeInside, relativeSubspaceMap_coe]
  refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
  exact (singularSubspaceMap_inside_iff U W n t).mp ((Finsupp.mem_supported ℚ _).mp hc ht)

theorem exists_small_lift (A W U : Set X) (hU : U ⊆ W) (n : ℕ) (z : relativeSingularDegree A n)
    (hz : z ∈ (relativeInside A U).degree n) :
    ∃ c : relativeSingularDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' A) n,
      c.1 ∈ insideChainDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' U) n ∧
      relativeSubspaceMap A W n c = z := by
  have hzW : z ∈ (relativeInside A W).degree n := by
    change z.1 ∈ Finsupp.supported ℚ ℚ (singularInside W n)
    exact Finsupp.supported_mono (fun s (hs : s ∈ singularInside U n) => hs.trans hU) hz
  rw [← range_relativeSubspaceMap] at hzW
  obtain ⟨c, hc⟩ := hzW
  refine ⟨c, (Finsupp.mem_supported ℚ _).mpr fun t ht => ?_, hc⟩
  have e : z.1 = freeSimplicialMap (singularSubspaceMap W) n c.1 :=
    (congrArg Subtype.val hc).symm.trans (relativeSubspaceMap_coe A W n c)
  have hz' : z.1 ∈ Finsupp.supported ℚ ℚ (singularInside U n) := hz
  refine (singularSubspaceMap_inside_iff U W n t).mpr ((Finsupp.mem_supported ℚ _).mp hz' ?_)
  rw [e, freeSimplicialMap_eq_mapDomain,
    Finsupp.mapDomain_support_of_injective (f := (singularSubspaceMap W).app (op ⦋n⦌))
      (singularSubspaceMap_injective W n)]
  exact Finset.mem_image_of_mem _ ht

theorem smallChains_relativeInside (A U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    SmallChains ((relativeInside A U).sup (relativeInside A V)) (relativeInside A (U ∪ V)) := by
  let W : Set X := U ∪ V
  let A' : Set (TopCat.of W) := (Subtype.val : W → X) ⁻¹' A
  let cover : Bool → Set (TopCat.of W) :=
    twoOpenCover (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' U) ((Subtype.val : W → X) ⁻¹' V)
  have : QuasiIso (relativeSmallInclusion A' cover) := by
    refine relativeSmallInclusion_quasiIso A' cover (fun b => ?_) fun x _ => ?_
    · cases b
      · exact hV.preimage continuous_subtype_val
      · exact hU.preimage continuous_subtype_val
    · rcases x.2 with h | h
      · exact mem_iUnion.mpr ⟨true, h⟩
      · exact mem_iUnion.mpr ⟨false, h⟩
  have hsmall (n : ℕ) : relativeSmallSubmodule A' cover n =
      (insideChainDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' U) n ⊔
        insideChainDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' V) n).comap
          (relativeSingularDegree A' n).subtype :=
    congrArg (Submodule.comap (relativeSingularDegree A' n).subtype)
      (smallTwoOpenCover (X := TopCat.of W) _ _ n)
  refine SmallChains.of_quasiIso (relativeSmallInclusion A' cover) (relativeSubspaceComplexMap A W)
    (fun n => Subtype.val_injective) (fun n => relativeSubspaceMap_injective A W n) (fun n => ?_)
    fun n => range_relativeSubspaceMap A W n
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro z ⟨c, rfl⟩
    change relativeSmallSubmodule A' cover n at c
    change relativeSubspaceMap A W n c.1 ∈ ((relativeInside A U).sup (relativeInside A V)).degree n
    have hc : c.1 ∈ (insideChainDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' U) n ⊔
        insideChainDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' V) n).comap
          (relativeSingularDegree A' n).subtype := hsmall n ▸ c.2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc
    have key (P : Set (TopCat.of W)) (d : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of W)) n)
        (hd : d ∈ insideChainDegree P n) :
        (relativeSingularProject A' n d).1 ∈ insideChainDegree P n := by
      refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
      change s ∈ (Finsupp.filter (fun x => x ∉ singularInside A' n) d).support at hs
      rw [Finsupp.support_filter] at hs
      exact (Finsupp.mem_supported ℚ _).mp hd (Finset.mem_filter.mp hs).1
    have e : c.1 = relativeSingularProject A' n a + relativeSingularProject A' n b := by
      rw [← map_add]
      exact (basisProjection_retract (singularInside A' n) c.1).symm.trans
        (congrArg (relativeSingularProject A' n) hab.symm)
    rw [e, map_add]
    exact mem_sup_relativeInside A U V n _ _
      (relativeSubspaceMap_small_inside A W U n _ (key _ a ha))
      (relativeSubspaceMap_small_inside A W V n _ (key _ b hb))
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := exists_small_lift A W U subset_union_left n z hz
    exact ⟨⟨c, (hsmall n).symm ▸ Submodule.mem_sup_left hc⟩, rfl⟩
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := exists_small_lift A W V subset_union_right n z hz
    exact ⟨⟨c, (hsmall n).symm ▸ Submodule.mem_sup_right hc⟩, rfl⟩

def relativeCochainBoundary (A : Set X) (k : ℕ) (φ : Module.Dual ℚ (relativeSingularDegree A k)) :
    Module.Dual ℚ (relativeSingularDegree A (k + 1)) :=
  φ.comp (relativeSingularBoundary A k)

def cochainCap (A : Set X) (p q r : ℕ) (h : p + q = r) (φ : Module.Dual ℚ (relativeSingularDegree A q)) :
    freeSimplicialChain (TopCat.toSSet.obj X) r →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) p :=
  freeSingularCapAt X p q r h (relativeCochainInclusionDegree A q φ)

theorem cochain_value (A : Set X) (q : ℕ) (φ : Module.Dual ℚ (relativeSingularDegree A q))
    (s : (TopCat.toSSet.obj X) _⦋q⦌) :
    simplicialCochainValues (TopCat.toSSet.obj X) q (relativeCochainInclusionDegree A q φ) s =
      φ (relativeSingularProject A q (Finsupp.single s 1)) := by
  exact (relativeCochainInclusionDegree_apply A q φ _).trans
    (congrArg (fun x => φ (relativeSingularProject A q x))
      (simpChainToFree_ι_apply (TopCat.toSSet.obj X) q s 1))

theorem cochainCap_single (A : Set X) (p q r : ℕ) (h : p + q = r)
    (φ : Module.Dual ℚ (relativeSingularDegree A q)) (s : (TopCat.toSSet.obj X) _⦋r⦌) (a : ℚ) :
    cochainCap A p q r h φ (Finsupp.single s a) =
      (a * φ (relativeSingularProject A q (Finsupp.single
        (simplexRestriction (TopCat.toSSet.obj X) p q r (by omega) s) 1))) •
        Finsupp.single (simplexRestriction (TopCat.toSSet.obj X) 0 p r (by omega) s) 1 := by
  subst r
  rw [cochainCap, ← cochain_value]
  exact freeSingularCap_single X p q _ s a

theorem cochainCap_inside_zero (A W : Set X) (p q r : ℕ) (h : p + q = r)
    (φ : Module.Dual ℚ (relativeSingularDegree A q))
    (hφ : ∀ c : relativeSingularDegree A q, c ∈ (relativeInside A W).degree q → φ c = 0)
    (z : freeSimplicialChain (TopCat.toSSet.obj X) r) (hz : z ∈ insideChainDegree W r) :
    cochainCap A p q r h φ z = 0 := by
  refine freeSingularCapAt_zero_on_inside W p q r h _ (fun s hs => ?_) z hz
  rw [cochain_value]
  refine hφ _ ((Finsupp.mem_supported ℚ _).mpr fun t ht => ?_)
  change t ∈ (Finsupp.filter (fun x => x ∉ singularInside A q) (Finsupp.single s 1)).support at ht
  rw [Finsupp.support_filter] at ht
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_filter.mp ht).1)
  exact hs

theorem cochainCap_inside (A W : Set X) (p q r : ℕ) (h : p + q = r)
    (φ : Module.Dual ℚ (relativeSingularDegree A q))
    (z : freeSimplicialChain (TopCat.toSSet.obj X) r) (hz : z ∈ insideChainDegree W r) :
    cochainCap A p q r h φ z ∈ insideChainDegree W p := by
  refine linearMap_preserves_supported _ _ _ (fun s hs a => ?_) z hz
  rw [cochainCap_single]
  refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℚ 1 ?_)
  exact (singularSimplexRestriction_range_subset X 0 p r (by omega) s).trans hs

theorem cochainCap_project (A : Set X) (p q r : ℕ) (h : p + q = r)
    (φ : Module.Dual ℚ (relativeSingularDegree A q))
    (z : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    cochainCap A p q r h φ (relativeSingularProject A r z).1 = cochainCap A p q r h φ z :=
  relativeSingularCapAt_project A p q r h _ (relativeCochainInclusionDegree_relative A q φ) z

theorem cochain_coboundary (A : Set X) (q : ℕ) (φ : Module.Dual ℚ (relativeSingularDegree A q)) :
    (rationalCochainComplex X).d q (q + 1) (relativeCochainInclusionDegree A q φ) =
      relativeCochainInclusionDegree A (q + 1) (relativeCochainBoundary A q φ) := by
  have he := ConcreteCategory.congr_hom ((relativeCochainInclusion A).comm q (q + 1)) φ
  refine he.trans ?_
  change relativeCochainInclusionDegree A (q + 1) ((relativeCochainComplex A).d q (q + 1) φ) = _
  refine congrArg _ (LinearMap.ext fun c => ?_)
  change φ ((relativeSingularComplex A).d (q + 1) q c) = φ (relativeSingularBoundary A q c)
  rw [relativeSingularComplex_d]
  rfl

theorem cochainCap_leibniz (A : Set X) (p q r : ℕ) (h : p + q = r)
    (φ : Module.Dual ℚ (relativeSingularDegree A q))
    (z : freeSimplicialChain (TopCat.toSSet.obj X) (r + 1)) :
    cochainCap A p q r h φ (freeSimplicialBoundary (TopCat.toSSet.obj X) r z) =
      freeSimplicialBoundary (TopCat.toSSet.obj X) p
          (cochainCap A (p + 1) q (r + 1) (by omega) φ z) +
        (-1 : ℚ) ^ p • cochainCap A p (q + 1) (r + 1) (by omega) (relativeCochainBoundary A q φ) z := by
  subst r
  rw [cochainCap, cochainCap, cochainCap, ← cochain_coboundary]
  exact freeSingularCap_leibniz X p q _ z

def thomCap (π : X ⟶ B) (A : Set X) (k : ℕ) (φ : Module.Dual ℚ (relativeSingularDegree A k)) (m : ℕ) :
    (relativeSingularComplex A).X (k + m) →ₗ[ℚ] (relativeSingularComplex (∅ : Set B)).X m :=
  (relativeSingularProject (∅ : Set B) m).comp
    ((freeSimplicialMap (TopCat.toSSet.map π) m).comp
      ((cochainCap A m k (k + m) (Nat.add_comm m k) φ).comp
        (relativeSingularDegree A (k + m)).subtype))

theorem relativeSingularProject_empty_coe (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj B) n) :
    (relativeSingularProject (∅ : Set B) n c).1 = c := by
  have h := basisProjection_difference_inside (singularInside (∅ : Set B) n) c
  rw [singularInside_empty, Finsupp.supported_empty, Submodule.mem_bot, sub_eq_zero] at h
  rw [show relativeSingularProject (∅ : Set B) n c =
    basisProjection (singularInside (∅ : Set B) n) c from rfl]
  rw [← singularInside_empty B n] at h
  exact h.symm

theorem thomCap_coe (π : X ⟶ B) (A : Set X) (k : ℕ) (φ : Module.Dual ℚ (relativeSingularDegree A k))
    (m : ℕ) (z : relativeSingularDegree A (k + m)) :
    ((thomCap π A k φ m z : relativeSingularDegree (∅ : Set B) m)).1 =
      freeSimplicialMap (TopCat.toSSet.map π) m
        (cochainCap A m k (k + m) (Nat.add_comm m k) φ z.1) :=
  relativeSingularProject_empty_coe m _

theorem thomCap_inside (π : X ⟶ B) (A : Set X) (k : ℕ)
    (φ : Module.Dual ℚ (relativeSingularDegree A k)) (V : Set B) (m : ℕ)
    (z : relativeSingularDegree A (k + m)) (hz : z ∈ (relativeInside A (π ⁻¹' V)).degree (k + m)) :
    thomCap π A k φ m z ∈ (relativeInside (∅ : Set B) V).degree m := by
  change (thomCap π A k φ m z : relativeSingularDegree (∅ : Set B) m).1 ∈ insideChainDegree V m
  rw [thomCap_coe]
  have h := cochainCap_inside A (π ⁻¹' V) m k (k + m) (Nat.add_comm m k) φ z.1 hz
  refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
  have ht' := (Finsupp.mem_supported ℚ _).mp h ht
  rintro _ ⟨v, rfl⟩
  exact ht' ⟨v, rfl⟩

def IsRelativeCocycleOn (A W : Set X) (k : ℕ) (φ : Module.Dual ℚ (relativeSingularDegree A k)) : Prop :=
  ∀ c ∈ (relativeInside A W).degree (k + 1), φ (relativeSingularBoundary A k c) = 0

theorem thomCap_comm (π : X ⟶ B) (A W : Set X) (k : ℕ)
    (φ : Module.Dual ℚ (relativeSingularDegree A k)) (hφ : IsRelativeCocycleOn A W k φ) (m : ℕ)
    (z : relativeSingularDegree A (k + (m + 1))) (hz : z ∈ (relativeInside A W).degree (k + (m + 1))) :
    chainD (relativeSingularComplex (∅ : Set B)) (m + 1) m (thomCap π A k φ (m + 1) z) =
      thomCap π A k φ m (chainD (relativeSingularComplex A) (k + m + 1) (k + m) z) := by
  refine (relativeSingularComplex_chainD (∅ : Set B) m (thomCap π A k φ (m + 1) z)).trans
    (Eq.trans ?_ (congrArg (thomCap π A k φ m) (relativeSingularComplex_chainD A (k + m) z)).symm)
  apply Subtype.ext
  have e : relativeSingularBoundary (∅ : Set B) m (thomCap π A k φ (m + 1) z) =
      relativeSingularProject (∅ : Set B) m (freeSimplicialBoundary (TopCat.toSSet.obj B) m
        (freeSimplicialMap (TopCat.toSSet.map π) (m + 1)
          (cochainCap A (m + 1) k (k + (m + 1)) (Nat.add_comm (m + 1) k) φ z.1))) :=
    relativeSingularBoundary_project (∅ : Set B) m _
  rw [e, relativeSingularProject_empty_coe, thomCap_coe, freeSimplicialMap_boundary]
  refine congrArg _ ?_
  have hz' : z.1 ∈ insideChainDegree W (k + m + 1) := hz
  have h := cochainCap_leibniz A m k (k + m) (Nat.add_comm m k) φ z.1
  rw [cochainCap_inside_zero A W m (k + 1) (k + m + 1) (by omega) _ (fun c hc => hφ c hc) z.1 hz',
    smul_zero, add_zero] at h
  refine h.symm.trans ?_
  exact (cochainCap_project A m k (k + m) (Nat.add_comm m k) φ _).symm

theorem cochainCap_sub (A : Set X) (p q r : ℕ) (h : p + q = r)
    (φ φ' : Module.Dual ℚ (relativeSingularDegree A q))
    (z : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    cochainCap A p q r h (φ' - φ) z = cochainCap A p q r h φ' z - cochainCap A p q r h φ z := by
  have e : cochainCap A p q r h (φ' - φ) = cochainCap A p q r h φ' - cochainCap A p q r h φ := by
    refine Finsupp.lhom_ext fun s a => ?_
    rw [LinearMap.sub_apply, cochainCap_single, cochainCap_single, cochainCap_single,
      LinearMap.sub_apply, mul_sub, sub_smul]
  rw [e]
  rfl

theorem exists_cochainCap_boundary (A W : Set X) (p j r : ℕ) (h : p + (j + 1) = r)
    (η : Module.Dual ℚ (relativeSingularDegree A (j + 1)))
    (ψ : Module.Dual ℚ (relativeSingularDegree A j))
    (hψ : ∀ c ∈ (relativeInside A W).degree (j + 1), η c = ψ (relativeSingularBoundary A j c))
    (z : relativeSingularDegree A r) (hz : z.1 ∈ insideChainDegree W r)
    (hc : chainD (relativeSingularComplex A) r (r - 1) z = 0) :
    ∃ t ∈ insideChainDegree W (p + 1),
      freeSimplicialBoundary (TopCat.toSSet.obj X) p t = cochainCap A p (j + 1) r h η z.1 := by
  subst r
  change relativeSingularDegree A (p + j + 1) at z
  change z.1 ∈ insideChainDegree W (p + j + 1) at hz
  change chainD (relativeSingularComplex A) (p + j + 1) (p + j) z = 0 at hc
  rw [relativeSingularComplex_chainD] at hc
  refine ⟨-((-1 : ℚ) ^ p • cochainCap A (p + 1) j (p + j + 1) (by omega) ψ z.1),
    neg_mem (Submodule.smul_mem _ _ (cochainCap_inside A W _ _ _ _ ψ z.1 hz)), ?_⟩
  have e₁ : cochainCap A p (j + 1) (p + j + 1) (by omega) η z.1 =
      cochainCap A p (j + 1) (p + j + 1) (by omega) (relativeCochainBoundary A j ψ) z.1 := by
    have h₀ := cochainCap_inside_zero A W p (j + 1) (p + j + 1) (by omega)
      (η - relativeCochainBoundary A j ψ) (fun c hc => sub_eq_zero.mpr (hψ c hc)) z.1 hz
    rw [cochainCap_sub] at h₀
    exact sub_eq_zero.mp h₀
  have e₂ : cochainCap A p j (p + j) rfl ψ
      (freeSimplicialBoundary (TopCat.toSSet.obj X) (p + j) z.1) = 0 := by
    rw [← cochainCap_project]
    change cochainCap A p j (p + j) rfl ψ (relativeSingularBoundary A (p + j) z).1 = 0
    rw [hc]
    exact map_zero _
  have hl := cochainCap_leibniz A p j (p + j) rfl ψ z.1
  rw [e₂] at hl
  have hs : ((-1 : ℚ) ^ p) * ((-1 : ℚ) ^ p) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hb := congrArg ((-1 : ℚ) ^ p • ·) (eq_neg_of_add_eq_zero_right hl.symm)
  simp only [smul_smul, hs, one_smul, smul_neg] at hb
  rw [map_neg, map_smul]
  exact (e₁.trans hb).symm

theorem exists_dual_comp_eq {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (s : M →ₗ[ℚ] N) (t : M →ₗ[ℚ] ℚ) (h : LinearMap.ker s ≤ LinearMap.ker t) :
    ∃ φ : Module.Dual ℚ N, ∀ x, φ (s x) = t x := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := LinearMap.range s)
    (((LinearMap.ker s).liftQ t h).comp s.quotKerEquivRange.symm.toLinearMap)
  refine ⟨φ, fun x => ?_⟩
  have e := LinearMap.congr_fun hφ ⟨s x, x, rfl⟩
  have e' : s.quotKerEquivRange.symm ⟨s x, x, rfl⟩ = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (s.quotKerEquivRange_apply_mk x).symm
  refine e.trans ?_
  change (LinearMap.ker s).liftQ t h (s.quotKerEquivRange.symm ⟨s x, x, rfl⟩) = t x
  rw [e']
  rfl

theorem exists_dual_factor {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (d : N →ₗ[ℚ] M) (P : Submodule ℚ N) (η : Module.Dual ℚ N)
    (hη : ∀ c ∈ P, d c = 0 → η c = 0) : ∃ ψ : Module.Dual ℚ M, ∀ c ∈ P, η c = ψ (d c) := by
  obtain ⟨ψ, hψ⟩ := exists_dual_comp_eq (d.comp P.subtype) (η.comp P.subtype)
    fun c hc => hη c.1 c.2 hc
  exact ⟨ψ, fun c hc => (hψ ⟨c, hc⟩).symm⟩

theorem exists_factor_boundary (A W : Set X) (j : ℕ)
    (η : Module.Dual ℚ (relativeSingularDegree A (j + 1)))
    (hη : ∀ c ∈ (relativeInside A W).degree (j + 1), relativeSingularBoundary A j c = 0 → η c = 0) :
    ∃ ψ : Module.Dual ℚ (relativeSingularDegree A j),
      ∀ c ∈ (relativeInside A W).degree (j + 1), η c = ψ (relativeSingularBoundary A j c) :=
  exists_dual_factor (M := relativeSingularDegree A j) (N := relativeSingularDegree A (j + 1))
    (relativeSingularBoundary A j) ((relativeInside A W).degree (j + 1)) η hη

theorem thomCap_homotopic (π : X ⟶ B) (A : Set X) (V : Set B) (k : ℕ)
    (φ φ' : Module.Dual ℚ (relativeSingularDegree A k))
    (h : ∀ c ∈ (relativeInside A (π ⁻¹' V)).degree k,
      chainD (relativeSingularComplex A) k (k - 1) c = 0 → φ' c = φ c)
    (m : ℕ) (z : relativeSingularDegree A (k + m)) (hz : z ∈ (relativeInside A (π ⁻¹' V)).degree (k + m))
    (hc : chainD (relativeSingularComplex A) (k + m) (k + m - 1) z = 0) :
    ∃ t ∈ (relativeInside (∅ : Set B) V).degree (m + 1),
      chainD (relativeSingularComplex (∅ : Set B)) (m + 1) m t =
        thomCap π A k φ' m z - thomCap π A k φ m z := by
  have key : ∃ t ∈ insideChainDegree (π ⁻¹' V) (m + 1),
      freeSimplicialBoundary (TopCat.toSSet.obj X) m t =
        cochainCap A m k (k + m) (Nat.add_comm m k) (φ' - φ) z.1 := by
    cases k with
    | zero =>
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      exact (cochainCap_inside_zero A (π ⁻¹' V) m 0 (0 + m) (Nat.add_comm m 0) (φ' - φ)
        (fun c hc' => sub_eq_zero.mpr (h c hc' (chainD_zero (relativeSingularComplex A) c)))
        z.1 hz).symm
    | succ j =>
      obtain ⟨ψ, hψ⟩ := exists_factor_boundary A (π ⁻¹' V) j (φ' - φ) fun c hc' hd =>
        sub_eq_zero.mpr (h c hc' ((relativeSingularComplex_chainD A j c).trans hd))
      exact exists_cochainCap_boundary A (π ⁻¹' V) m j (j + 1 + m) (Nat.add_comm m (j + 1))
        (φ' - φ) ψ hψ z hz hc
  obtain ⟨t, ht, e⟩ := key
  let s : relativeSingularDegree (∅ : Set B) (m + 1) :=
    relativeSingularProject (∅ : Set B) (m + 1) (freeSimplicialMap (TopCat.toSSet.map π) (m + 1) t)
  have hs : s.1 = freeSimplicialMap (TopCat.toSSet.map π) (m + 1) t :=
    relativeSingularProject_empty_coe _ _
  refine ⟨s, ?_, ?_⟩
  · change s.1 ∈ insideChainDegree V (m + 1)
    rw [hs]
    refine (Finsupp.mem_supported ℚ _).mpr fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := freeSimplicialMap_support _ _ _ _ hx
    have hy' := (Finsupp.mem_supported ℚ _).mp ht hy
    rintro _ ⟨v, rfl⟩
    exact hy' ⟨v, rfl⟩
  · refine (relativeSingularComplex_chainD (∅ : Set B) m s).trans ?_
    apply Subtype.ext
    change (relativeSingularBoundary (∅ : Set B) m s).1 =
      (thomCap π A k φ' m z : relativeSingularDegree (∅ : Set B) m).1 -
        (thomCap π A k φ m z : relativeSingularDegree (∅ : Set B) m).1
    have e' : relativeSingularBoundary (∅ : Set B) m s =
        relativeSingularProject (∅ : Set B) m (freeSimplicialBoundary (TopCat.toSSet.obj B) m
          (freeSimplicialMap (TopCat.toSSet.map π) (m + 1) t)) :=
      relativeSingularBoundary_project (∅ : Set B) m _
    rw [e', relativeSingularProject_empty_coe, thomCap_coe, thomCap_coe, freeSimplicialMap_boundary, e,
      cochainCap_sub, map_sub]

end Novikov
