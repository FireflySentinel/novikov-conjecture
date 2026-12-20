module

public import Novikov.BorelSlant
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Analysis
  OAI.Topology.SingularHomology
open scoped Simplicial unitInterval Classical

namespace Novikov

open RationalStableSemiSimplicialData

theorem homologyMap_eq_of_boundary {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f g : K ⟶ L) (j : ℤ)
    (h : ∀ x : K.X j, K.d j (j-1) x = 0 →
      ∃ w : L.X (j+1), L.d (j+1) j w = f.f j x - g.f j x) :
    homologyMap f j = homologyMap g j := by
  apply (cancel_epi (K.homologyπ j)).1
  rw [homologyπ_naturality, homologyπ_naturality]
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  have hx : K.d j (j-1) (K.iCycles j c) = 0 := ConcreteCategory.congr_hom (K.iCycles_d j (j-1)) c
  obtain ⟨w, hw⟩ := h _ hx
  have e : cyclesMap f j c = cyclesMap g j c + L.toCycles (j+1) j w := by
    have hi : Function.Injective (L.iCycles j) :=
      (ModuleCat.mono_iff_injective (L.iCycles j)).mp inferInstance
    apply hi
    have hf := ConcreteCategory.congr_hom (cyclesMap_i f j) c
    have hg := ConcreteCategory.congr_hom (cyclesMap_i g j) c
    have ht := ConcreteCategory.congr_hom (L.toCycles_i (j+1) j) w
    refine hf.trans (Eq.trans ?_ (map_add (L.iCycles j).hom _ _).symm)
    change f.f j (K.iCycles j c) =
      L.iCycles j (cyclesMap g j c) + L.iCycles j (L.toCycles (j+1) j w)
    have hg' : L.iCycles j (cyclesMap g j c) = g.f j (K.iCycles j c) := hg
    have ht' : L.iCycles j (L.toCycles (j+1) j w) = L.d (j+1) j w := ht
    rw [hg', ht', hw]
    exact (add_sub_cancel _ _).symm
  have hz : L.homologyπ j (L.toCycles (j+1) j w) = 0 :=
    ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ (j+1) j) w
  change L.homologyπ j (cyclesMap f j c) = L.homologyπ j (cyclesMap g j c)
  rw [e]
  exact (map_add (L.homologyπ j).hom _ _).trans
    ((congrArg (fun t => L.homologyπ j (cyclesMap g j c) + t) hz).trans (add_zero _))

section Augmentation

variable (m : ℕ) (k : ℤ) (Y : Type) [TopologicalSpace Y]

abbrev slantTarget : ChainComplex (ModuleCat.{1} ℚ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) ((m:ℤ) - k)).obj
    (ModuleCat.of ℚ (ULift.{1} ℚ))

theorem zero_index : ((0:ℕ):ℤ) - k = ((m:ℤ) - k) - m := by
  push_cast
  omega

def augmentationZero : (singularChains Y).X 0 ⟶ ModuleCat.of ℚ (ULift.{1} ℚ) :=
  ModuleCat.ofHom (Finsupp.linearCombination ℚ (fun _ : ULift.{1} C(Simplex 0, Y) =>
    ULift.up.{1} (1:ℚ)))

theorem augmentationZero_basis (τ : C(Simplex 0, Y)) :
    augmentationZero Y (singularBasis 0 τ) = ULift.up.{1} (1:ℚ) := by
  unfold augmentationZero singularBasis
  erw [Finsupp.linearCombination_single]
  exact one_smul ℚ _

theorem singularChains_d_augmentationZero :
    (singularChains Y).d 1 0 ≫ augmentationZero Y = 0 := by
  refine singularChains_hom_ext fun τ => ?_
  change augmentationZero Y ((singularChains Y).d 1 0 (singularBasis 1 τ)) = 0
  rw [singularChains_d_basis, map_sum, Finset.sum_range_succ, Finset.sum_range_one, map_smul,
    map_smul]
  erw [augmentationZero_basis, augmentationZero_basis]
  simp

def slantAugmentation : shiftDown m (shiftedSingular k Y) ⟶ slantTarget m k :=
  mkHomToSingle
    ((shiftedIso k Y 0 (((m:ℤ) - k) - m) (zero_index m k)).hom ≫ augmentationZero Y)
    (fun i (hi : ((m:ℤ) - k) + 1 = i) => by
      have h1 : ((1:ℕ):ℤ) - k = i - m := by
        push_cast
        omega
      change ((-1:ℚ)^m • (shiftedSingular k Y).d (i - m) (((m:ℤ) - k) - m)) ≫ _ = 0
      rw [shiftedSingular_d k Y 1 0 _ _ h1 (zero_index m k)]
      refine (Linear.smul_comp _ _ _ _ _ _).trans (smul_eq_zero_of_right _ ?_)
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      let e := shiftedIso k Y 0 (((m:ℤ) - k) - m) (zero_index m k)
      let z := (singularChains Y).d 1 0 ((shiftedIso k Y 1 (i - m) h1).hom x)
      change augmentationZero Y (e.hom (e.inv z)) = 0
      have h2 : e.hom (e.inv z) = z := ConcreteCategory.congr_hom e.inv_hom_id z
      rw [h2]
      exact ConcreteCategory.congr_hom (singularChains_d_augmentationZero Y)
        ((shiftedIso k Y 1 (i - m) h1).hom x))

theorem slantAugmentation_f :
    (slantAugmentation m k Y).f ((m:ℤ) - k) =
      (shiftedIso k Y 0 (((m:ℤ) - k) - m) (zero_index m k)).hom ≫ augmentationZero Y ≫
        (singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - k) (ModuleCat.of ℚ (ULift.{1} ℚ))).inv := by
  exact (mkHomToSingle_f _ _).trans (Category.assoc _ _ _)

theorem slantAugmentation_natural {Y' : Type} [TopologicalSpace Y'] (g : C(Y, Y')) :
    shiftDownMap m (shiftedSetChainMap (singularDeltaMap g) k) ≫ slantAugmentation m k Y' =
      slantAugmentation m k Y := by
  refine to_single_hom_ext ?_
  change (shiftedSetChainMap (singularDeltaMap g) k).f (((m:ℤ) - k) - m) ≫
      (slantAugmentation m k Y').f ((m:ℤ) - k) = (slantAugmentation m k Y).f ((m:ℤ) - k)
  rw [slantAugmentation_f, slantAugmentation_f]
  have e : (shiftedSetChainMap (singularDeltaMap g) k).f (((m:ℤ) - k) - m) =
      (shiftedIso k Y 0 (((m:ℤ) - k) - m) (zero_index m k)).hom ≫ (singularChainsMap g).f 0 ≫
        (shiftedIso k Y' 0 (((m:ℤ) - k) - m) (zero_index m k)).inv :=
    extendMap_f _ _ (zero_index m k)
  rw [e]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h : (singularChainsMap g).f 0 ≫ augmentationZero Y' = augmentationZero Y := by
    refine singularChains_hom_ext fun τ => ?_
    change augmentationZero Y' ((singularChainsMap g).f 0 (singularBasis 0 τ)) =
      augmentationZero Y (singularBasis 0 τ)
    rw [singularChainsMap_basis, augmentationZero_basis, augmentationZero_basis]
  rw [reassoc_of% h]

variable (w : Y) (H : ContinuousMap.Homotopy (ContinuousMap.id Y) (ContinuousMap.const Y w))

def slantSection : slantTarget m k ⟶ shiftDown m (shiftedSingular k Y) :=
  mkHomFromSingle
    (ModuleCat.ofHom ((ULift.moduleEquiv : ULift.{1} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
      (singularBasis 0 (ContinuousMap.const (Simplex 0) w))) ≫
      (shiftedIso k Y 0 (((m:ℤ) - k) - m) (zero_index m k)).inv)
    (fun i (hi : i + 1 = (m:ℤ) - k) => by
      have hz : (shiftedSingular k Y).d (((m:ℤ) - k) - m) (i - m) = 0 :=
        (isZero_extend_X _ (stableLevelEmbedding k) (i - m) (fun q hq => by
          change (q:ℤ) - k = i - m at hq
          omega)).eq_of_tgt _ _
      change _ ≫ ((-1:ℚ)^m • (shiftedSingular k Y).d (((m:ℤ) - k) - m) (i - m)) = 0
      exact (congrArg _ (show (-1:ℚ)^m • (shiftedSingular k Y).d (((m:ℤ) - k) - m) (i - m) = 0 by
        rw [hz, smul_zero])).trans comp_zero)

theorem slantSection_augmentation : slantSection m k Y w ≫ slantAugmentation m k Y = 𝟙 _ := by
  refine from_single_hom_ext ?_
  refine (congrArg₂ (· ≫ ·) (mkHomFromSingle_f _ _) (slantAugmentation_f m k Y)).trans ?_
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  let e := shiftedIso k Y 0 (((m:ℤ) - k) - m) (zero_index m k)
  let s := singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - k) (ModuleCat.of ℚ (ULift.{1} ℚ))
  let z : (singularChains Y).X 0 :=
    (s.hom a : ULift.{1} ℚ).down • singularBasis 0 (ContinuousMap.const (Simplex 0) w)
  change s.inv (augmentationZero Y (e.hom (e.inv z))) = a
  have h2 : e.hom (e.inv z) = z := ConcreteCategory.congr_hom e.inv_hom_id z
  have h3 : augmentationZero Y z = s.hom a := by
    refine (map_smul (augmentationZero Y).hom _ _).trans ?_
    refine (congrArg (fun t => (s.hom a : ULift.{1} ℚ).down • t)
      (augmentationZero_basis Y _)).trans (ULift.down_injective ?_)
    exact mul_one _
  rw [h2, h3]
  exact ConcreteCategory.congr_hom s.hom_inv_id a

def singularCone (n : ℕ) : (singularChains Y).X n →ₗ[ℚ] (singularChains Y).X (n+1) :=
  (singularChainsEquiv Y (n+1)).symm.toLinearMap ∘ₗ Chains.cone ℚ H n ∘ₗ
    (singularChainsEquiv Y n).toLinearMap

theorem singularCone_apply (n : ℕ) (x : (singularChains Y).X n) :
    singularChainsEquiv Y (n+1) (singularCone Y w H n x) =
      Chains.cone ℚ H n (singularChainsEquiv Y n x) :=
  (singularChainsEquiv Y (n+1)).apply_symm_apply _

theorem singularCone_succ (n : ℕ) (x : (singularChains Y).X (n+1))
    (hx : (singularChains Y).d (n+1) n x = 0) :
    (singularChains Y).d (n+2) (n+1) (singularCone Y w H (n+1) x) = x := by
  apply (singularChainsEquiv Y (n+1)).injective
  rw [singularChainsEquiv_d, singularCone_apply, Chains.boundary_cone_succ,
    ← singularChainsEquiv_d, hx]
  simp

theorem augmentationZero_eq (x : (singularChains Y).X 0) :
    (augmentationZero Y x).down = Chains.augment ℚ (singularChainsEquiv Y 0 x) := by
  have h : (ULift.moduleEquiv : ULift.{1} ℚ ≃ₗ[ℚ] ℚ).toLinearMap ∘ₗ (augmentationZero Y).hom =
      (Chains.augment ℚ) ∘ₗ (singularChainsEquiv Y 0).toLinearMap := by
    refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
    change (augmentationZero Y (singularBasis 0 τ.down)).down =
      Chains.augment ℚ (singularChainsEquiv Y 0 (singularBasis 0 τ.down))
    rw [augmentationZero_basis, singularChainsEquiv_basis, Chains.augment_generator]
  exact LinearMap.congr_fun h x

theorem singularCone_zero (x : (singularChains Y).X 0) :
    (singularChains Y).d 1 0 (singularCone Y w H 0 x) =
      x - (augmentationZero Y x).down • singularBasis 0 (ContinuousMap.const (Simplex 0) w) := by
  apply (singularChainsEquiv Y 0).injective
  rw [singularChainsEquiv_d, singularCone_apply, Chains.boundary_cone_zero, map_sub, map_smul,
    singularChainsEquiv_basis, augmentationZero_eq]

include H in
theorem slantAugmentation_quasiIso : QuasiIso (slantAugmentation m k Y) := by
  refine ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  have hsec : homologyMap (slantSection m k Y w) j ≫ homologyMap (slantAugmentation m k Y) j =
      𝟙 _ := by
    rw [← homologyMap_comp, slantSection_augmentation, homologyMap_id]
  have hret : homologyMap (slantAugmentation m k Y) j ≫ homologyMap (slantSection m k Y w) j =
      𝟙 _ := by
    rw [← homologyMap_comp, ← homologyMap_id]
    symm
    refine homologyMap_eq_of_boundary _ _ j fun x hx => ?_
    change ∃ v : (shiftedSingular k Y).X ((j+1) - m),
      ((-1:ℚ)^m • (shiftedSingular k Y).d ((j+1) - m) (j - m)) v =
        x - (slantSection m k Y w).f j ((slantAugmentation m k Y).f j x)
    change (shiftedSingular k Y).X (j - m) at x
    change ((-1:ℚ)^m • (shiftedSingular k Y).d (j - m) ((j-1) - m)) x = 0 at hx
    by_cases hn : ∃ n : ℕ, (n:ℤ) - k = j - m
    swap
    · have : Subsingleton ((shiftedSingular k Y).X (j - m)) :=
        ModuleCat.subsingleton_of_isZero (isZero_extend_X _ (stableLevelEmbedding k) (j - m)
          (fun n h => hn ⟨n, h⟩))
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨n, hn⟩ := hn
    have hsign : ((-1:ℚ)^m) * ((-1:ℚ)^m) = 1 := by
      rw [← mul_pow]
      norm_num
    have hn1 : (((n+1 : ℕ)) : ℤ) - k = (j+1) - m := by
      push_cast
      omega
    have hd := shiftedSingular_d k Y (n+1) n _ _ hn1 hn
    let y : (singularChains Y).X n := (shiftedIso k Y n (j - m) hn).hom x
    have hxy : (shiftedIso k Y n (j - m) hn).inv y = x :=
      ConcreteCategory.congr_hom (shiftedIso k Y n (j - m) hn).hom_inv_id x
    have key : ∀ z : (singularChains Y).X (n+1),
        ((-1:ℚ)^m • (shiftedSingular k Y).d ((j+1) - m) (j - m))
          ((-1:ℚ)^m • (shiftedIso k Y (n+1) ((j+1) - m) hn1).inv z) =
        (shiftedIso k Y n (j - m) hn).inv ((singularChains Y).d (n+1) n z) := by
      intro z
      change (-1:ℚ)^m • (shiftedSingular k Y).d ((j+1) - m) (j - m)
        ((-1:ℚ)^m • (shiftedIso k Y (n+1) ((j+1) - m) hn1).inv z) = _
      rw [map_smul, smul_smul, hsign, one_smul, hd]
      change (shiftedIso k Y n (j - m) hn).inv ((singularChains Y).d (n+1) n
        ((shiftedIso k Y (n+1) ((j+1) - m) hn1).hom
          ((shiftedIso k Y (n+1) ((j+1) - m) hn1).inv z))) = _
      have hi : (shiftedIso k Y (n+1) ((j+1) - m) hn1).hom
          ((shiftedIso k Y (n+1) ((j+1) - m) hn1).inv z) = z :=
        ConcreteCategory.congr_hom (shiftedIso k Y (n+1) ((j+1) - m) hn1).inv_hom_id z
      rw [hi]
    cases n with
    | zero =>
      have hj : j = (m:ℤ) - k := by
        push_cast at hn
        omega
      subst hj
      refine ⟨(-1:ℚ)^m • (shiftedIso k Y 1 (((m:ℤ) - k + 1) - m) hn1).inv
        (singularCone Y w H 0 y), ?_⟩
      refine (key _).trans ?_
      rw [singularCone_zero, map_sub, map_smul, hxy]
      congr 1
      have hv : (slantSection m k Y w).f ((m:ℤ) - k) ((slantAugmentation m k Y).f ((m:ℤ) - k) x) =
          (augmentationZero Y y).down • (shiftedIso k Y 0 (((m:ℤ) - k) - m) hn).inv
            (singularBasis 0 (ContinuousMap.const (Simplex 0) w)) := by
        refine (congrArg _ (ConcreteCategory.congr_hom (slantAugmentation_f m k Y) x)).trans ?_
        refine (ConcreteCategory.congr_hom (mkHomFromSingle_f _ _) _).trans ?_
        let s := singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - k) (ModuleCat.of ℚ (ULift.{1} ℚ))
        have hc : s.hom (s.inv (augmentationZero Y y)) = augmentationZero Y y :=
          ConcreteCategory.congr_hom s.inv_hom_id _
        change (shiftedIso k Y 0 (((m:ℤ) - k) - m) hn).inv
          ((s.hom (s.inv (augmentationZero Y y)) : ULift.{1} ℚ).down •
            singularBasis 0 (ContinuousMap.const (Simplex 0) w)) = _
        rw [hc, map_smul]
      exact hv.symm
    | succ n =>
      have hj : j ≠ (m:ℤ) - k := by
        push_cast at hn
        omega
      have hy : (singularChains Y).d (n+1) n y = 0 := by
        have hn0 : (n:ℤ) - k = (j-1) - m := by
          push_cast at hn
          omega
        rw [shiftedSingular_d k Y (n+1) n _ _ hn hn0] at hx
        have h₁ : (-1:ℚ)^m • (shiftedIso k Y n ((j-1) - m) hn0).inv
            ((singularChains Y).d (n+1) n y) = 0 := hx
        have h₂ := (smul_eq_zero.mp h₁).resolve_left (pow_ne_zero m (by norm_num))
        have hi : (shiftedIso k Y n ((j-1) - m) hn0).hom
            ((shiftedIso k Y n ((j-1) - m) hn0).inv ((singularChains Y).d (n+1) n y)) =
            (singularChains Y).d (n+1) n y :=
          ConcreteCategory.congr_hom (shiftedIso k Y n ((j-1) - m) hn0).inv_hom_id _
        rw [h₂, map_zero] at hi
        exact hi.symm
      refine ⟨(-1:ℚ)^m • (shiftedIso k Y (n+2) ((j+1) - m) hn1).inv
        (singularCone Y w H (n+1) y), ?_⟩
      refine (key _).trans ?_
      rw [singularCone_succ Y w H n y hy, hxy]
      have hz : (slantSection m k Y w).f j = 0 :=
        (isZero_single_obj_X (ComplexShape.down ℤ) ((m:ℤ) - k)
          (ModuleCat.of ℚ (ULift.{1} ℚ)) j hj).eq_of_src _ _
      rw [hz]
      exact (sub_zero x).symm
  exact ⟨⟨homologyMap (slantSection m k Y w) j, hret, hsec⟩⟩

end Augmentation

section Contraction

variable (G : Type) [Group G]

def universalBaseVertex : UniversalGroupSpace G :=
  realizationModelMk (tupleSimplicial G) ⦋0⦌ (fun _ => 1) (Convexity.StdSimplex.single 0)

def universalContraction :
    ContinuousMap.Homotopy (ContinuousMap.id (UniversalGroupSpace G))
      (ContinuousMap.const (UniversalGroupSpace G) (universalBaseVertex G)) where
  toFun p := tupleJoin p.1 p.2 (universalBaseVertex G)
  continuous_toFun := by
    have h := (tupleJoin_continuous_simplex (A := G) ⦋0⦌ (fun _ => 1)).comp
      (continuous_snd.prodMk (continuous_fst.prodMk
        (continuous_const (y := (Convexity.StdSimplex.single 0 : SimplexWeight ⦋0⦌)))) :
          Continuous (fun p : unitInterval × UniversalGroupSpace G =>
            (p.2, (p.1, (Convexity.StdSimplex.single 0 : SimplexWeight ⦋0⦌)))))
    exact h
  map_zero_left x := tupleJoin_zero x _
  map_one_left x := tupleJoin_one x _

instance universalGroupSpace_contractible : ContractibleSpace (UniversalGroupSpace G) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨universalBaseVertex G, ⟨universalContraction G⟩⟩

def borelOrbitFree :
    borelOrbitSpace G (G ⧸ (⊥ : Subgroup G)) ≃ₜ UniversalGroupSpace G where
  toFun := Quotient.lift
    (fun x : borelCopy (G ⧸ (⊥ : Subgroup G)) × UniversalGroupSpace G =>
      (QuotientGroup.quotientBot (show G ⧸ (⊥ : Subgroup G) from x.1))⁻¹ • x.2) (by
    rintro a b ⟨g, hg⟩
    obtain ⟨s, e⟩ := b
    subst hg
    change (QuotientGroup.quotientBot (g • (show G ⧸ (⊥ : Subgroup G) from s)))⁻¹ • (g • e) =
      (QuotientGroup.quotientBot (show G ⧸ (⊥ : Subgroup G) from s))⁻¹ • e
    have h : QuotientGroup.quotientBot (g • (show G ⧸ (⊥ : Subgroup G) from s)) =
        g * QuotientGroup.quotientBot (show G ⧸ (⊥ : Subgroup G) from s) := by
      induction (show G ⧸ (⊥ : Subgroup G) from s) using QuotientGroup.induction_on with
      | _ a => rfl
    rw [h, mul_inv_rev, mul_smul, inv_smul_smul])
  invFun e := borelOrbitMk G _ ((1:G) : G ⧸ (⊥ : Subgroup G)) e
  left_inv y := by
    induction y using Quotient.ind with
    | _ x =>
      obtain ⟨s, e⟩ := x
      let t : G ⧸ (⊥ : Subgroup G) := s
      let a : G := QuotientGroup.quotientBot t
      change borelOrbitMk G _ ((1:G) : G ⧸ (⊥ : Subgroup G)) (a⁻¹ • e) = borelOrbitMk G _ t e
      have ht : a • ((1:G) : G ⧸ (⊥ : Subgroup G)) = t := by
        apply QuotientGroup.quotientBot.injective
        change QuotientGroup.quotientBot (((a * 1 : G)) : G ⧸ (⊥ : Subgroup G)) = a
        rw [mul_one]
        rfl
      rw [← borelOrbitMk_smul G _ a, smul_inv_smul, ht]
  right_inv e := by
    change (QuotientGroup.quotientBot ((1:G) : G ⧸ (⊥ : Subgroup G)))⁻¹ • e = e
    have h : QuotientGroup.quotientBot ((1:G) : G ⧸ (⊥ : Subgroup G)) = 1 := rfl
    rw [h, inv_one, one_smul]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_prod_of_discrete_left.mpr fun s =>
      continuous_const_smul (QuotientGroup.quotientBot (show G ⧸ (⊥ : Subgroup G) from s))⁻¹
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem borelOrbitSpace_contractible (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    ContractibleSpace (borelOrbitSpace G (G ⧸ K.obj.subgroup)) := by
  have h : ∀ H : Subgroup G, H = ⊥ → ContractibleSpace (borelOrbitSpace G (G ⧸ H)) := by
    rintro H rfl
    exact (borelOrbitFree G).contractibleSpace
  exact h _ K.property

end Contraction

end Novikov
