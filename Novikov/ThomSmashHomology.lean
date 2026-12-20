module

public import Novikov.BorelTransverseSlant
public import Novikov.ThomIsomorphism
public import Novikov.ThomSmash
public import Novikov.ThomChainModel

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Set
  OAI.Topology.SingularHomology
open scoped Simplicial Classical

namespace Novikov

open RationalStableSemiSimplicialData

def smashDeltaMap (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    singularDeltaSet (ThomSpace q k PUnit × Y) ⟶ singularDeltaSet (ThomSpace q k Y) where
  app _ := TypeCat.ofHom fun s => ⟨ThomSpace.smashSimplex s.down⟩

namespace ThomSpace

variable {q k : ℕ} {Y : Type} [TopologicalSpace Y]

def smashChains (n : ℕ) :
    Chains ℚ (ThomSpace q k PUnit × Y) n →ₗ[ℚ] Chains ℚ (ThomSpace q k Y) n :=
  Finsupp.lmapDomain ℚ ℚ smashSimplex

theorem smashChains_generator (n : ℕ) (τ : C(Simplex n, ThomSpace q k PUnit × Y)) :
    smashChains n (Chains.generator τ) = (Chains.generator (smashSimplex τ) : Chains ℚ _ n) :=
  Finsupp.mapDomain_single

theorem smashChains_boundary (n : ℕ) (x : Chains ℚ (ThomSpace q k PUnit × Y) (n+1)) :
    Chains.boundary ℚ n (smashChains (n+1) x) = smashChains n (Chains.boundary ℚ n x) := by
  have h : (Chains.boundary ℚ n).comp (smashChains (q:=q) (k:=k) (Y:=Y) (n+1)) =
      (smashChains n).comp (Chains.boundary ℚ n) := by
    refine Chains.hom_ext (fun τ => ?_)
    change Chains.boundary ℚ n (smashChains (n+1) (Chains.generator τ)) =
      smashChains n (Chains.boundary ℚ n (Chains.generator τ))
    rw [smashChains_generator, Chains.boundary_generator, Chains.boundary_generator, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smashChains_generator]
    rfl
  exact LinearMap.congr_fun h x

theorem smash_point_map (z : ThomSpace q k PUnit) (y : Y) :
    height (smash z y) = height z :=
  height_map _ _

theorem exists_smash_section :
    ∃ σ : C(range (universalDisk q k Y), ThomSpace q k PUnit × Y),
      (∀ t, smash (σ t).1 (σ t).2 = t.val) ∧ ∀ t, height (σ t).1 = height t.val := by
  let e := (isOpenEmbedding_universalDisk (q:=q) (k:=k) (Y:=Y)).isEmbedding.toHomeomorph
  let P : C(OrientedPlane q k × Y, OrientedPlane q k) := ContinuousMap.fst
  let P₀ : C(OrientedPlane q k × PUnit, OrientedPlane q k) := ContinuousMap.fst
  let pt : C(PlaneDisk P, PlaneDisk P₀) :=
    ⟨fun p => ⟨((p.1.1.1, PUnit.unit), p.1.2), p.2⟩,
      (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        continuous_const).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let base : C(PlaneDisk P, Y) :=
    ⟨fun p => p.1.1.2, continuous_snd.comp (continuous_fst.comp continuous_subtype_val)⟩
  let σ : C(range (universalDisk q k Y), ThomSpace q k PUnit × Y) :=
    (((universalDisk q k PUnit).comp pt).prodMk base).comp ⟨e.symm, e.symm.continuous⟩
  have ht (t : range (universalDisk q k Y)) : universalDisk q k Y (e.symm t) = t.val :=
    congrArg Subtype.val (e.apply_symm_apply t)
  have hs (p : PlaneDisk P) : smash (universalDisk q k PUnit (pt p)) (base p) =
      universalDisk q k Y p := by
    change map (ContinuousMap.const PUnit (base p)) (point p.1.1.1 p.1.2 PUnit.unit) =
      point p.1.1.1 p.1.2 p.1.1.2
    exact map_point _ _ _ _
  refine ⟨σ, fun t => (hs (e.symm t)).trans (ht t), fun t => ?_⟩
  change height (universalDisk q k PUnit (pt (e.symm t))) = height t.val
  rw [← ht t]
  exact (bundleMap_height ContinuousMap.fst ContinuousMap.snd (pt (e.symm t))).trans
    (bundleMap_height ContinuousMap.fst ContinuousMap.snd (e.symm t)).symm

theorem exists_smash_cycle (n : ℕ) (u : Chains ℚ (ThomSpace q k Y) (n+1))
    (hu : Chains.boundary ℚ n u = 0) :
    ∃ a : Chains ℚ (ThomSpace q k PUnit × Y) (n+1), Chains.boundary ℚ n a = 0 ∧
      ∃ w, Chains.boundary ℚ (n+1) w = smashChains (n+1) a - u := by
  let A : Set (ThomSpace q k Y) := range (universalDisk q k Y)
  let B : Set (ThomSpace q k Y) := {t | 0 < height t}
  have hA : IsOpen A := isOpenEmbedding_universalDisk.isOpen_range
  have hB : IsOpen B := isOpen_lt continuous_const continuous_height
  have hAB : A ∪ B = univ := range_universalDisk_union
  have huc : u ∈ (singularComplex ℚ (ThomSpace q k Y)).cycles (n+1) :=
    (Complex.mem_cycles_succ ..).mpr hu
  obtain ⟨y, -, hy⟩ := Excision.exists_small_representative (R:=ℚ) (U:=A) (V:=B) hA hB u
    (by
      change u ∈ Chains.supportedIn ℚ (A ∪ B) (n+1)
      rw [hAB]
      exact Chains.mem_supportedIn_univ u)
    ((Excision.smallComplex ℚ A B).projection.maps_cycles huc)
  rw [Excision.smallChains_eq_sup, Submodule.mem_sup] at hy
  obtain ⟨uA, huA, uB, huB, he⟩ := hy
  rw [← Chains.range_push_inclusion] at huA
  obtain ⟨aA, haA⟩ := huA
  obtain ⟨σ, hσ, hσh⟩ := exists_smash_section (q:=q) (k:=k) (Y:=Y)
  let a := Chains.push ℚ σ (n+1) aA
  have hsa : smashChains (n+1) a = uA := by
    rw [← haA]
    have h : (smashChains (q:=q) (k:=k) (Y:=Y) (n+1)).comp (Chains.push ℚ σ (n+1)) =
        Chains.push ℚ (Chains.inclusion A) (n+1) := by
      refine Chains.hom_ext (fun τ => ?_)
      change smashChains (n+1) (Chains.push ℚ σ (n+1) (Chains.generator τ)) =
        Chains.push ℚ (Chains.inclusion A) (n+1) (Chains.generator τ)
      have h₁ : Chains.push ℚ σ (n+1) (Chains.generator τ) = Chains.generator (σ.comp τ) := by
        simp [Chains.push]
      have h₂ : Chains.push ℚ (Chains.inclusion A) (n+1) (Chains.generator τ) =
          Chains.generator ((Chains.inclusion A).comp τ) := by
        simp [Chains.push]
      rw [h₁, h₂, smashChains_generator]
      exact congrArg _ (ContinuousMap.ext fun x => hσ (τ x))
    exact LinearMap.congr_fun h aA
  have hdu : Chains.boundary ℚ n uA = -Chains.boundary ℚ n uB := by
    have h₁ : Chains.boundary ℚ n (u - Chains.boundary ℚ (n+1) y) = 0 := by
      rw [map_sub, hu]
      exact (sub_eq_zero.mpr ((singularComplex ℚ (ThomSpace q k Y)).d_sq (n+1-1) y ▸ rfl)).trans rfl
    rw [← he, map_add] at h₁
    exact eq_neg_of_add_eq_zero_left h₁
  have hdB : Chains.boundary ℚ n uB ∈ Chains.supportedIn ℚ B n :=
    (Chains.supportedComplex ℚ B).d_mem huB
  have hdaA : Chains.boundary ℚ n aA ∈ Chains.supportedIn ℚ (Subtype.val ⁻¹' B) n := by
    refine Chains.supportedIn_preimage ℚ (Chains.inclusion A) Topology.IsEmbedding.subtypeVal _ ?_
    rw [Chains.push_boundary, haA, hdu]
    exact Submodule.neg_mem _ hdB
  let W : Set (ThomSpace q k PUnit × Y) := {p | 0 < height p.1}
  have hda : Chains.boundary ℚ n a ∈ Chains.supportedIn ℚ W n := by
    rw [← Chains.push_boundary]
    refine Chains.push_supportedIn ℚ σ (fun t ht => ?_) n hdaA
    change 0 < height (σ t).1
    rw [hσh]
    exact ht
  rw [← Chains.range_push_inclusion] at hda
  obtain ⟨c, hc⟩ := hda
  let V : Set (ThomSpace q k PUnit) := {t | 0 < height t}
  have hV : ContractibleSpace V := contractible_nonzero
  obtain ⟨z₀, ⟨H⟩⟩ := id_nullhomotopic V
  let pr : C(W, Y) := ContinuousMap.snd.comp (Chains.inclusion W)
  let r : C(Y, W) :=
    ⟨fun y => ⟨(z₀.val, y), z₀.2⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let first : C(W, V) :=
    ⟨fun p => ⟨p.val.1, p.2⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hhom : (ContinuousMap.id W).Homotopic (r.comp pr) := by
    refine ⟨{ toFun := fun s => ⟨((H (s.1, first s.2)).val, s.2.val.2), (H (s.1, first s.2)).2⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_subtype_val.comp (H.continuous.comp
          (continuous_fst.prodMk (first.continuous.comp continuous_snd)))
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    · intro p
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact congrArg Subtype.val (H.apply_zero (first p))
    · intro p
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact congrArg Subtype.val (H.apply_one (first p))
  have hcb : ∃ b : Chains ℚ W (n+1), Chains.boundary ℚ n b = c := by
    have hcc : c ∈ (singularComplex ℚ W).cycles n := by
      cases n with
      | zero => exact Complex.mem_cycles_zero ..
      | succ n =>
        refine (Complex.mem_cycles_succ ..).mpr ?_
        refine Chains.injective_push ℚ (Chains.inclusion W) Subtype.val_injective n ?_
        change Chains.push ℚ (Chains.inclusion W) n (Chains.boundary ℚ n c) = _
        rw [Chains.push_boundary, hc]
        exact ((singularComplex ℚ _).d_sq n a).trans (map_zero _).symm
    have hpr : Chains.push ℚ pr n c = Chains.boundary ℚ n (Chains.push ℚ ContinuousMap.snd (n+1) a) := by
      rw [← push_comp, hc, Chains.push_boundary]
    have h₀ : Homology.map ℚ pr n ((singularComplex ℚ W).cycleClass c hcc) = 0 := by
      have h₁ : Chains.push ℚ pr n c ∈ (singularComplex ℚ Y).cycles n :=
        (inducedMap ℚ pr).maps_cycles hcc
      change (singularComplex ℚ Y).cycleClass (Chains.push ℚ pr n c) h₁ = 0
      exact (Complex.cycleClass_eq_zero_iff ..).mpr ⟨_, hpr.symm⟩
    have h₂ : (singularComplex ℚ W).cycleClass c hcc = 0 := by
      have h := DFunLike.congr_fun (Homology.map_eq_of_homotopic ℚ hhom n)
        ((singularComplex ℚ W).cycleClass c hcc)
      rw [Homology.map_id, Homology.map_comp] at h
      change (singularComplex ℚ W).cycleClass c hcc =
        Homology.map ℚ r n (Homology.map ℚ pr n ((singularComplex ℚ W).cycleClass c hcc)) at h
      rw [h₀, map_zero] at h
      exact h
    exact (Complex.cycleClass_eq_zero_iff ..).mp h₂
  obtain ⟨b, hb⟩ := hcb
  let bb := Chains.push ℚ (Chains.inclusion W) (n+1) b
  have hbb : Chains.boundary ℚ n bb = Chains.boundary ℚ n a := by
    rw [← Chains.push_boundary, hb, hc]
  refine ⟨a - bb, by rw [map_sub, hbb, sub_self], ?_⟩
  have hsb : smashChains (n+1) bb ∈ Chains.supportedIn ℚ B (n+1) := by
    have h : bb ∈ Chains.supportedIn ℚ W (n+1) := Chains.push_inclusion_mem ℚ W b
    refine (Chains.mem_supportedIn _).mpr ?_
    have hW := (Chains.mem_supportedIn bb).mp h
    intro x hx
    obtain ⟨f, hf, t, rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hf)
    have hgW : g t ∈ W := hW (mem_iUnion₂.mpr ⟨g, hg, t, rfl⟩)
    change 0 < height (smash (g t).1 (g t).2)
    rw [smash_point_map]
    exact hgW
  let v := uB + smashChains (n+1) bb
  have hv : v ∈ Chains.supportedIn ℚ B (n+1) := Submodule.add_mem _ huB hsb
  have hsum : smashChains (n+1) (a - bb) - u = -(v + Chains.boundary ℚ (n+1) y) := by
    have hu' : u = uA + uB + Chains.boundary ℚ (n+1) y := by
      rw [he]
      abel
    rw [map_sub, hsa, hu']
    change uA - smashChains (n+1) bb - (uA + uB + Chains.boundary ℚ (n+1) y) =
      -(uB + smashChains (n+1) bb + Chains.boundary ℚ (n+1) y)
    abel
  have hvd : Chains.boundary ℚ n v = 0 := by
    have h₁ : Chains.boundary ℚ n (smashChains (n+1) (a - bb) - u) = 0 := by
      rw [map_sub, smashChains_boundary, map_sub, hbb, sub_self, map_zero, hu, sub_zero]
    rw [hsum, map_neg, map_add, neg_eq_zero] at h₁
    have h₂ : Chains.boundary ℚ n (Chains.boundary ℚ (n+1) y) = 0 :=
      (singularComplex ℚ (ThomSpace q k Y)).d_sq n y
    rwa [h₂, add_zero] at h₁
  rw [← Chains.range_push_inclusion] at hv
  obtain ⟨vB, hvB⟩ := hv
  have hcB : ContractibleSpace B := contractible_nonzero
  have hvBc : vB ∈ (singularComplex ℚ B).cycles (n+1) := by
    refine (Complex.mem_cycles_succ ..).mpr ?_
    refine Chains.injective_push ℚ (Chains.inclusion B) Subtype.val_injective n ?_
    change Chains.push ℚ (Chains.inclusion B) n (Chains.boundary ℚ n vB) = _
    rw [Chains.push_boundary, hvB]
    exact hvd.trans (map_zero _).symm
  have : Subsingleton (Homology ℚ B (n+1)) := Chains.subsingleton_of_contractible ..
  obtain ⟨e, hee⟩ := (Complex.cycleClass_eq_zero_iff _ hvBc).mp
    (Subsingleton.elim _ _)
  have hve : Chains.boundary ℚ (n+1) (Chains.push ℚ (Chains.inclusion B) (n+2) e) = v := by
    exact (Chains.push_boundary ℚ (Chains.inclusion B) (n+1) e).symm.trans
      ((congrArg _ hee).trans hvB)
  refine ⟨-(Chains.push ℚ (Chains.inclusion B) (n+2) e + y), ?_⟩
  rw [map_neg, map_add, hve, hsum]

end ThomSpace

theorem shiftedSmash_surjective (q k : ℕ) (Y : Type) [TopologicalSpace Y] (d : ℤ)
    (hd : 1 ≤ d + k) :
    Function.Surjective (homologyMap (shiftedSetChainMap (smashDeltaMap q k Y) (k:ℤ)) d) := by
  refine homologyMap_surjective_of_boundary _ d fun u hu => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (((n+1 : ℕ)) : ℤ) - (k:ℤ) = d :=
    ⟨(d + k - 1).toNat, by omega⟩
  have hn0 : (n:ℤ) - (k:ℤ) = d - 1 := by
    push_cast at hn
    omega
  have hn2 : (((n+2 : ℕ)) : ℤ) - (k:ℤ) = d + 1 := by
    push_cast at hn ⊢
    omega
  let X := ThomSpace q k Y
  let P := ThomSpace q k PUnit × Y
  let eX (m : ℕ) (j : ℤ) (h : (m:ℤ) - (k:ℤ) = j) := shiftedIso (k:ℤ) X m j h
  let eP (m : ℕ) (j : ℤ) (h : (m:ℤ) - (k:ℤ) = j) := shiftedIso (k:ℤ) P m j h
  have inv_hom {Z : Type} [TopologicalSpace Z] (m : ℕ) (j : ℤ) (h : (m:ℤ) - (k:ℤ) = j)
      (z : (shiftedSingular (k:ℤ) Z).X j) :
      (shiftedIso (k:ℤ) Z m j h).inv ((shiftedIso (k:ℤ) Z m j h).hom z) = z :=
    ConcreteCategory.congr_hom (shiftedIso (k:ℤ) Z m j h).hom_inv_id z
  have hom_inv {Z : Type} [TopologicalSpace Z] (m : ℕ) (j : ℤ) (h : (m:ℤ) - (k:ℤ) = j)
      (z : (singularChains Z).X m) :
      (shiftedIso (k:ℤ) Z m j h).hom ((shiftedIso (k:ℤ) Z m j h).inv z) = z :=
    ConcreteCategory.congr_hom (shiftedIso (k:ℤ) Z m j h).inv_hom_id z
  have dX {Z : Type} [TopologicalSpace Z] (m : ℕ) (i j : ℤ) (h : (((m+1 : ℕ)) : ℤ) - (k:ℤ) = i)
      (h' : (m:ℤ) - (k:ℤ) = j) (z : (singularChains Z).X (m+1)) :
      (shiftedSingular (k:ℤ) Z).d i j ((shiftedIso (k:ℤ) Z (m+1) i h).inv z) =
        (shiftedIso (k:ℤ) Z m j h').inv ((singularChains Z).d (m+1) m z) := by
    rw [shiftedSingular_d (k:ℤ) Z (m+1) m i j h h']
    change (shiftedIso (k:ℤ) Z m j h').inv ((singularChains Z).d (m+1) m
      ((shiftedIso (k:ℤ) Z (m+1) i h).hom ((shiftedIso (k:ℤ) Z (m+1) i h).inv z))) = _
    rw [hom_inv]
  let u₀ : (singularChains X).X (n+1) := (eX (n+1) d hn).hom u
  have hu₀ : (singularChains X).d (n+1) n u₀ = 0 := by
    have h := dX (Z:=X) n d (d-1) hn hn0 u₀
    rw [inv_hom, hu] at h
    have h' := congrArg (fun z => (shiftedIso (k:ℤ) X n (d-1) hn0).hom z) h
    simpa only [map_zero, hom_inv] using h'.symm
  have hchain : Chains.boundary ℚ n (singularChainsEquiv X (n+1) u₀) = 0 := by
    rw [← singularChainsEquiv_d, hu₀, map_zero]
  obtain ⟨a, ha, w, hw⟩ := ThomSpace.exists_smash_cycle n _ hchain
  have hsm (m : ℕ) (z : (singularChains P).X m) :
      singularChainsEquiv X m ((semiSimplicialModuleChainMap (Functor.whiskerRight
        (smashDeltaMap q k Y) stableRationalFree.{1})).f m z) =
      ThomSpace.smashChains m (singularChainsEquiv P m z) := by
    have h : (singularChainsEquiv X m).toLinearMap.comp ((semiSimplicialModuleChainMap
          (Functor.whiskerRight (smashDeltaMap q k Y) stableRationalFree.{1})).f m).hom =
        (ThomSpace.smashChains m).comp (singularChainsEquiv P m).toLinearMap := by
      refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
      change singularChainsEquiv X m ((semiSimplicialModuleChainMap (Functor.whiskerRight
          (smashDeltaMap q k Y) stableRationalFree.{1})).f m (singularBasis m τ.down)) =
        ThomSpace.smashChains m (singularChainsEquiv P m (singularBasis m τ.down))
      have e : (semiSimplicialModuleChainMap (Functor.whiskerRight (smashDeltaMap q k Y)
          stableRationalFree.{1})).f m (singularBasis m τ.down) =
          singularBasis m (ThomSpace.smashSimplex τ.down) := Finsupp.mapDomain_single
      rw [e, singularChainsEquiv_basis, singularChainsEquiv_basis, ThomSpace.smashChains_generator]
    exact LinearMap.congr_fun h z
  let a₀ : (singularChains P).X (n+1) := (singularChainsEquiv P (n+1)).symm a
  let w₀ : (singularChains X).X (n+2) := (singularChainsEquiv X (n+2)).symm w
  have ha₀ : (singularChains P).d (n+1) n a₀ = 0 := by
    apply (singularChainsEquiv P n).injective
    rw [singularChainsEquiv_d, map_zero]
    change Chains.boundary ℚ n (singularChainsEquiv P (n+1)
      ((singularChainsEquiv P (n+1)).symm a)) = 0
    rw [LinearEquiv.apply_symm_apply, ha]
  refine ⟨(eP (n+1) d hn).inv a₀, ?_, (eX (n+2) (d+1) hn2).inv w₀, ?_⟩
  · refine (dX (Z:=P) n d (d-1) hn hn0 a₀).trans ?_
    rw [ha₀, map_zero]
  · have hf : (shiftedSetChainMap (smashDeltaMap q k Y) (k:ℤ)).f d ((eP (n+1) d hn).inv a₀) =
        (eX (n+1) d hn).inv ((semiSimplicialModuleChainMap (Functor.whiskerRight
          (smashDeltaMap q k Y) stableRationalFree.{1})).f (n+1) a₀) := by
      have e : (shiftedSetChainMap (smashDeltaMap q k Y) (k:ℤ)).f d =
          (eP (n+1) d hn).hom ≫ (semiSimplicialModuleChainMap (Functor.whiskerRight
            (smashDeltaMap q k Y) stableRationalFree.{1})).f (n+1) ≫ (eX (n+1) d hn).inv :=
        extendMap_f _ _ hn
      refine (ConcreteCategory.congr_hom e _).trans ?_
      change (eX (n+1) d hn).inv ((semiSimplicialModuleChainMap (Functor.whiskerRight
        (smashDeltaMap q k Y) stableRationalFree.{1})).f (n+1)
          ((eP (n+1) d hn).hom ((eP (n+1) d hn).inv a₀))) = _
      rw [hom_inv]
    have hw₀ : (singularChains X).d (n+2) (n+1) w₀ =
        (semiSimplicialModuleChainMap (Functor.whiskerRight (smashDeltaMap q k Y)
          stableRationalFree.{1})).f (n+1) a₀ - u₀ := by
      apply (singularChainsEquiv X (n+1)).injective
      rw [singularChainsEquiv_d, map_sub, hsm]
      change Chains.boundary ℚ (n+1) (singularChainsEquiv X (n+2)
          ((singularChainsEquiv X (n+2)).symm w)) =
        ThomSpace.smashChains (n+1) (singularChainsEquiv P (n+1)
          ((singularChainsEquiv P (n+1)).symm a)) - singularChainsEquiv X (n+1) u₀
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact hw
    refine (dX (Z:=X) (n+1) (d+1) d hn2 hn w₀).trans ?_
    rw [hw₀, map_sub, hf, inv_hom]

end Novikov
