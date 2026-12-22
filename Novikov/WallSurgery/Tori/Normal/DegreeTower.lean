module

public import Novikov.WallSurgery.Tori.Normal.Hopf

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold

def properLift {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space A] [T2Space X] [LocallyCompactSpace X] (g : C(A × X, Y))
    (hg : ∀ L : Set Y, IsCompact L → IsCompact (g ⁻¹' L)) : C(A × OnePoint X, OnePoint Y) :=
  ⟨fun z => OnePoint.rec OnePoint.infty (fun x => (g (z.1, x) : OnePoint Y)) z.2, by
    have hi : IsOpenEmbedding (Prod.map (id : A → A) ((↑) : X → OnePoint X)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine continuous_def.2 fun O hO => ?_
    by_cases hinf : OnePoint.infty ∈ O
    · obtain ⟨-, hC⟩ := (OnePoint.isOpen_iff_of_mem hinf).1 hO
      refine isClosed_compl_iff.1 ?_
      have e : ((fun z : A × OnePoint X =>
            OnePoint.rec OnePoint.infty (fun x => (g (z.1, x) : OnePoint Y)) z.2) ⁻¹' O)ᶜ =
          Prod.map id (↑) '' (g ⁻¹' (((↑) : Y → OnePoint Y) ⁻¹' O)ᶜ) := by
        ext ⟨a, x⟩
        induction x using OnePoint.rec with
        | infty =>
          refine iff_of_false (fun h => h hinf) fun ⟨b, _, hb⟩ => ?_
          exact OnePoint.coe_ne_infty b.2 (congrArg Prod.snd hb)
        | coe x =>
          refine ⟨fun h => ⟨(a, x), h, rfl⟩, fun ⟨b, hb, hbx⟩ => ?_⟩
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hbx
          obtain rfl : b = (a, x) := Prod.ext h₁ (OnePoint.coe_injective h₂)
          exact hb
      rw [e]
      exact ((hg _ hC).image hi.continuous).isClosed
    · have e : (fun z : A × OnePoint X =>
            OnePoint.rec OnePoint.infty (fun x => (g (z.1, x) : OnePoint Y)) z.2) ⁻¹' O =
          Prod.map id (↑) '' (g ⁻¹' (((↑) : Y → OnePoint Y) ⁻¹' O)) := by
        ext ⟨a, x⟩
        induction x using OnePoint.rec with
        | infty =>
          refine iff_of_false hinf fun ⟨b, _, hb⟩ => ?_
          exact OnePoint.coe_ne_infty b.2 (congrArg Prod.snd hb)
        | coe x =>
          refine ⟨fun h => ⟨(a, x), h, rfl⟩, fun ⟨b, hb, hbx⟩ => ?_⟩
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hbx
          obtain rfl : b = (a, x) := Prod.ext h₁ (OnePoint.coe_injective h₂)
          exact hb
      rw [e]
      exact hi.isOpenMap _ (g.continuous.isOpen_preimage _ (hO.preimage OnePoint.continuous_coe))⟩

def fibreLift {A B B' F : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace F] [T2Space A] [CompactSpace A] [T2Space B] [CompactSpace B] [T2Space B']
    [T2Space F] [LocallyCompactSpace F] (H : C(A × B, B')) :
    C(A × OnePoint (B × F), OnePoint (B' × F)) :=
  properLift ⟨fun z => (H (z.1, z.2.1), z.2.2),
    (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩ fun L hL => by
    refine ((isCompact_univ.prod (isCompact_univ.prod (hL.image continuous_snd))).of_isClosed_subset
      (hL.isClosed.preimage ?_) fun z hz => ?_)
    · exact (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    · exact ⟨mem_univ _, mem_univ _, _, hz, rfl⟩

def splitCoords (K : ℕ) : (m : ℕ) → (Fin (K + m) → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin K → ℝ)
  | 0 =>
    { toFun := fun v => (0, v)
      invFun := fun p => p.2
      map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }
  | m + 1 =>
    (Fin.consLinearEquiv ℝ (fun _ : Fin (K + m + 1) => ℝ)).symm.trans
      (((LinearEquiv.refl ℝ ℝ).prodCongr (splitCoords K m)).trans
        ((LinearEquiv.prodAssoc ℝ ℝ (Fin m → ℝ) (Fin K → ℝ)).symm.trans
          ((Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) => ℝ)).prodCongr (LinearEquiv.refl ℝ _))))

def splitHomeo (K m : ℕ) : (Fin (K + m) → ℝ) ≃L[ℝ] (Fin m → ℝ) × (Fin K → ℝ) :=
  (splitCoords K m).toContinuousLinearEquiv

section Tower

variable (K : ℕ)

abbrev Tower (m : ℕ) := (Fin m → ℝ) × FibreSphere K

def farSet (m : ℕ) : Set (Tower K m) := {p | p.1 ≠ 0 ∨ p.2 = OnePoint.infty}

def originCompl (m : ℕ) : Set (Tower K m) :=
  {(0, ((0 : Fibre K) : FibreSphere K))}ᶜ

theorem farSet_subset (m : ℕ) : MapsTo (ContinuousMap.id (Tower K m)) (farSet K m)
    (originCompl K m) := fun p hp h => by
  obtain rfl : p = (0, ((0 : Fibre K) : FibreSphere K)) := h
  rcases hp with hp | hp
  · exact hp rfl
  · exact OnePoint.coe_ne_infty _ hp

def levelMap (m : ℕ) (s : ℝ) : C(Tower K m, Tower K (m + 1)) :=
  ⟨fun p => (modelLevel m s p.1, p.2),
    ((modelLevel m s).continuous.comp continuous_fst).prodMk continuous_snd⟩

def towerHomotopy (m : ℕ) :
    ContinuousMap.Homotopy (levelMap K m (-(1 / 4))) (levelMap K m (1 / 4)) where
  toFun z := (modelHomotopy m (z.1, z.2.1), z.2.2)
  continuous_toFun :=
    ((modelHomotopy m).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
  map_zero_left p := Prod.ext ((modelHomotopy m).apply_zero p.1) rfl
  map_one_left p := Prod.ext ((modelHomotopy m).apply_one p.1) rfl

def farHomotopy (m : ℕ) : PairHomotopy (farSet K m) (farSet K (m + 1)) where
  start := levelMap K m (-(1 / 4))
  finish := levelMap K m (1 / 4)
  homotopy := towerHomotopy K m
  start_mem p := Or.inl (modelLevel_ne_zero m (by norm_num) p.1)
  finish_mem p := Or.inl (modelLevel_ne_zero m (by norm_num) p.1)
  mem t p hp := hp.imp (fun h => modelHomotopy_ne_zero m t p.1 h) id

def originHomotopy (m : ℕ) : PairHomotopy (originCompl K m) (originCompl K (m + 1)) where
  start := levelMap K m (-(1 / 4))
  finish := levelMap K m (1 / 4)
  homotopy := towerHomotopy K m
  start_mem p h := modelLevel_ne_zero m (by norm_num) p.1 (congrArg Prod.fst h)
  finish_mem p h := modelLevel_ne_zero m (by norm_num) p.1 (congrArg Prod.fst h)
  mem t p hp h := by
    have h' : towerHomotopy K m (t, p) = (0, ((0 : Fibre K) : FibreSphere K)) := h
    have h₁ := congrArg Prod.fst h'
    have h₂ := congrArg Prod.snd h'
    refine hp (Prod.ext ?_ h₂)
    by_contra hu
    exact modelHomotopy_ne_zero m t p.1 hu h₁

def modelPairHomotopy (m : ℕ) :
    PairHomotopy ({0}ᶜ : Set (Fin m → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ)) where
  start := modelLevel m (-(1 / 4))
  finish := modelLevel m (1 / 4)
  homotopy := modelHomotopy m
  start_mem := modelLevel_ne_zero m (by norm_num)
  finish_mem := modelLevel_ne_zero m (by norm_num)
  mem := modelHomotopy_ne_zero m

def baseLevel : C(FibreSphere K, Tower K 0) :=
  ⟨fun y => (0, y), continuous_const.prodMk continuous_id⟩

theorem mapsTo_baseLevel : MapsTo (baseLevel K) {OnePoint.infty} (farSet K 0) :=
  fun _ hy => Or.inr hy

def towerClass : (m : ℕ) → Relative.Homology ℤ (farSet K m) (K + m)
  | 0 => relMap (baseLevel K) (mapsTo_baseLevel K) K (sphereClass K)
  | m + 1 => (farHomotopy K m).cross (K + m) (towerClass m)

def modelTower : (m : ℕ) → Relative.Homology ℤ ({0}ᶜ : Set (Fin (K + m) → ℝ)) (K + m)
  | 0 => localStandardClass K
  | m + 1 => (modelPairHomotopy (K + m)).cross (K + m) (modelTower m)

theorem exists_modelTower (m : ℕ) :
    ∃ ε : ℤ, IsUnit ε ∧ modelTower K m = ε • localStandardClass (K + m) := by
  induction m with
  | zero => exact ⟨1, isUnit_one, (one_smul ℤ _).symm⟩
  | succ m ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨ε * collarSign (K + m), hε.mul (isUnit_collarSign _), ?_⟩
    have hm : (modelPairHomotopy (K + m)).cross (K + m) (localStandardClass (K + m)) =
        modelClass (K + m) := by
      conv_lhs => rw [← modelChain_class (K + m)]
      exact (modelPairHomotopy (K + m)).cross_relClass (K + m) (modelChain (K + m))
        (modelChain_cycle (K + m))
    change (modelPairHomotopy (K + m)).cross (K + m) (modelTower K m) = _
    rw [h, PairHomotopy.cross_zsmul, hm, modelClass_eq, smul_smul]
    rfl

def modelEmbedding (m : ℕ) : C(Fin (K + m) → ℝ, Tower K m) :=
  ⟨fun v => ((splitHomeo K m v).1, coordinateSphere K (splitHomeo K m v).2),
    (continuous_fst.comp (splitHomeo K m).continuous).prodMk
      ((coordinateSphere K).continuous.comp (continuous_snd.comp (splitHomeo K m).continuous))⟩

theorem isOpenEmbedding_modelEmbedding (m : ℕ) : IsOpenEmbedding (modelEmbedding K m) :=
  (IsOpenEmbedding.id.prodMap (isOpenEmbedding_coordinateSphere K)).comp
    (splitHomeo K m).toHomeomorph.isOpenEmbedding

theorem preimage_modelEmbedding (m : ℕ) :
    modelEmbedding K m ⁻¹' originCompl K m = {0}ᶜ := by
  ext v
  have h0 : modelEmbedding K m 0 = (0, ((0 : Fibre K) : FibreSphere K)) := by
    refine Prod.ext ?_ ?_
    · change (splitHomeo K m 0).1 = 0
      rw [map_zero]
      rfl
    · change ((toFibre K (splitHomeo K m 0).2 : Fibre K) : FibreSphere K) = _
      rw [map_zero, Prod.snd_zero, map_zero]
  change modelEmbedding K m v ≠ (0, ((0 : Fibre K) : FibreSphere K)) ↔ v ≠ 0
  rw [← h0]
  exact (isOpenEmbedding_modelEmbedding K m).injective.ne_iff

theorem mapsTo_modelEmbedding (m : ℕ) :
    MapsTo (modelEmbedding K m) {0}ᶜ (originCompl K m) :=
  (preimage_modelEmbedding K m).symm.subset

theorem relMap_towerClass (m : ℕ) :
    relMap (ContinuousMap.id (Tower K m)) (farSet_subset K m) (K + m) (towerClass K m) =
      relMap (modelEmbedding K m) (mapsTo_modelEmbedding K m) (K + m) (modelTower K m) := by
  induction m with
  | zero =>
    have h : MapsTo (baseLevel K) {((0 : Fibre K) : FibreSphere K)}ᶜ (originCompl K 0) :=
      fun y hy h => hy (congrArg Prod.snd h)
    have e : (baseLevel K).comp (coordinateSphere K) = modelEmbedding K 0 := rfl
    change relMap _ _ K (relMap (baseLevel K) _ K (sphereClass K)) =
      relMap (modelEmbedding K 0) _ K (localStandardClass K)
    have hc : relMap (ContinuousMap.id (Tower K 0)) (farSet_subset K 0) K
          (relMap (baseLevel K) (mapsTo_baseLevel K) K (sphereClass K)) =
        relMap (baseLevel K) h K (relMap (ContinuousMap.id (FibreSphere K)) (mapsTo_infty_zero K) K
          (sphereClass K)) := by
      rw [relMap_comp, relMap_comp]
      rfl
    rw [hc, res_sphereClass, relMap_comp]
    exact relMap_congr e _ _ _ _
  | succ m ih =>
    change relMap _ _ (K + m + 1) ((farHomotopy K m).cross (K + m) (towerClass K m)) =
      relMap (modelEmbedding K (m + 1)) _ (K + m + 1)
        ((modelPairHomotopy (K + m)).cross (K + m) (modelTower K m))
    rw [(farHomotopy K m).relMap_cross (originHomotopy K m) (ContinuousMap.id _)
        (farSet_subset K m) (ContinuousMap.id _) (farSet_subset K (m + 1)) (fun _ _ => rfl),
      (modelPairHomotopy (K + m)).relMap_cross (originHomotopy K m) (modelEmbedding K m)
        (mapsTo_modelEmbedding K m) (modelEmbedding K (m + 1)) (mapsTo_modelEmbedding K (m + 1))
        (fun _ _ => rfl), ih]

def fibreMap (f : C(FibreSphere K, FibreSphere K)) (m : ℕ) : C(Tower K m, Tower K m) :=
  (ContinuousMap.id _).prodMap f

theorem mapsTo_fibreMap {f : C(FibreSphere K, FibreSphere K)} (hf : f OnePoint.infty = OnePoint.infty)
    (m : ℕ) : MapsTo (fibreMap K f m) (farSet K m) (farSet K m) := fun _ hp =>
  hp.imp id fun h => (congrArg f h).trans hf

theorem relMap_fibreMap {f : C(FibreSphere K, FibreSphere K)}
    (hf : f OnePoint.infty = OnePoint.infty)
    (hf' : MapsTo f {OnePoint.infty} {OnePoint.infty}) (d : ℤ)
    (hd : relMap f hf' K (sphereClass K) = d • sphereClass K) (m : ℕ) :
    relMap (fibreMap K f m) (mapsTo_fibreMap K hf m) (K + m) (towerClass K m) =
      d • towerClass K m := by
  induction m with
  | zero =>
    change relMap _ _ K (relMap (baseLevel K) _ K (sphereClass K)) =
      d • relMap (baseLevel K) _ K (sphereClass K)
    have hc : relMap (fibreMap K f 0) (mapsTo_fibreMap K hf 0) K
          (relMap (baseLevel K) (mapsTo_baseLevel K) K (sphereClass K)) =
        relMap (baseLevel K) (mapsTo_baseLevel K) K (relMap f hf' K (sphereClass K)) := by
      rw [relMap_comp, relMap_comp]
      rfl
    rw [hc, hd, map_zsmul]
  | succ m ih =>
    change relMap _ _ (K + m + 1) ((farHomotopy K m).cross (K + m) (towerClass K m)) =
      d • (farHomotopy K m).cross (K + m) (towerClass K m)
    rw [(farHomotopy K m).relMap_cross (farHomotopy K m) (fibreMap K f m)
      (mapsTo_fibreMap K hf m) (fibreMap K f (m + 1)) (mapsTo_fibreMap K hf (m + 1))
      (fun _ _ => rfl), ih, PairHomotopy.cross_zsmul]

end Tower

end Novikov.WallSurgery.Tori
