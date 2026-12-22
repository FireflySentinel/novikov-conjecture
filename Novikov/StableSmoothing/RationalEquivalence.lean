module

public import Novikov.PontryaginTorusComparison
public import Novikov.SimplicialCohomologyNaturality
public import Novikov.StableSmoothing.CosetHomotopy
public import Novikov.SerreClass.CosetAcyclic
public import Novikov.StableSmoothing.StableGroups
public import Novikov.StableSmoothing.TopModO

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace Novikov.StableSmoothing

open Novikov.PontryaginDef

def germStage (d : ℕ) (n : SimplexCategory) :
    FiberGerm (SimplexWeight n) (Fin d → ℝ) →* germGroupStable.obj (op n) :=
  ((colimit.ι (Functor.ofSequence germGroup_stabilize) d).app (op n)).hom

def orthogonalStage (d : ℕ) (n : SimplexCategory) :
    OrthogonalFiberHomeomorphism (SimplexWeight n) d →* orthogonalGroupStable.obj (op n) :=
  ((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d).app (op n)).hom

theorem germStage_restrict {d m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌)
    (g : FiberGerm (SimplexWeight ⦋k⦌) (Fin d → ℝ)) :
    (germGroupStable.map f.op).hom (germStage d ⦋k⦌ g) = germStage d ⦋m⦌ (germRestrict f g) :=
  (ConcreteCategory.congr_hom
    ((colimit.ι (Functor.ofSequence germGroup_stabilize) d).naturality f.op) g).symm

theorem orthogonalGroupToGermStable_orthogonalStage (d : ℕ) (n : SimplexCategory)
    (h : OrthogonalFiberHomeomorphism (SimplexWeight n) d) :
    (orthogonalGroupToGermStable.app (op n)).hom (orthogonalStage d n h) =
      germStage d n (((orthogonalGroupToGerm d).app (op n)).hom h) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (orthogonalGroupToGermStable_stage d) (op n)) h

theorem germStage_mem_range {d : ℕ} {n : SimplexCategory} {g : FiberGerm (SimplexWeight n) (Fin d → ℝ)}
    (hg : g ∈ orthogonalGerms d n) :
    germStage d n g ∈ (orthogonalGroupToGermStable.app (op n)).hom.range := by
  obtain ⟨h,rfl⟩ := hg
  exact ⟨orthogonalStage d n h,orthogonalGroupToGermStable_orthogonalStage d n h⟩

def stableSphere {d k : ℕ} (x : TopModOSphere d k) : CosetSphere orthogonalGroupToGermStable k :=
  ⟨germStage d ⦋k⦌ x.val,fun m f hm => by
    rw [germStage_restrict]
    exact germStage_mem_range (x.property m f hm)⟩

theorem stableSphere_homotopic {d k : ℕ} {x y : TopModOSphere d k} (h : TopModOHomotopic x y) :
    CosetHomotopic orthogonalGroupToGermStable (stableSphere x) (stableSphere y) := by
  obtain ⟨w,hw,hx,hy⟩ := h
  refine ⟨germStage d ⦋k+1⦌ w,fun i hi => ?_,?_,?_⟩
  · rw [germStage_restrict]
    exact germStage_mem_range (hw i hi)
  · change (germStage d ⦋k⦌ x.val)⁻¹ * _ ∈ _
    rw [germStage_restrict,←map_inv,←map_mul]
    exact germStage_mem_range hx
  · change (germStage d ⦋k⦌ y.val)⁻¹ * _ ∈ _
    rw [germStage_restrict,←map_inv,←map_mul]
    exact germStage_mem_range hy

theorem germStage_stabilize (d : ℕ) (n : SimplexCategory) (g : FiberGerm (SimplexWeight n) (Fin d → ℝ)) :
    germStage (d+1) n (FiberGerm.realStabilize d g) = germStage d n g := by
  have h := colimit.w (Functor.ofSequence germGroup_stabilize) (homOfLE (Nat.le_succ d))
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) g

def topModOToCoset (k : ℕ) :
    TopModOHomotopyGroup k → CosetHomotopyGroup orthogonalGroupToGermStable k :=
  Quot.lift (fun a => Quot.mk _ (stableSphere a.2)) (by
    rintro ⟨d,x⟩ ⟨e,y⟩ (⟨h,hxy⟩ | ⟨h,hxy⟩)
    · dsimp only at h hxy
      subst h
      exact Quot.sound (stableSphere_homotopic hxy)
    · dsimp only at h hxy
      subst h
      refine congrArg (Quot.mk _) (Subtype.ext ?_)
      change germStage d ⦋k⦌ x.val = germStage (d+1) ⦋k⦌ y.val
      rw [show y.val = FiberGerm.realStabilize d x.val from hxy,germStage_stabilize])

theorem surjective_topModOToCoset (k : ℕ) : Function.Surjective (topModOToCoset k) := by
  intro z
  obtain ⟨y,rfl⟩ := Quot.mk_surjective z
  obtain ⟨d,g,hg⟩ := stableGroup_stage_surjective germGroup_stabilize (op ⦋k⦌) y.val
  have (m : ℕ) : Finite (⦋m⦌ ⟶ ⦋k⦌) :=
    Finite.of_injective (fun f => (f.toOrderHom : Fin (m+1) → Fin (k+1))) fun a b h =>
      SimplexCategory.Hom.ext _ _ (DFunLike.coe_injective h)
  have hface (p : Σ m : Fin k, (⦋m.val⦌ ⟶ ⦋k⦌)) :
      ∃ (e : ℕ) (h : OrthogonalFiberHomeomorphism (SimplexWeight ⦋p.1.val⦌) e),
        (orthogonalGroupToGermStable.app (op ⦋p.1.val⦌)).hom (orthogonalStage e ⦋p.1.val⦌ h) =
          (germGroupStable.map p.2.op).hom y.val := by
    obtain ⟨a,ha⟩ := y.property p.1.val p.2 p.1.isLt
    obtain ⟨e,h,rfl⟩ := stableGroup_stage_surjective orthogonalGroup_stabilize (op ⦋p.1.val⦌) a
    exact ⟨e,h,ha⟩
  choose e h he using hface
  have := Fintype.ofFinite (Σ m : Fin k, (⦋m.val⦌ ⟶ ⦋k⦌))
  let D := max d (Finset.univ.sup e)
  have hdD : d ≤ D := le_max_left _ _
  have heD (p : Σ m : Fin k, (⦋m.val⦌ ⟶ ⦋k⦌)) : e p ≤ D :=
    (Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _)
  let g' : FiberGerm (SimplexWeight ⦋k⦌) (Fin D → ℝ) :=
    (((Functor.ofSequence germGroup_stabilize).map (homOfLE hdD)).app (op ⦋k⦌)).hom g
  have hg' : germStage D ⦋k⦌ g' = y.val :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.w (Functor.ofSequence germGroup_stabilize) (homOfLE hdD)) (op ⦋k⦌)) g).trans hg
  have hmem : ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k → germRestrict f g' ∈ orthogonalGerms D ⦋m⦌ := by
    intro m f hm
    let p : Σ m : Fin k, (⦋m.val⦌ ⟶ ⦋k⦌) := ⟨⟨m,hm⟩,f⟩
    let h' : OrthogonalFiberHomeomorphism (SimplexWeight ⦋m⦌) D :=
      (((Functor.ofSequence orthogonalGroup_stabilize).map (homOfLE (heD p))).app (op ⦋m⦌)).hom (h p)
    have hh' : orthogonalStage D ⦋m⦌ h' = orthogonalStage (e p) ⦋m⦌ (h p) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (colimit.w (Functor.ofSequence orthogonalGroup_stabilize) (homOfLE (heD p))) (op ⦋m⦌)) (h p)
    refine ⟨h',stableGroup_stage_injective germGroup_stabilize injective_germGroup_stabilize D (op ⦋m⦌) ?_⟩
    change germStage D ⦋m⦌ (((orthogonalGroupToGerm D).app (op ⦋m⦌)).hom h') =
      germStage D ⦋m⦌ (germRestrict f g')
    rw [←orthogonalGroupToGermStable_orthogonalStage,hh',←germStage_restrict,hg']
    exact he p
  exact ⟨Quot.mk _ ⟨D,⟨g',hmem⟩⟩,congrArg (Quot.mk _) (Subtype.ext hg')⟩

theorem rationallyAcyclic_stableCoset :
    RationallyAcyclic (cosetSpace orthogonalGroupToGermStable) := by
  refine rationallyAcyclic_cosetSpace_of_finite_homotopy _ (fun k => ?_) ?_
  · have := finite_topModOHomotopyGroup k
    exact Finite.of_surjective _ (surjective_topModOToCoset k)
  · have := subsingleton_topModOHomotopyGroup_zero
    exact (surjective_topModOToCoset 0).subsingleton

def orthogonalToGerm : stableOrthogonalBundleClassifyingSimplicialSet ⟶
    stableGermClassifyingSimplicialSet :=
  stableOrthogonalToTopologicalBundleClassifyingSimplicial ≫ stableTopologicalToGermClassifying

def orthogonalComparison :
    stableOrthogonalBundleClassifyingSimplicialSet ⟶ groupBar orthogonalGroupStable :=
  stableBarComparison orthogonalGroup_stabilize

def germComparison : stableGermClassifyingSimplicialSet ⟶ groupBar germGroupStable :=
  stableBarComparison germGroup_stabilize

theorem orthogonalComparison_stage (d : ℕ) :
    colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) d ≫ orthogonalComparison =
      groupBarMap (colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d) :=
  stableBarComparison_stage orthogonalGroup_stabilize d

theorem germComparison_stage (d : ℕ) :
    germClassifying_toStable d ≫ germComparison =
      groupBarMap (colimit.ι (Functor.ofSequence germGroup_stabilize) d) :=
  stableBarComparison_stage germGroup_stabilize d

theorem orthogonalToGerm_stage (d : ℕ) :
    colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) d ≫ orthogonalToGerm =
      (orthogonalToTopologicalBundleClassifying d ≫ topologicalToGermClassifying d) ≫
        germClassifying_toStable d := by
  let O := Functor.ofSequence orthogonalBundleClassifying_stabilize
  let T := Functor.ofSequence topologicalBundleClassifying_stabilize
  let G := Functor.ofSequence germClassifying_stabilize
  let u : O ⟶ T := NatTrans.ofSequence (F:=O) (G:=T) orthogonalToTopologicalBundleClassifying fun j => by
    dsimp only [O,T]
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
    exact orthogonalToTopologicalBundleClassifying_stabilize j
  let v : T ⟶ G := NatTrans.ofSequence (F:=T) (G:=G) topologicalToGermClassifying fun j => by
    dsimp only [T,G]
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
    exact topologicalToGermClassifying_stabilize j
  change colimit.ι O d ≫ colimMap u ≫ colimMap v =
    (u.app d ≫ v.app d) ≫ colimit.ι G d
  rw [ι_colimMap_assoc,ι_colimMap,Category.assoc]

theorem orthogonalComparison_square :
    orthogonalComparison ≫ groupBarMap orthogonalGroupToGermStable =
      orthogonalToGerm ≫ germComparison := by
  refine colimit.hom_ext (F := Functor.ofSequence orthogonalBundleClassifying_stabilize) fun d => ?_
  have h₁ : groupBarMap (colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d) ≫
        groupBarMap orthogonalGroupToGermStable =
      groupBarMap (orthogonalGroupToGerm d) ≫
        groupBarMap (colimit.ι (Functor.ofSequence germGroup_stabilize) d) :=
    congrArg groupBarMap (orthogonalGroupToGermStable_stage d)
  have h₂ : (colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) d ≫ orthogonalToGerm) ≫
        germComparison =
      groupBarMap (orthogonalGroupToGerm d) ≫ germClassifying_toStable d ≫ germComparison :=
    (congrArg (fun f => f ≫ germComparison) (orthogonalToGerm_stage d)).trans (Category.assoc _ _ _)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ groupBarMap orthogonalGroupToGermStable) (orthogonalComparison_stage d)).trans
      (h₁.trans ((congrArg (fun f => groupBarMap (orthogonalGroupToGerm d) ≫ f)
        (germComparison_stage d).symm).trans (h₂.symm.trans (Category.assoc _ _ _)))))

theorem bijective_freeHomologyMap_of_bijective {K L : SSet.{0}} (φ : K ⟶ L)
    (h : ∀ n, Function.Bijective (φ.app n)) (k : ℕ) : Function.Bijective (freeHomologyMap φ k) := by
  have : ∀ n, IsIso (φ.app n) := fun n => (isIso_iff_bijective _).mpr (h n)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  refine Function.bijective_iff_has_inverse.mpr ⟨freeHomologyMap (inv φ) k,fun x => ?_,fun x => ?_⟩
  · rw [←freeHomologyMap_comp_apply,IsIso.hom_inv_id,freeHomologyMap_id_apply]
  · rw [←freeHomologyMap_comp_apply,IsIso.inv_hom_id,freeHomologyMap_id_apply]

theorem bijective_freeHomologyMap_orthogonalToGerm (n : ℕ) :
    Function.Bijective (freeHomologyMap orthogonalToGerm n) := by
  have hO : Function.Bijective (freeHomologyMap orthogonalComparison n) :=
    bijective_freeHomologyMap_of_bijective _
      (bijective_stableBarComparison orthogonalGroup_stabilize injective_orthogonalGroup_stabilize) n
  have hG : Function.Bijective (freeHomologyMap germComparison n) :=
    bijective_freeHomologyMap_of_bijective _
      (bijective_stableBarComparison germGroup_stabilize injective_germGroup_stabilize) n
  have h := bijective_groupBarMap orthogonalGroupToGermStable injective_orthogonalGroupToGermStable
    rationallyAcyclic_stableCoset n
  have hs : freeHomologyMap germComparison n ∘ freeHomologyMap orthogonalToGerm n =
      freeHomologyMap (groupBarMap orthogonalGroupToGermStable) n ∘
        freeHomologyMap orthogonalComparison n := by
    funext x
    change freeHomologyMap germComparison n (freeHomologyMap orthogonalToGerm n x) =
      freeHomologyMap (groupBarMap orthogonalGroupToGermStable) n
        (freeHomologyMap orthogonalComparison n x)
    rw [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,orthogonalComparison_square]
  exact (Function.Bijective.of_comp_iff' hG _).mp (hs ▸ h.comp hO)

theorem bijective_simplicialClassPullback_orthogonalToGerm (n : ℕ) :
    Function.Bijective (simplicialClassPullback orthogonalToGerm n) := by
  let e := LinearEquiv.ofBijective _ (bijective_freeHomologyMap_orthogonalToGerm n)
  have h : simplicialClassPullback orthogonalToGerm n = e.dualMap := by
    funext a
    apply LinearMap.ext
    intro z
    exact simplicialClassPullback_apply_homology _ _ _ _
  rw [h]
  exact e.dualMap.bijective

end Novikov.StableSmoothing
