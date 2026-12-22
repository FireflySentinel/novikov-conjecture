module

public import Novikov.StableSmoothing.Fibration
public import Novikov.TopologicalPontryagin
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter Topology

namespace Novikov.StableSmoothing

instance : HasColimitsOfShape ℕ GrpCat.{0} :=
  ⟨fun F => ⟨⟨_,GrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} F⟩⟩⟩

variable {Gs : ℕ → (SimplexCategoryᵒᵖ ⥤ GrpCat.{0})} (s : ∀ d, Gs d ⟶ Gs (d+1))

theorem injective_ofSequence_map (hs : ∀ d n, Function.Injective ((s d).app n).hom) {d e : ℕ}
    (h : d ⟶ e) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (((Functor.ofSequence s).map h).app n).hom := by
  have key (e : ℕ) (he : d ≤ e) :
      Function.Injective (((Functor.ofSequence s).map (homOfLE he)).app n).hom := by
    induction he with
    | refl =>
      have h0 : (Functor.ofSequence s).map (homOfLE (le_refl d)) = 𝟙 _ :=
        (Functor.ofSequence s).map_id d
      rw [h0]
      exact Function.injective_id
    | @step m hm ih =>
      have h1 : (Functor.ofSequence s).map (homOfLE (Nat.le_succ_of_le hm)) =
          (Functor.ofSequence s).map (homOfLE hm) ≫ (Functor.ofSequence s).map (homOfLE (Nat.le_succ m)) :=
        (Functor.ofSequence s).map_comp (homOfLE hm) (homOfLE (Nat.le_succ m))
      have h2 : Function.Injective
          (((Functor.ofSequence s).map (homOfLE (Nat.le_succ m))).app n).hom := by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact hs m n
      rw [h1]
      exact h2.comp ih
  exact key e h.le

def stableGroupEvaluation (n : SimplexCategoryᵒᵖ) :
    IsColimit ((((evaluation SimplexCategoryᵒᵖ GrpCat.{0}).obj n) ⋙ forget GrpCat.{0}).mapCocone
      (colimit.cocone (Functor.ofSequence s))) :=
  isColimitOfPreserves (((evaluation SimplexCategoryᵒᵖ GrpCat.{0}).obj n) ⋙ forget GrpCat.{0})
    (colimit.isColimit (Functor.ofSequence s))

theorem stableGroup_stage_surjective (n : SimplexCategoryᵒᵖ)
    (x : (colimit (Functor.ofSequence s)).obj n) :
    ∃ (d : ℕ) (y : (Gs d).obj n), ((colimit.ι (Functor.ofSequence s) d).app n).hom y = x :=
  Types.jointly_surjective_of_isColimit (stableGroupEvaluation s n) x

theorem stableGroup_stage_injective (hs : ∀ d n, Function.Injective ((s d).app n).hom)
    (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((colimit.ι (Functor.ofSequence s) d).app n).hom := by
  intro a b h
  obtain ⟨e,f,hfg⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (stableGroupEvaluation s n) (i := d) a b).mp h
  exact injective_ofSequence_map s hs f n hfg

def stableBarCocone :
    Cocone (Functor.ofSequence fun d => groupBarMap (s d)) :=
  Cocone.mk (groupBar (colimit (Functor.ofSequence s)))
    (NatTrans.ofSequence (fun d => groupBarMap (colimit.ι (Functor.ofSequence s) d)) fun d => by
      have h : s d ≫ colimit.ι (Functor.ofSequence s) (d+1) = colimit.ι (Functor.ofSequence s) d := by
        have h := colimit.w (Functor.ofSequence s) (homOfLE (Nat.le_succ d))
        rwa [Functor.ofSequence_map_homOfLE_succ] at h
      rw [Functor.ofSequence_map_homOfLE_succ]
      change groupBarMap (s d ≫ colimit.ι (Functor.ofSequence s) (d+1)) =
        groupBarMap (colimit.ι (Functor.ofSequence s) d) ≫ 𝟙 _
      rw [h]
      exact (Category.comp_id _).symm)

def stableBarComparison :
    colimit (Functor.ofSequence fun d => groupBarMap (s d)) ⟶ groupBar (colimit (Functor.ofSequence s)) :=
  colimit.desc _ (stableBarCocone s)

theorem stableBarComparison_stage (d : ℕ) :
    colimit.ι (Functor.ofSequence fun d => groupBarMap (s d)) d ≫ stableBarComparison s =
      groupBarMap (colimit.ι (Functor.ofSequence s) d) :=
  colimit.ι_desc (stableBarCocone s) d

theorem bijective_stableBarComparison (hs : ∀ d n, Function.Injective ((s d).app n).hom)
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((stableBarComparison s).app n) := by
  let K := Functor.ofSequence fun d => groupBarMap (s d)
  have hstage (x : (colimit K).obj n) :
      ∃ (d : ℕ) (a : (groupBar (Gs d)).obj n), (colimit.ι K d).app n a = x :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj n) (colimit.isColimit K)) x
  have hval (d : ℕ) (a : (groupBar (Gs d)).obj n) :
      (stableBarComparison s).app n ((colimit.ι K d).app n a) =
        (groupBarMap (colimit.ι (Functor.ofSequence s) d)).app n a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (stableBarComparison_stage s d) n) a
  have hpush {d e : ℕ} (h : d ⟶ e) (a : (groupBar (Gs d)).obj n) :
      (colimit.ι K e).app n ((K.map h).app n a) = (colimit.ι K d).app n a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w K h) n) a
  constructor
  · intro x y h
    obtain ⟨d,a,rfl⟩ := hstage x
    obtain ⟨e,b,rfl⟩ := hstage y
    have f : d ⟶ max d e := homOfLE (le_max_left _ _)
    have g : e ⟶ max d e := homOfLE (le_max_right _ _)
    rw [←hpush f a,←hpush g b] at h ⊢
    refine congrArg _ (groupBar_ext fun i j hij => ?_)
    have h' := (hval (max d e) _).symm.trans (h.trans (hval (max d e) _))
    have h'' : ((colimit.ι (Functor.ofSequence s) (max d e)).app n).hom
          (groupArrow ((K.map f).app n a) i j hij) =
        ((colimit.ι (Functor.ofSequence s) (max d e)).app n).hom
          (groupArrow ((K.map g).app n b) i j hij) :=
      congrArg (fun z => groupArrow z i j hij) h'
    exact stableGroup_stage_injective s hs (max d e) n h''
  · intro x
    choose d y hy using fun i => stableGroup_stage_surjective s n (groupArrow x 0 i (Fin.zero_le _))
    let D := Finset.univ.sup d
    have hD (i : Fin (n.unop.len+1)) : d i ≤ D := Finset.le_sup (Finset.mem_univ i)
    let z (i : Fin (n.unop.len+1)) : (Gs D).obj n :=
      (((Functor.ofSequence s).map (homOfLE (hD i))).app n).hom (y i)
    have hz (i : Fin (n.unop.len+1)) :
        ((colimit.ι (Functor.ofSequence s) D).app n).hom (z i) = groupArrow x 0 i (Fin.zero_le _) := by
      rw [←hy i]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.w (Functor.ofSequence s) (homOfLE (hD i))) n) (y i)
    refine ⟨(colimit.ι K D).app n (groupTuple z),(hval D _).trans (groupBar_ext fun i j hij => ?_)⟩
    change ((colimit.ι (Functor.ofSequence s) D).app n).hom (groupArrow (groupTuple z) i j hij) = _
    rw [groupArrow_tuple,map_mul,map_inv,hz,hz,
      groupArrow_comp x 0 i j (Fin.zero_le _) hij,mul_inv_cancel_right]

def germGroup (d : ℕ) : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (FiberGerm (SimplexWeight n.unop) (Fin d → ℝ))
  map f := GrpCat.ofHom (FiberGerm.changeBase (simplexWeightsMap f.unop))
  map_id n := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularFiberGerms (Fin d → ℝ)).map_id n))
  map_comp f g := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularFiberGerms (Fin d → ℝ)).map_comp f g))

def orthogonalGroupSimplicial (d : ℕ) : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (OrthogonalFiberHomeomorphism (SimplexWeight n.unop) d)
  map f := GrpCat.ofHom (OrthogonalFiberHomeomorphism.changeBase (simplexWeightsMap f.unop))
  map_id n := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrthogonalFiberHomeomorphisms d).map_id n))
  map_comp f g := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrthogonalFiberHomeomorphisms d).map_comp f g))

def germGroup_stabilize (d : ℕ) : germGroup d ⟶ germGroup (d+1) where
  app n := GrpCat.ofHom (FiberGerm.realStabilize (X := SimplexWeight n.unop) d)
  naturality _ _ f := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularFiberGerms_stabilize d).naturality f))

def orthogonalGroup_stabilize (d : ℕ) : orthogonalGroupSimplicial d ⟶ orthogonalGroupSimplicial (d+1) where
  app n := GrpCat.ofHom (OrthogonalFiberHomeomorphism.stabilize (X := SimplexWeight n.unop) d)
  naturality _ _ f := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrthogonalFiberHomeomorphisms_stabilize d).naturality f))

def orthogonalGroupToGerm (d : ℕ) : orthogonalGroupSimplicial d ⟶ germGroup d where
  app n := GrpCat.ofHom ((FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin d → ℝ)).comp
    (orthogonalFiberHomeomorphismGroup (SimplexWeight n.unop) d).subtype)
  naturality _ _ f := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularOrthogonalFiberHomeomorphisms_inclusion d ≫
      singularFiberHomeomorphisms_toGerms (Fin d → ℝ)).naturality f))

theorem injective_germGroup_stabilize (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((germGroup_stabilize d).app n).hom := by
  change Function.Injective (FiberGerm.realStabilize (X := SimplexWeight n.unop) d)
  intro a b h
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      have h' := (FiberGerm.mk_eq_iff _ _).mp h
      refine (FiberGerm.mk_eq_iff a b).mpr ?_
      let j : C(SimplexWeight n.unop × (Fin d → ℝ), SimplexWeight n.unop × (Fin (d+1) → ℝ)) :=
        ⟨fun z => (z.1,Fin.snoc z.2 0),by fun_prop⟩
      have hj : Filter.Tendsto j (zeroSectionNeighborhoods (SimplexWeight n.unop) (Fin d → ℝ))
          (zeroSectionNeighborhoods (SimplexWeight n.unop) (Fin (d+1) → ℝ)) := by
        refine j.continuous.tendsto_nhdsSet fun z hz => ?_
        refine ⟨Set.mem_univ _,?_⟩
        have h0 : z.2 = 0 := hz.2
        change (Fin.snoc z.2 0 : Fin (d+1) → ℝ) = 0
        rw [h0]
        funext i
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
      filter_upwards [hj.eventually h'] with z hz
      have h1 := FiberGermRepresentative.realStabilize_apply a (j z)
      have h2 := FiberGermRepresentative.realStabilize_apply b (j z)
      have h3 := h1.symm.trans (hz.trans h2)
      simp only [j,ContinuousMap.coe_mk,Fin.init_snoc,Fin.snoc_last] at h3
      have h4 := congrArg (fun w : SimplexWeight n.unop × (Fin (d+1) → ℝ) => (w.1,Fin.init w.2)) h3
      simp only [Fin.init_snoc] at h4
      exact h4

theorem injective_orthogonalGroup_stabilize (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((orthogonalGroup_stabilize d).app n).hom := by
  intro a b h
  let e := OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv (X := SimplexWeight n.unop) (d := d)
  change OrthogonalFiberHomeomorphism (SimplexWeight n.unop) d at a b
  change OrthogonalFiberHomeomorphism.stabilize d a = OrthogonalFiberHomeomorphism.stabilize d b at h
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  have h1 := congrArg (fun w : OrthogonalFiberHomeomorphism (SimplexWeight n.unop) (d+1) =>
    w.val.val (z.1,Fin.snoc z.2 0)) h
  change (FiberHomeomorphism.realFiberStabilization a.val) (z.1,Fin.snoc z.2 0) =
    (FiberHomeomorphism.realFiberStabilization b.val) (z.1,Fin.snoc z.2 0) at h1
  rw [FiberHomeomorphism.realFiberStabilization_apply,
    FiberHomeomorphism.realFiberStabilization_apply] at h1
  simp only [Fin.init_snoc,Fin.snoc_last,Prod.mk.eta] at h1
  have h2 := congrArg (fun w : SimplexWeight n.unop × (Fin (d+1) → ℝ) => (w.1,Fin.init w.2)) h1
  simp only [Fin.init_snoc,Prod.mk.eta] at h2
  exact h2

theorem injective_orthogonalGroupToGerm (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((orthogonalGroupToGerm d).app n).hom := by
  intro a b h
  change OrthogonalFiberHomeomorphism (SimplexWeight n.unop) d at a b
  have h1 := (FiberGerm.mk_eq_iff _ _).mp h
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  rintro ⟨x,v⟩
  have h2 : ∀ᶠ z in 𝓝 (x,(0 : Fin d → ℝ)), a.val.val z = b.val.val z :=
    h1.filter_mono (nhds_le_nhdsSet ⟨Set.mem_univ x,rfl⟩)
  have hc : Continuous fun t : ℝ => (x,t • v) := by fun_prop
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, a.val.val (x,t • v) = b.val.val (x,t • v) :=
    (hc.tendsto' 0 (x,0) (by rw [zero_smul])).eventually h2
  obtain ⟨t,ht,ht0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0}ᶜ : Set ℝ))).exists
  have hlin (c : OrthogonalFiberHomeomorphism (SimplexWeight n.unop) d) :
      c.val.val (x,t • v) = (x,t • (c.val.val (x,v)).2) := by
    refine Prod.ext (FiberHomeomorphism.fst_apply c.val _) ?_
    exact (OrthogonalFiberHomeomorphism.fiberLinearEquiv c x).map_smul t v
  rw [hlin,hlin] at ht
  have h4 : (a.val.val (x,v)).2 = (b.val.val (x,v)).2 :=
    smul_right_injective (Fin d → ℝ) (show t ≠ 0 from ht0) (congrArg Prod.snd ht)
  exact Prod.ext ((FiberHomeomorphism.fst_apply a.val _).trans
    (FiberHomeomorphism.fst_apply b.val _).symm) h4

def germGroupStable : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} :=
  colimit (Functor.ofSequence germGroup_stabilize)

def orthogonalGroupStable : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} :=
  colimit (Functor.ofSequence orthogonalGroup_stabilize)

theorem orthogonalGroupToGerm_stabilize (d : ℕ) :
    orthogonalGroup_stabilize d ≫ orthogonalGroupToGerm (d+1) =
      orthogonalGroupToGerm d ≫ germGroup_stabilize d := by
  apply NatTrans.ext
  funext n
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro a
  exact (FiberGerm.realStabilize_fromFiberHomeomorphism (X := SimplexWeight n.unop) d
    |> fun h => (DFunLike.congr_fun h (Subtype.val (show OrthogonalFiberHomeomorphism
      (SimplexWeight n.unop) d from a))).symm)

def orthogonalGroupToGermStable : orthogonalGroupStable ⟶ germGroupStable :=
  colimMap (NatTrans.ofSequence (F := Functor.ofSequence orthogonalGroup_stabilize)
    (G := Functor.ofSequence germGroup_stabilize) orthogonalGroupToGerm fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
    exact orthogonalGroupToGerm_stabilize d)

theorem orthogonalGroupToGermStable_stage (d : ℕ) :
    colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d ≫ orthogonalGroupToGermStable =
      orthogonalGroupToGerm d ≫ colimit.ι (Functor.ofSequence germGroup_stabilize) d :=
  ι_colimMap _ d

theorem injective_orthogonalGroupToGermStable (n : SimplexCategoryᵒᵖ) :
    Function.Injective (orthogonalGroupToGermStable.app n).hom := by
  intro a b h
  obtain ⟨d,a,rfl⟩ := stableGroup_stage_surjective orthogonalGroup_stabilize n a
  obtain ⟨e,b,rfl⟩ := stableGroup_stage_surjective orthogonalGroup_stabilize n b
  have push {c : ℕ} (x : (orthogonalGroupSimplicial c).obj n) {D : ℕ} (f : c ⟶ D) :
      ((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) D).app n).hom
          ((((Functor.ofSequence orthogonalGroup_stabilize).map f).app n).hom x) =
        ((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) c).app n).hom x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.w (Functor.ofSequence orthogonalGroup_stabilize) f) n) x
  have f : d ⟶ max d e := homOfLE (le_max_left _ _)
  have g : e ⟶ max d e := homOfLE (le_max_right _ _)
  rw [←push a f,←push b g] at h ⊢
  have stage (x : (orthogonalGroupSimplicial (max d e)).obj n) :
      (orthogonalGroupToGermStable.app n).hom
          (((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) (max d e)).app n).hom x) =
        ((colimit.ι (Functor.ofSequence germGroup_stabilize) (max d e)).app n).hom
          (((orthogonalGroupToGerm (max d e)).app n).hom x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (orthogonalGroupToGermStable_stage (max d e)) n) x
  exact congrArg _ (injective_orthogonalGroupToGerm _ n
    (stableGroup_stage_injective germGroup_stabilize injective_germGroup_stabilize _ n
      ((stage _).symm.trans (h.trans (stage _)))))

end Novikov.StableSmoothing
