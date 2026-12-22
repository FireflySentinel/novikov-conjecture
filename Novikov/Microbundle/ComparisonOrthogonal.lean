module

public import Novikov.Microbundle.ComparisonOriented
public import Novikov.StableSmoothing.RationalEquivalence
public import Novikov.LocalReflection
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

@[expose] public section

noncomputable section

open Set Function Filter Topology CategoryTheory CategoryTheory.Limits Opposite Matrix
open scoped Simplicial

namespace Novikov

open Novikov.StableSmoothing Novikov.PontryaginDef

theorem dotProduct_reflectionEquiv (d : ℕ) (v w : Fin (d + 1) → ℝ) :
    reflectionEquiv d v ⬝ᵥ reflectionEquiv d w = v ⬝ᵥ w := by
  induction d with
  | zero =>
    change (-v) ⬝ᵥ (-w) = v ⬝ᵥ w
    rw [neg_dotProduct_neg]
  | succ d ih =>
    have h : ∀ u : Fin (d + 2) → ℝ,
        reflectionEquiv (d + 1) u = Fin.cons (u 0) (reflectionEquiv d (Fin.tail u)) := fun _ => rfl
    have hs : ∀ a b : Fin (d + 2) → ℝ, a ⬝ᵥ b = a 0 * b 0 + Fin.tail a ⬝ᵥ Fin.tail b :=
      fun a b => Fin.sum_univ_succ fun i => a i * b i
    rw [hs, hs v w, h, h]
    simp only [Fin.cons_zero, Fin.tail_cons, ih]

theorem localDegree_reflectionEquiv (d : ℕ) :
    localDegree ⟨reflectionEquiv d, (reflectionEquiv d).continuous⟩
      (mapsTo_punctured (reflectionEquiv d)) = -1 := by
  refine localDegree_eq_of_apply ?_
  rw [neg_smul, one_smul]
  exact relative_reflection d _

theorem localDegree_fiberAt_eq {d : ℕ} {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (e : FiberHomeomorphism X (Fin d → ℝ)) (x y : X) :
    localDegree ⟨fiberAt e x, (fiberAt e x).continuous⟩
        (mapsTo_compl_zero (fiberAt e x) (fiberAt_zero e x)) =
      localDegree ⟨fiberAt e y, (fiberAt e y).continuous⟩
        (mapsTo_compl_zero (fiberAt e y) (fiberAt_zero e y)) := by
  let γ := PathConnectedSpace.somePath x y
  have hc : Continuous fun p : unitInterval × (Fin d → ℝ) => (e.val (γ p.1, p.2)).2 :=
    continuous_snd.comp (e.val.continuous.comp ((γ.continuous.comp continuous_fst).prodMk
      continuous_snd))
  refine localDegree_eq_of_homotopy _ _
    { toFun := fun p => (e.val (γ p.1, p.2)).2
      continuous_toFun := hc
      map_zero_left := fun v => by
        change (e.val (γ 0, v)).2 = (e.val (x, v)).2
        rw [γ.source]
      map_one_left := fun v => by
        change (e.val (γ 1, v)).2 = (e.val (y, v)).2
        rw [γ.target] } fun t v hv => ?_
  exact mapsTo_compl_zero (fiberAt e (γ t)) (fiberAt_zero e (γ t)) hv

theorem preserves_or_preserves_comp_reflection {d : ℕ} {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (e r : FiberHomeomorphism X (Fin (d + 1) → ℝ))
    (hr : ∀ x v, (r.val (x, v)).2 = reflectionEquiv d v) :
    e ∈ orientationPreservingGroup X (d + 1) ∨ e * r ∈ orientationPreservingGroup X (d + 1) := by
  let x₀ : X := Classical.arbitrary X
  have hf : ∀ (f : FiberHomeomorphism X (Fin (d + 1) → ℝ)) (x : X),
      PunctureMap ⟨fiberAt f x, (fiberAt f x).continuous⟩ :=
    fun f x => mapsTo_compl_zero (fiberAt f x) (fiberAt_zero f x)
  have hpres : ∀ f : FiberHomeomorphism X (Fin (d + 1) → ℝ),
      localDegree _ (hf f x₀) = 1 → f ∈ orientationPreservingGroup X (d + 1) := by
    intro f h x
    refine preservesLocalOrientation_of_localDegree_eq_one _ _ _ (hf f x) (fun _ => rfl) ?_
    exact (localDegree_fiberAt_eq f x x₀).trans h
  have hinv : localDegree _ (hf e x₀) * localDegree _ (hf e⁻¹ x₀) = 1 := by
    rw [← localDegree_comp _ _ (hf e x₀) (hf e⁻¹ x₀),
      ← localDegree_id (d + 1)]
    refine localDegree_eq_of_eqOn_closedBall _ (punctureMap_id _) zero_lt_one fun v _ => ?_
    change fiberAt e x₀ (fiberAt e⁻¹ x₀ v) = v
    rw [← fiberAt_mul, mul_inv_cancel]
    rfl
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hinv with h | h
  · exact Or.inl (hpres e h)
  refine Or.inr (hpres (e * r) ?_)
  have hrd : localDegree _ (hf r x₀) = -1 := by
    rw [← localDegree_reflectionEquiv d]
    refine localDegree_eq_of_eqOn_closedBall _ (mapsTo_punctured (reflectionEquiv d)) zero_lt_one
      fun v _ => ?_
    exact hr x₀ v
  have hc : localDegree _ (hf (e * r) x₀) =
      localDegree _ (hf e x₀) * localDegree _ (hf r x₀) := by
    rw [← localDegree_comp _ _ (hf e x₀) (hf r x₀)]
    refine localDegree_eq_of_eqOn_closedBall _ ((hf e x₀).comp (hf r x₀)) zero_lt_one
      fun v _ => ?_
    exact fiberAt_mul e r x₀ v
  rw [hc, h, hrd]
  rfl

theorem exists_orthogonal_reflection (d : ℕ) (X : Type) [TopologicalSpace X] :
    ∃ r : OrthogonalFiberHomeomorphism X (d + 1), ∀ x v, (r.1.val (x, v)).2 = reflectionEquiv d v := by
  let h : (X × (Fin (d + 1) → ℝ)) ≃ₜ (X × (Fin (d + 1) → ℝ)) :=
    (Homeomorph.refl X).prodCongr (reflectionEquiv d).toHomeomorph
  have hm : h ∈ fiberHomeomorphismGroup X (Fin (d + 1) → ℝ) :=
    ⟨fun _ => rfl, fun x => Prod.ext rfl (map_zero (reflectionEquiv d))⟩
  exact ⟨⟨⟨h, hm⟩, fun _ u v => dotProduct_reflectionEquiv d u v⟩, fun _ _ => rfl⟩

def orientedOrthogonalSubgroup (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Subgroup ((orthogonalGroupSimplicial d).obj n) :=
  (orientationPreservingGroup (SimplexWeight n.unop) d).comap
    (orthogonalFiberHomeomorphismGroup (SimplexWeight n.unop) d).subtype

def orientedOrthogonalGroup (d : ℕ) : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (orientedOrthogonalSubgroup d n)
  map {n m} θ := GrpCat.ofHom ((((orthogonalGroupSimplicial d).map θ).hom.comp
    (orientedOrthogonalSubgroup d n).subtype).codRestrict (orientedOrthogonalSubgroup d m)
      fun g x => g.2 (simplexWeightsMap θ.unop x))
  map_id n := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom ((orthogonalGroupSimplicial d).map_id n) x.1))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom ((orthogonalGroupSimplicial d).map_comp f g) x.1))

def orientedOrthogonal_stabilize (d : ℕ) :
    orientedOrthogonalGroup d ⟶ orientedOrthogonalGroup (d + 1) where
  app n := GrpCat.ofHom ((((orthogonalGroup_stabilize d).app n).hom.comp
    (orientedOrthogonalSubgroup d n).subtype).codRestrict (orientedOrthogonalSubgroup (d + 1) n)
      fun g => (orientationPreservingStabilize (SimplexWeight n.unop) d ⟨g.1.1, g.2⟩).2)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun g =>
    Subtype.ext (ConcreteCategory.congr_hom ((orthogonalGroup_stabilize d).naturality f) g.1))

def orientedOrthogonalToTop (d : ℕ) : orientedOrthogonalGroup d ⟶ orientedTopGroup d where
  app _ := GrpCat.ofHom
    { toFun := fun g => ⟨g.1.1, g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

abbrev orientedOrthogonalBundleClassifyingSimplicialSet (d : ℕ) : SSet.{0} :=
  groupBar (orientedOrthogonalGroup d)

abbrev orientedOrthogonalClassifyingStabilize (d : ℕ) :
    orientedOrthogonalBundleClassifyingSimplicialSet d ⟶
      orientedOrthogonalBundleClassifyingSimplicialSet (d + 1) :=
  groupBarMap (orientedOrthogonal_stabilize d)

def orientedOrthogonalToTopologicalBundleClassifying (d : ℕ) :
    orientedOrthogonalBundleClassifyingSimplicialSet d ⟶
      orientedBundleClassifyingSimplicialSet d :=
  groupBarMap (orientedOrthogonalToTop d)

theorem orientedOrthogonalToTopological_stabilize (d : ℕ) :
    orientedOrthogonalClassifyingStabilize d ≫
        orientedOrthogonalToTopologicalBundleClassifying (d + 1) =
      orientedOrthogonalToTopologicalBundleClassifying d ≫ orientedClassifyingStabilize d := by
  have h : orientedOrthogonal_stabilize d ≫ orientedOrthogonalToTop (d + 1) =
      orientedOrthogonalToTop d ≫ orientedTopGroup_stabilize d := rfl
  exact congrArg groupBarMap h

def stableOrientedOrthogonalToTopologicalBundleClassifying :
    colimit (Functor.ofSequence orientedOrthogonalClassifyingStabilize) ⟶
      colimit (Functor.ofSequence orientedClassifyingStabilize) :=
  Limits.colimMap (NatTrans.ofSequence
    (F := Functor.ofSequence orientedOrthogonalClassifyingStabilize)
    (G := Functor.ofSequence orientedClassifyingStabilize)
    orientedOrthogonalToTopologicalBundleClassifying fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact orientedOrthogonalToTopological_stabilize d)

def orientedOrthogonalToGerm (d : ℕ) : orientedOrthogonalGroup d ⟶ orientedGermGroup d :=
  orientedOrthogonalToTop d ≫ orientedToGerm d

theorem injective_orientedOrthogonal_stabilize (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((orientedOrthogonal_stabilize d).app n).hom := fun _ _ h =>
  Subtype.ext (injective_orthogonalGroup_stabilize d n (congrArg Subtype.val h))

theorem injective_orientedGerm_stabilize (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((orientedGermGroup_stabilize d).app n).hom := by
  intro a b h
  have h1 := congrArg Subtype.val h
  change ((germGroup_stabilize d).app n).hom a.1 = ((germGroup_stabilize d).app n).hom b.1 at h1
  exact Subtype.ext (injective_germGroup_stabilize d n h1)

theorem orientedOrthogonalToGerm_stabilize (d : ℕ) :
    orientedOrthogonal_stabilize d ≫ orientedOrthogonalToGerm (d + 1) =
      orientedOrthogonalToGerm d ≫ orientedGermGroup_stabilize d := by
  refine NatTrans.ext (funext fun n => GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext ?_))
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (orthogonalGroupToGerm_stabilize d) n) g.1

def stableOrientedOrthogonalToGerm :
    colimit (Functor.ofSequence orientedOrthogonal_stabilize) ⟶
      colimit (Functor.ofSequence orientedGermGroup_stabilize) :=
  Limits.colimMap (NatTrans.ofSequence (F := Functor.ofSequence orientedOrthogonal_stabilize)
    (G := Functor.ofSequence orientedGermGroup_stabilize) orientedOrthogonalToGerm fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact orientedOrthogonalToGerm_stabilize d)

def orientedOrthogonalInclusion (d : ℕ) :
    orientedOrthogonalGroup d ⟶ orthogonalGroupSimplicial d where
  app n := GrpCat.ofHom (orientedOrthogonalSubgroup d n).subtype
  naturality _ _ _ := rfl

def orientedGermInclusion (d : ℕ) : orientedGermGroup d ⟶ germGroup d where
  app n := GrpCat.ofHom (orientedGermSubgroup d n).subtype
  naturality _ _ _ := rfl

def orientedOrthogonalToOrthogonalStable :
    colimit (Functor.ofSequence orientedOrthogonal_stabilize) ⟶ orthogonalGroupStable :=
  Limits.colimMap (NatTrans.ofSequence (F := Functor.ofSequence orientedOrthogonal_stabilize)
    (G := Functor.ofSequence orthogonalGroup_stabilize) orientedOrthogonalInclusion fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    rfl)

def orientedGermToGermStable :
    colimit (Functor.ofSequence orientedGermGroup_stabilize) ⟶ germGroupStable :=
  Limits.colimMap (NatTrans.ofSequence (F := Functor.ofSequence orientedGermGroup_stabilize)
    (G := Functor.ofSequence germGroup_stabilize) orientedGermInclusion fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    rfl)

section Stage

variable (n : SimplexCategoryᵒᵖ)

theorem orientedOrthogonalToGerm_stage_apply (d : ℕ) (g : (orientedOrthogonalGroup d).obj n) :
    (stableOrientedOrthogonalToGerm.app n).hom
        (((colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d).app n).hom g) =
      ((colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d).app n).hom
        (((orientedOrthogonalToGerm d).app n).hom g) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (show
    colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d ≫
      stableOrientedOrthogonalToGerm = orientedOrthogonalToGerm d ≫
        colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d from ι_colimMap _ d) n) g

theorem orientedOrthogonalToOrthogonal_stage_apply (d : ℕ)
    (g : (orientedOrthogonalGroup d).obj n) :
    (orientedOrthogonalToOrthogonalStable.app n).hom
        (((colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d).app n).hom g) =
      ((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d).app n).hom g.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (show
    colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d ≫
      orientedOrthogonalToOrthogonalStable = orientedOrthogonalInclusion d ≫
        colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d from ι_colimMap _ d) n) g

theorem orientedGermToGerm_stage_apply (d : ℕ) (g : (orientedGermGroup d).obj n) :
    (orientedGermToGermStable.app n).hom
        (((colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d).app n).hom g) =
      ((colimit.ι (Functor.ofSequence germGroup_stabilize) d).app n).hom g.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (show
    colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d ≫
      orientedGermToGermStable = orientedGermInclusion d ≫
        colimit.ι (Functor.ofSequence germGroup_stabilize) d from ι_colimMap _ d) n) g

theorem orthogonalToGerm_stage_apply (d : ℕ) (g : (orthogonalGroupSimplicial d).obj n) :
    (orthogonalGroupToGermStable.app n).hom
        (((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) d).app n).hom g) =
      ((colimit.ι (Functor.ofSequence germGroup_stabilize) d).app n).hom
        (((orthogonalGroupToGerm d).app n).hom g) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (orthogonalGroupToGermStable_stage d) n) g

theorem stage_le {Gs : ℕ → (SimplexCategoryᵒᵖ ⥤ GrpCat.{0})} (s : ∀ d, Gs d ⟶ Gs (d + 1))
    {d D : ℕ} (h : d ≤ D) (x : (Gs d).obj n) :
    ∃ y : (Gs D).obj n, ((colimit.ι (Functor.ofSequence s) D).app n).hom y =
      ((colimit.ι (Functor.ofSequence s) d).app n).hom x :=
  ⟨(((Functor.ofSequence s).map (homOfLE h)).app n).hom x, ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.w (Functor.ofSequence s) (homOfLE h)) n) x⟩

theorem injective_stableOrientedOrthogonalToGerm :
    Function.Injective (stableOrientedOrthogonalToGerm.app n).hom := by
  intro a b h
  obtain ⟨d, x, rfl⟩ := stableGroup_stage_surjective orientedOrthogonal_stabilize n a
  obtain ⟨e, y, rfl⟩ := stableGroup_stage_surjective orientedOrthogonal_stabilize n b
  obtain ⟨x', hx⟩ := stage_le n orientedOrthogonal_stabilize (le_max_left d e) x
  obtain ⟨y', hy⟩ := stage_le n orientedOrthogonal_stabilize (le_max_right d e) y
  rw [← hx, ← hy] at h ⊢
  rw [orientedOrthogonalToGerm_stage_apply, orientedOrthogonalToGerm_stage_apply] at h
  have h1 := stableGroup_stage_injective orientedGermGroup_stabilize
    injective_orientedGerm_stabilize _ n h
  have h2 := congrArg Subtype.val h1
  change ((orthogonalGroupToGerm (max d e)).app n).hom x'.1 =
    ((orthogonalGroupToGerm (max d e)).app n).hom y'.1 at h2
  exact congrArg _ (Subtype.ext (injective_orthogonalGroupToGerm _ n h2))

def stableCosetMap :
    cosetSpace stableOrientedOrthogonalToGerm ⟶ cosetSpace orthogonalGroupToGermStable := by
  have hsq : ∀ (m : SimplexCategoryᵒᵖ)
      (s : (colimit (Functor.ofSequence orientedOrthogonal_stabilize)).obj m),
      (orientedGermToGermStable.app m).hom ((stableOrientedOrthogonalToGerm.app m).hom s) =
        (orthogonalGroupToGermStable.app m).hom
          ((orientedOrthogonalToOrthogonalStable.app m).hom s) := by
    intro m s
    obtain ⟨d, x, rfl⟩ := stableGroup_stage_surjective orientedOrthogonal_stabilize m s
    rw [orientedOrthogonalToGerm_stage_apply, orientedGermToGerm_stage_apply,
      orientedOrthogonalToOrthogonal_stage_apply, orthogonalToGerm_stage_apply]
    rfl
  refine
    { app := fun m => TypeCat.ofHom (Quotient.map' (orientedGermToGermStable.app m).hom
        fun a b h => ?_)
      naturality := fun m k θ => ?_ }
  · rw [QuotientGroup.leftRel_apply] at h ⊢
    obtain ⟨s, hs⟩ := h
    refine ⟨(orientedOrthogonalToOrthogonalStable.app m).hom s, ?_⟩
    rw [← hsq, hs, map_mul, map_inv]
  · apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective
      (cosetPoint stableOrientedOrthogonalToGerm c)
    exact congrArg QuotientGroup.mk
      (ConcreteCategory.congr_hom (orientedGermToGermStable.naturality θ) a)

theorem injective_stableCosetMap : Function.Injective (stableCosetMap.app n) := by
  intro c c' h
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (cosetPoint stableOrientedOrthogonalToGerm c)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (cosetPoint stableOrientedOrthogonalToGerm c')
  change QuotientGroup.mk a = c at ha
  change QuotientGroup.mk b = c' at hb
  subst ha hb
  change (QuotientGroup.mk ((orientedGermToGermStable.app n).hom a) :
      _ ⧸ (orthogonalGroupToGermStable.app n).hom.range) =
    QuotientGroup.mk ((orientedGermToGermStable.app n).hom b) at h
  obtain ⟨o, ho⟩ := QuotientGroup.eq.mp h
  rw [← map_inv, ← map_mul] at ho
  refine QuotientGroup.eq.mpr ?_
  obtain ⟨d, g, hg⟩ := stableGroup_stage_surjective orientedGermGroup_stabilize n (a⁻¹ * b)
  obtain ⟨e, o₀, ho₀⟩ := stableGroup_stage_surjective orthogonalGroup_stabilize n o
  obtain ⟨g', hg'⟩ := stage_le n orientedGermGroup_stabilize (le_max_left d e) g
  obtain ⟨o', ho'⟩ := stage_le n orthogonalGroup_stabilize (le_max_right d e) o₀
  rw [hg] at hg'
  rw [ho₀] at ho'
  rw [← hg', ← ho', orientedGermToGerm_stage_apply, orthogonalToGerm_stage_apply] at ho
  have h1 := stableGroup_stage_injective germGroup_stabilize injective_germGroup_stabilize _ n ho
  obtain ⟨f, hf, hfg⟩ := g'.2
  change OrthogonalFiberHomeomorphism (SimplexWeight n.unop) (max d e) at o'
  change FiberHomeomorphism (SimplexWeight n.unop) (Fin (max d e) → ℝ) at f
  change FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (max d e) → ℝ) f =
    g'.1 at hfg
  have h2 : FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (max d e) → ℝ) o'.1 =
      FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (max d e) → ℝ) f :=
    h1.trans hfg.symm
  have h3 : o'.1 ∈ orientationPreservingGroup (SimplexWeight n.unop) (max d e) := by
    have h4 : f⁻¹ * o'.1 ∈ orientationPreservingGroup (SimplexWeight n.unop) (max d e) :=
      fun x => preservesLocalOrientation_of_germ_one _ (by
        rw [map_mul, map_inv, h2, inv_mul_cancel]) x
    have e5 : f * (f⁻¹ * o'.1) = o'.1 := mul_inv_cancel_left f o'.1
    exact e5 ▸ Subgroup.mul_mem _ hf h4
  let o'' : (orientedOrthogonalGroup (max d e)).obj n := ⟨o', h3⟩
  refine ⟨((colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) (max d e)).app n).hom o'',
    (orientedOrthogonalToGerm_stage_apply n (max d e) o'').trans ?_⟩
  refine Eq.trans ?_ hg'
  exact congrArg _ (Subtype.ext h1)

theorem surjective_stableCosetMap : Function.Surjective (stableCosetMap.app n) := by
  intro c
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (cosetPoint orthogonalGroupToGermStable c)
  change QuotientGroup.mk γ = c at hγ
  subst hγ
  obtain ⟨d₀, γ₀, hγ₀⟩ := stableGroup_stage_surjective germGroup_stabilize n γ
  obtain ⟨γ₁, hγ₁⟩ := stage_le n germGroup_stabilize (Nat.le_succ d₀) γ₀
  rw [hγ₀] at hγ₁
  obtain ⟨e, he⟩ := surjective_topToGerm (d₀ + 1) n γ₁
  change FiberHomeomorphism (SimplexWeight n.unop) (Fin (d₀ + 1) → ℝ) at e
  change FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (d₀ + 1) → ℝ) e = γ₁ at he
  obtain ⟨r₀, hr⟩ := exists_orthogonal_reflection d₀ (SimplexWeight n.unop)
  let r : (orthogonalGroupSimplicial (d₀ + 1)).obj n := r₀
  rcases preserves_or_preserves_comp_reflection e r₀.1 hr with h | h
  · let g : (orientedGermGroup (d₀ + 1)).obj n := ⟨γ₁, e, h, he⟩
    refine ⟨QuotientGroup.mk
      (((colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) (d₀ + 1)).app n).hom g), ?_⟩
    change QuotientGroup.mk ((orientedGermToGermStable.app n).hom _) = QuotientGroup.mk γ
    rw [orientedGermToGerm_stage_apply]
    exact congrArg QuotientGroup.mk hγ₁
  let g : (orientedGermGroup (d₀ + 1)).obj n :=
    ⟨γ₁ * ((orthogonalGroupToGerm (d₀ + 1)).app n).hom r, e * r₀.1, h, by
      change FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin (d₀ + 1) → ℝ)
        (e * r₀.1) = _
      rw [map_mul, he]
      rfl⟩
  refine ⟨QuotientGroup.mk
    (((colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) (d₀ + 1)).app n).hom g), ?_⟩
  change QuotientGroup.mk ((orientedGermToGermStable.app n).hom _) = QuotientGroup.mk γ
  rw [orientedGermToGerm_stage_apply]
  refine (QuotientGroup.eq.mpr ?_).symm
  refine ⟨((colimit.ι (Functor.ofSequence orthogonalGroup_stabilize) (d₀ + 1)).app n).hom r, ?_⟩
  rw [orthogonalToGerm_stage_apply, ← hγ₁]
  exact eq_inv_mul_iff_mul_eq.mpr
    (map_mul ((colimit.ι (Functor.ofSequence germGroup_stabilize) (d₀ + 1)).app n).hom γ₁
      (((orthogonalGroupToGerm (d₀ + 1)).app n).hom r)).symm

end Stage

theorem rationallyAcyclic_stableOrientedCoset :
    RationallyAcyclic (cosetSpace stableOrientedOrthogonalToGerm) := by
  have : ∀ n, IsIso (stableCosetMap.app n) := fun n =>
    (isIso_iff_bijective _).mpr ⟨injective_stableCosetMap n, surjective_stableCosetMap n⟩
  have : IsIso stableCosetMap := NatIso.isIso_of_isIso_app stableCosetMap
  refine rationallyAcyclic_of_bijective (inv stableCosetMap) (fun n => ?_)
    rationallyAcyclic_stableCoset
  rw [NatIso.isIso_inv_app]
  exact (isIso_iff_bijective _).mp inferInstance

theorem bijective_freeHomologyMap_stableOrientedOrthogonalToTopological (n : ℕ) :
    Function.Bijective
      (freeHomologyMap stableOrientedOrthogonalToTopologicalBundleClassifying n) := by
  have hiso : ∀ {K L : SSet.{0}} (φ : K ⟶ L), (∀ a, Function.Bijective (φ.app a)) →
      Function.Bijective (freeHomologyMap φ n) := by
    intro K L φ h
    have : ∀ a, IsIso (φ.app a) := fun a => (isIso_iff_bijective _).mpr (h a)
    have : IsIso φ := NatIso.isIso_of_isIso_app φ
    refine Function.bijective_iff_has_inverse.mpr
      ⟨freeHomologyMap (inv φ) n, fun x => ?_, fun x => ?_⟩
    · rw [← freeHomologyMap_comp_apply, IsIso.hom_inv_id, freeHomologyMap_id_apply]
    · rw [← freeHomologyMap_comp_apply, IsIso.inv_hom_id, freeHomologyMap_id_apply]
  have hsq : (stableOrientedOrthogonalToTopologicalBundleClassifying ≫
        stableOrientedToGermClassifying) ≫ stableBarComparison orientedGermGroup_stabilize =
      stableBarComparison orientedOrthogonal_stabilize ≫
        groupBarMap stableOrientedOrthogonalToGerm := by
    refine colimit.hom_ext
      (F := Functor.ofSequence orientedOrthogonalClassifyingStabilize) fun d => ?_
    have h₁ : colimit.ι (Functor.ofSequence orientedOrthogonalClassifyingStabilize) d ≫
        stableOrientedOrthogonalToTopologicalBundleClassifying =
        orientedOrthogonalToTopologicalBundleClassifying d ≫
          colimit.ι (Functor.ofSequence orientedClassifyingStabilize) d := ι_colimMap _ d
    have h₂ : colimit.ι (Functor.ofSequence orientedClassifyingStabilize) d ≫
        stableOrientedToGermClassifying = orientedToGermClassifying d ≫
          colimit.ι (Functor.ofSequence orientedGermClassifyingStabilize) d := ι_colimMap _ d
    have h₃ : colimit.ι (Functor.ofSequence orientedGermClassifyingStabilize) d ≫
        stableBarComparison orientedGermGroup_stabilize =
        groupBarMap (colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d) :=
      stableBarComparison_stage orientedGermGroup_stabilize d
    have h₄ : colimit.ι (Functor.ofSequence orientedOrthogonalClassifyingStabilize) d ≫
        stableBarComparison orientedOrthogonal_stabilize =
        groupBarMap (colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d) :=
      stableBarComparison_stage orientedOrthogonal_stabilize d
    have h₅ : orientedOrthogonalToGerm d ≫
        colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d =
        colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d ≫
          stableOrientedOrthogonalToGerm := (show
        colimit.ι (Functor.ofSequence orientedOrthogonal_stabilize) d ≫
          stableOrientedOrthogonalToGerm = orientedOrthogonalToGerm d ≫
            colimit.ι (Functor.ofSequence orientedGermGroup_stabilize) d from ι_colimMap _ d).symm
    have h₆ : orientedOrthogonalToTopologicalBundleClassifying d ≫ orientedToGermClassifying d =
        groupBarMap (orientedOrthogonalToGerm d) := rfl
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x
    have e₄ := ConcreteCategory.congr_hom (NatTrans.congr_app h₄ m) x
    have e₅ := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg groupBarMap h₅) m) x
    exact (congrArg _ (congrArg _ e₁)).trans ((congrArg _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app h₂ m) _)).trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app h₃ m) _).trans (e₅.trans (congrArg (fun y => (groupBarMap stableOrientedOrthogonalToGerm).app m y)
          e₄.symm))))
  have hA : Function.Bijective (freeHomologyMap
      (stableBarComparison orientedOrthogonal_stabilize) n) :=
    hiso _ (bijective_stableBarComparison orientedOrthogonal_stabilize
      injective_orientedOrthogonal_stabilize)
  have hB : Function.Bijective (freeHomologyMap
      (stableBarComparison orientedGermGroup_stabilize) n) :=
    hiso _ (bijective_stableBarComparison orientedGermGroup_stabilize
      injective_orientedGerm_stabilize)
  have hC := bijective_groupBarMap stableOrientedOrthogonalToGerm
    injective_stableOrientedOrthogonalToGerm rationallyAcyclic_stableOrientedCoset n
  have hD := bijective_freeHomologyMap_stableOrientedToGermClassifying n
  have h : freeHomologyMap (stableBarComparison orientedGermGroup_stabilize) n ∘
      freeHomologyMap stableOrientedToGermClassifying n ∘
      freeHomologyMap stableOrientedOrthogonalToTopologicalBundleClassifying n =
      freeHomologyMap (groupBarMap stableOrientedOrthogonalToGerm) n ∘
        freeHomologyMap (stableBarComparison orientedOrthogonal_stabilize) n := by
    funext x
    change freeHomologyMap _ n (freeHomologyMap _ n (freeHomologyMap _ n x)) =
      freeHomologyMap _ n (freeHomologyMap _ n x)
    rw [← freeHomologyMap_comp_apply, ← freeHomologyMap_comp_apply,
      ← freeHomologyMap_comp_apply, ← Category.assoc, hsq]
  have h' : Function.Bijective ((freeHomologyMap
      (stableBarComparison orientedGermGroup_stabilize) n ∘
      freeHomologyMap stableOrientedToGermClassifying n) ∘
      freeHomologyMap stableOrientedOrthogonalToTopologicalBundleClassifying n) := by
    rw [Function.comp_assoc, h]
    exact hC.comp hA
  exact (Function.Bijective.of_comp_iff' (hB.comp hD) _).mp h'

end Novikov
