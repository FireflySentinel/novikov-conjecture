module

public import Novikov.TopologicalBordism.Classifying.Induction
public import Novikov.TopologicalBordism.Classifying.Polyhedral
public import Novikov.TopologicalBordism.UniversalBundle
public import OAI.CategoryTheory.Thomason.Simplicial.SimplicialApproximation

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite Set Function Topology Filter Convexity Metric
open OAI.Thomason.Construction OAI.Thomason.Construction.SubdivisionBarycentric
open scoped Simplicial

namespace Novikov

section Twist

variable {S : SSet.{0}} {n : ℕ} (τ : SimplicialTwist S n)

theorem isFiberBundle_universalMicrobundle : IsFiberBundle τ.universalMicrobundle := by
  intro b
  obtain ⟨c, hb⟩ := τ.exists_chart b
  classical
  have : Nonempty τ.Total := ⟨τ.zeroSection b⟩
  have hinv : ContinuousOn (fun z : RealizationModel S × RealFiber n => c.inverse z.1 z.2)
      (c.baseSet ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun z : (c.baseSet ×ˢ (univ : Set (RealFiber n))) =>
        ((⟨z.1.1, z.2.1⟩ : c.baseSet), z.1.2) := by fun_prop
    exact c.continuous_inverse.comp h
  let map : OpenPartialHomeomorph (RealizationModel S × RealFiber n) τ.Total :=
    { toFun := fun z => c.inverse z.1 z.2
      invFun := c.coord
      source := c.baseSet ×ˢ univ
      target := c.totalSet
      map_source' := fun z hz => by
        change τ.projection (c.inverse z.1 z.2) ∈ c.baseSet
        rw [c.projection_inverse]
        exact hz.1
      map_target' := fun z hz => ⟨by rw [c.coord_fst]; exact hz, mem_univ _⟩
      left_inv' := fun z hz => c.coord_inverse z.1 hz.1 z.2
      right_inv' := fun z hz => c.inverse_coord z hz
      open_source := c.isOpen_baseSet.prod isOpen_univ
      open_target := c.isOpen_totalSet
      continuousOn_toFun := hinv
      continuousOn_invFun := c.continuousOn_coord }
  refine ⟨c.baseSet, hb, ⟨{
    map := map
    isOpen := c.isOpen_baseSet
    source_eq := rfl
    target_eq := rfl
    projection_eq := fun z _ => c.projection_inverse z.1 z.2
    zero_eq := fun y hy => ?_ }⟩⟩
  obtain ⟨⟨m, x, t⟩, rfl⟩ := Quot.mk_surjective y
  have h : c.W m x t := hy
  change c.inverse (realizationModelMk S m x t) 0 = τ.point m x t 0
  rw [c.inverse_mk m x t 0 h]
  congr 1
  exact ((c.F m x t).symm_apply_eq.mpr (c.F_zero m x t).symm)

theorem injective_point (m : SimplexCategory) (x : S.obj (op m)) (t : Delta m) :
    Function.Injective (τ.point m x t) := by
  intro v w h
  obtain ⟨c, hb⟩ := τ.exists_chart (realizationModelMk S m x t)
  have hW : c.W m x t := hb
  have h' := congrArg c.coord h
  rw [c.coord_point m x t v hW, c.coord_point m x t w hW] at h'
  exact (c.F m x t).injective (Prod.mk.inj h').2

theorem exists_point_eq (m : SimplexCategory) (x : S.obj (op m)) (t : Delta m) (e : τ.Total)
    (he : τ.projection e = realizationModelMk S m x t) : ∃ v, τ.point m x t v = e := by
  obtain ⟨c, hb⟩ := τ.exists_chart (realizationModelMk S m x t)
  have hW : c.W m x t := hb
  have het : e ∈ c.totalSet := by
    change τ.projection e ∈ c.baseSet
    rw [he]
    exact hb
  refine ⟨(c.F m x t).symm (c.coord e).2, ?_⟩
  rw [← c.inverse_mk m x t _ hW]
  conv_rhs => rw [← c.inverse_coord e het]
  rw [c.coord_fst, he]

theorem exists_coordinate_change {m : SimplexCategory} (x : S.obj (op m))
    (g : C(Delta m × RealFiber n, τ.Total))
    (hp : ∀ t v, τ.projection (g (t, v)) = realizationModelMk S m x t)
    (h0 : ∀ t, g (t, 0) = τ.point m x t 0) (hi : ∀ t, Function.Injective fun v => g (t, v))
    (hs : ∀ t w, ∃ v, g (t, v) = τ.point m x t w) :
    ∃ f : FiberHomeomorphism (Delta m) (RealFiber n),
      ∀ t v, τ.point m x t (fiberAt f t v) = g (t, v) := by
  choose q hq using fun z : Delta m × RealFiber n =>
    exists_point_eq τ m x z.1 (g z) (hp z.1 z.2)
  have hqc : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨c, hb⟩ := τ.exists_chart (realizationModelMk S m x z.1)
    set O : Set (Delta m × RealFiber n) := {z | c.W m x z.1}
    have hO : IsOpen O := (c.isOpen_W m x).preimage continuous_fst
    have hcoord : ContinuousOn (fun z => (c.coord (g z)).2) O := by
      refine continuous_snd.comp_continuousOn (c.continuousOn_coord.comp
        g.continuous.continuousOn fun z hz => ?_)
      change τ.projection (g z) ∈ c.baseSet
      rw [hp]
      exact hz
    have he : EqOn q (fun z => (c.F m x z.1).symm (c.coord (g z)).2) O := fun w hw => by
      change q w = (c.F m x w.1).symm (c.coord (g w)).2
      rw [← hq w, c.coord_point m x w.1 (q w) hw, Homeomorph.symm_apply_apply]
    have hc : ContinuousOn (fun z : Delta m × RealFiber n =>
        (c.F m x z.1).symm (c.coord (g z)).2) O :=
      (c.continuousOn_F_symm m x).comp (continuousOn_fst.prodMk hcoord) fun z hz => hz
    exact (hc.congr he).continuousAt (hO.mem_nhds hb)
  have hqi (t : Delta m) : Function.Injective fun v => q (t, v) := fun v w h => by
    refine hi t ?_
    change g (t, v) = g (t, w)
    rw [← hq (t, v), ← hq (t, w)]
    exact congrArg (τ.point m x t) h
  have hqs (t : Delta m) : Function.Surjective fun v => q (t, v) := fun w => by
    obtain ⟨v, hv⟩ := hs t w
    exact ⟨v, injective_point τ m x t ((hq (t, v)).trans hv)⟩
  set G : Delta m × RealFiber n → Delta m × RealFiber n := fun z => (z.1, q z)
  have hGc : Continuous G := continuous_fst.prodMk hqc
  have hGb : Function.Bijective G := by
    constructor
    · rintro ⟨t, v⟩ ⟨t', w⟩ h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact Prod.ext rfl (hqi t h2)
    · rintro ⟨t, w⟩
      obtain ⟨v, hv⟩ := hqs t w
      exact ⟨(t, v), Prod.ext rfl hv⟩
  have hGo : IsOpenMap G := fun O hO =>
    TopologicalMicrobundle.isOpen_image_of_fiber_injective hO hGc.continuousOn (fun _ _ => rfl)
      hGb.1.injOn
  let e : (Delta m × RealFiber n) ≃ₜ (Delta m × RealFiber n) :=
    (Equiv.ofBijective G hGb).toHomeomorphOfContinuousOpen hGc hGo
  have hq0 (t : Delta m) : q (t, 0) = 0 :=
    injective_point τ m x t ((hq (t, 0)).trans (h0 t))
  refine ⟨⟨e, fun _ => rfl, fun t => Prod.ext rfl (hq0 t)⟩, fun t v => ?_⟩
  exact hq (t, v)

end Twist

theorem realizationToModel_map {K L : SSet.{0}} (f : K ⟶ L) (m : SimplexCategory)
    (x : K.obj (op m)) (t : Delta m) :
    realizationToModel L ((SSet.toTop.map f) (realizationFromModel K (realizationModelMk K m x t))) =
      realizationModelMk L m (f.app _ x) t := by
  rw [realizationFromModel_apply, ← realizationToModel_apply L m (f.app _ x) t]
  refine congrArg _ ?_
  unfold realizationActualSimplex
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sSetTopAdj.unit.naturality f) (op m)) x
  change (sSetTopAdj.unit.app L).app (op m) (f.app _ x) =
    (TopCat.toSSet.map (SSet.toTop.map f)).app (op m)
      ((sSetTopAdj.unit.app K).app (op m) x) at h
  rw [h]
  rfl

theorem isWeakHomotopyEquivalence_iteratedChainRealization (P : PartOrd.{0}) [Finite P]
    (r : ℕ) : IsWeakHomotopyEquivalence (iteratedChainRealization P r) := by
  induction r with
  | zero => exact IsWeakHomotopyEquivalence.id
  | succ r ih =>
    let := Fintype.ofFinite (iteratedChainPoset P r)
    exact (chainRealizationMap_weak (iteratedChainPoset P r)).comp ih

def nerveChainHomeomorph (P : Type) [PartialOrder P] [Finite P] :
    SSet.toTop.obj (nerve P) ≃ₜ ChainSpace P :=
  (PosetGeometry.coordinatesHomeomorph P).trans
    ((Homeomorph.refl (StdSimplex ℝ P)).subtype fun p => by
      rw [PosetGeometry.mem_range_coordinates_iff]
      refine ⟨fun h x hx y hy _ => h x hx y hy, fun h x hx y hy => ?_⟩
      rcases eq_or_ne x y with rfl | hne
      · exact Or.inl le_rfl
      · exact h hx hy hne)

theorem framePositive_of_homotopic {n : ℕ} {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    {γ : TopologicalMicrobundle B E (Fin n → ℝ)} {P : B → ((Fin n → ℝ) → E) → Prop}
    (hP : ∀ H : MFrame γ unitInterval,
      P (H.base 0) (fun v => H.toFun (0, v)) → ∀ t, P (H.base t) fun v => H.toFun (t, v))
    {A : Type} [TopologicalSpace A] {F G : MFrame γ A} (h : MFrame.Homotopic F G)
    (hF : FramePositive P F) : FramePositive P G := by
  obtain ⟨H, h0, h1⟩ := h
  intro a
  have h' := hP (H.comp ⟨fun t => (t, a), continuous_id.prodMk continuous_const⟩) (by
    have e := hF a
    rw [← h0] at e
    exact e) 1
  rw [← h1]
  exact h'

section Classifying

variable {n : ℕ} {M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}}
  (ι : M ⟶ singularFiberHomeomorphisms (Fin n → ℝ))

local notation "BM" => simplicialMonoidClassifyingSpace M

local notation "MM" m => M.obj (op m)

def structureMap (m : SimplexCategory) :
    M.obj (op m) →* FiberHomeomorphism (SimplexWeight m) (RealFiber n) :=
  (ι.app (op m)).hom

def cechSimplex {m : SimplexCategory} (D : Fin (m.len + 1) → (MM m)ˣ) : (BM).obj (op m) :=
  ({ obj := fun _ => SingleObj.star _
     map := fun {i j} _ => ((D j * (D i)⁻¹ : (MM m)ˣ) : MM m)
     map_id := fun i => by
       change ((D i * (D i)⁻¹ : (MM m)ˣ) : MM m) = 1
       rw [mul_inv_cancel, Units.val_one]
     map_comp := fun {i j l} _ _ => by
       change ((D l * (D i)⁻¹ : (MM m)ˣ) : MM m) =
         ((D l * (D j)⁻¹ : (MM m)ˣ) : MM m) * ((D j * (D i)⁻¹ : (MM m)ˣ) : MM m)
       rw [← Units.val_mul]
       exact congrArg Units.val (by group) } : ComposableArrows (SingleObj (MM m)) m.len)

def simplexArrows {m : SimplexCategory} (y : (BM).obj (op m)) :
    ComposableArrows (SingleObj (MM m)) m.len := y

theorem cechSimplex_map {l m : SimplexCategory} (α : l ⟶ m) (D : Fin (m.len + 1) → (MM m)ˣ) :
    (BM).map α.op (cechSimplex D) = cechSimplex fun i =>
      Units.map (M.map α.op).hom (D (α i)) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change Units.map (M.map α.op).hom (D (α j) * (D (α i))⁻¹) =
    ((Units.map (M.map α.op).hom (D (α j)) * (Units.map (M.map α.op).hom (D (α i)))⁻¹ :
      (MM l)ˣ) : MM l)
  rw [map_mul, map_inv]

theorem cechSimplex_eq {m : SimplexCategory} (y : (BM).obj (op m)) (c : (MM m)ˣ)
    (D : Fin (m.len + 1) → (MM m)ˣ)
    (hD : ∀ j, (D j : MM m) = barArrow (simplexArrows y) 0 j (Fin.zero_le _) * (c : MM m))
    (hu : ∀ a : MM m, IsUnit a) : cechSimplex D = y := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  have hij : i ≤ j := leOfHom f
  change ((D j * (D i)⁻¹ : (MM m)ˣ) : MM m) = barArrow (simplexArrows y) i j hij
  have hD' (j) : D j = (hu (barArrow (simplexArrows y) 0 j (Fin.zero_le _))).unit * c :=
    Units.ext (hD j)
  have hb : (hu (barArrow (simplexArrows y) 0 j (Fin.zero_le _))).unit =
      (hu (barArrow (simplexArrows y) i j hij)).unit *
        (hu (barArrow (simplexArrows y) 0 i (Fin.zero_le _))).unit :=
    Units.ext (barArrow_mul (simplexArrows y) 0 i j (Fin.zero_le _) hij)
  rw [hD' j, hD' i, hb]
  have e (a b d : (MM m)ˣ) : a * b * d * (b * d)⁻¹ = a := by group
  rw [e]
  rfl

def basePoint : (simplicialMonoidClassifyingSpace M).obj (op ⦋0⦌) :=
  cechSimplex fun _ => 1

variable (τ : SimplicialTwist (simplicialMonoidClassifyingSpace M) n)

def constantFrame : MFrame τ.universalMicrobundle PUnit.{1} where
  base := ContinuousMap.const _
    (realizationModelMk _ ⦋0⦌ basePoint (StdSimplex.single 0))
  toFun := ⟨fun z => τ.point ⦋0⦌ basePoint (StdSimplex.single 0) z.2,
    (τ.continuous_point _ _).comp (continuous_const.prodMk continuous_snd)⟩
  projection _ _ := rfl
  zero _ := rfl
  injective _ := injective_point τ _ _ _

variable (hτ : ∀ {l m : SimplexCategory} (α : l ⟶ m)
    (y : (simplicialMonoidClassifyingSpace M).obj (op m)),
    τ.map α y = FiberHomeomorphism.changeBase (simplexWeightsMap α)
      (structureMap ι m (barArrow (simplexArrows y) 0 (α 0) (Fin.zero_le _))))
include hτ

theorem point_cechSimplex_one (m : SimplexCategory) (t : Delta m) (v : RealFiber n) :
    τ.point m (cechSimplex fun _ => 1) t v =
      τ.point ⦋0⦌ basePoint (StdSimplex.single 0) v := by
  set α : m ⟶ ⦋0⦌ := SimplexCategory.const m ⦋0⦌ 0
  have he : (BM).map α.op basePoint = cechSimplex fun _ => 1 := by
    rw [basePoint, cechSimplex_map]
    exact congrArg cechSimplex (funext fun _ => map_one _)
  have ht : deltaMap α t = StdSimplex.single 0 := by
    have : Unique (Delta ⦋0⦌) := inferInstanceAs (Unique (StdSimplex ℝ (Fin 1)))
    exact Subsingleton.elim _ _
  have h := τ.point_step α basePoint t v
  have htr : τ.transition α basePoint t v = v := by
    have e : barArrow (simplexArrows (basePoint (M := M))) 0 (α 0) (Fin.zero_le _) = 1 := by
      change ((1 * 1⁻¹ : (MM ⦋0⦌)ˣ) : MM ⦋0⦌) = 1
      rw [mul_inv_cancel, Units.val_one]
    change fiberAt (τ.map α basePoint) t v = v
    rw [hτ, e]
    erw [map_one, map_one]
    rfl
  rw [he, ht, htr] at h
  exact h

theorem homotopic_constant_of_simplicial
    (hι : ∀ m, Function.Injective (structureMap ι m)) (hu : ∀ m (a : M.obj m), IsUnit a)
    {Q : Type} [PartialOrder Q] [Finite Q] (g : nerve Q ⟶ BM)
    (G : MFrame τ.universalMicrobundle (RealizationModel (nerve Q)))
    (hG : ∀ (m : SimplexCategory) (x : (nerve Q).obj (op m)) (t : Delta m),
      G.base (realizationModelMk (nerve Q) m x t) = realizationModelMk BM m (g.app _ x) t)
    (hGs : ∀ a e, τ.universalMicrobundle.projection e = G.base a → ∃ v, G.toFun (a, v) = e)
    (hlift : ∀ (m : SimplexCategory) (x : (nerve Q).obj (op m))
      (f : FiberHomeomorphism (SimplexWeight m) (RealFiber n)),
      (∀ t v, τ.point m (g.app _ x) t (fiberAt f t v) =
        G.toFun (realizationModelMk (nerve Q) m x t, v)) →
      ∃ u : (MM m)ˣ, structureMap ι m u = f) :
    MFrame.Homotopic G ((constantFrame τ).comp
      (ContinuousMap.const (RealizationModel (nerve Q)) PUnit.unit)) := by
  classical
  have hcc (m : SimplexCategory) (x : (nerve Q).obj (op m)) :
      ∃ u : (MM m)ˣ, ∀ t v, τ.point m (g.app _ x) t (fiberAt (structureMap ι m u) t v) =
        G.toFun (realizationModelMk (nerve Q) m x t, v) := by
    suffices h : ∃ f : FiberHomeomorphism (SimplexWeight m) (RealFiber n),
        ∀ t v, τ.point m (g.app _ x) t (fiberAt f t v) =
          G.toFun (realizationModelMk (nerve Q) m x t, v) by
      obtain ⟨f, hf⟩ := h
      obtain ⟨u, hu'⟩ := hlift m x f hf
      exact ⟨u, fun t v => hu'.symm ▸ hf t v⟩
    refine exists_coordinate_change τ (g.app _ x)
      (G.toFun.comp ((realizationModelSimplex (nerve Q) m x).prodMap (ContinuousMap.id _)))
      (fun t v => ?_) (fun t => ?_) (fun t => G.injective _) fun t w => ?_
    · change τ.universalMicrobundle.projection
        (G.toFun (realizationModelMk (nerve Q) m x t, v)) = _
      rw [G.projection, hG]
    · change G.toFun (realizationModelMk (nerve Q) m x t, 0) = τ.point m (g.app _ x) t 0
      rw [G.zero, hG]
      rfl
    · exact hGs _ _ (hG m x t).symm
  choose f hf using hcc
  let bar (m : SimplexCategory) (x : (nerve Q).obj (op m)) (i j : Fin (m.len + 1)) (h : i ≤ j) :
      (MM m)ˣ := (hu (op m) (barArrow (simplexArrows (g.app (op m) x)) i j h)).unit
  have hbar (m x i j l) (h : i ≤ j) (h' : j ≤ l) :
      bar m x i l (h.trans h') = bar m x j l h' * bar m x i j h :=
    Units.ext (barArrow_mul (simplexArrows (g.app (op m) x)) i j l h h')
  let frame (m : SimplexCategory) (x : (nerve Q).obj (op m)) (j : Fin (m.len + 1)) : (MM m)ˣ :=
    bar m x 0 j (Fin.zero_le _) * f m x
  have hnat {l m : SimplexCategory} (α : l ⟶ m) (a : MM m) :
      structureMap ι l ((M.map α.op).hom a) =
        FiberHomeomorphism.changeBase (simplexWeightsMap α) (structureMap ι m a) :=
    ConcreteCategory.congr_hom (ι.naturality α.op) a
  have hfn {l m : SimplexCategory} (α : l ⟶ m) (x : (nerve Q).obj (op m)) :
      f l ((nerve Q).map α.op x) = Units.map (M.map α.op).hom (frame m x (α 0)) := by
    have key (t : Delta l) (v : RealFiber n) :
        fiberAt (structureMap ι l (f l ((nerve Q).map α.op x))) t v =
          fiberAt (FiberHomeomorphism.changeBase (simplexWeightsMap α)
            (structureMap ι m (frame m x (α 0)))) t v := by
      have hg : g.app _ ((nerve Q).map α.op x) = (BM).map α.op (g.app _ x) :=
        NatTrans.naturality_apply g α.op x
      have hpt : realizationModelMk (nerve Q) l ((nerve Q).map α.op x) t =
          realizationModelMk (nerve Q) m x (deltaMap α t) :=
        Quot.sound (RealizationRelation.step α x t)
      have h1 := hf l ((nerve Q).map α.op x) t v
      rw [hpt, ← hf m x (deltaMap α t) v, hg,
        ← τ.point_step α (g.app _ x) t
          (fiberAt (structureMap ι m (f m x)) (deltaMap α t) v)] at h1
      refine (injective_point τ _ _ _ h1).trans ?_
      change fiberAt (τ.map α (g.app _ x)) t
        (fiberAt (structureMap ι m (f m x)) (deltaMap α t) v) = _
      have e : structureMap ι m (frame m x (α 0)) =
          structureMap ι m (barArrow (simplexArrows (g.app (op m) x)) 0 (α 0) (Fin.zero_le _)) *
            structureMap ι m (f m x) := map_mul (structureMap ι m) _ _
      rw [hτ]
      change _ = fiberAt (FiberHomeomorphism.changeBase (simplexWeightsMap α)
        (structureMap ι m (frame m x (α 0)))) t v
      rw [e, map_mul, fiberAt_mul]
      rfl
    refine Units.ext (hι l ?_)
    change structureMap ι l (f l ((nerve Q).map α.op x)) =
      structureMap ι l ((M.map α.op).hom (frame m x (α 0)))
    rw [hnat]
    refine Subtype.ext (Homeomorph.ext fun z => Prod.ext ?_ (key z.1 z.2))
    rw [(structureMap ι l (f l ((nerve Q).map α.op x))).property.1,
      (FiberHomeomorphism.changeBase (simplexWeightsMap α)
        (structureMap ι m (frame m x (α 0)))).property.1]
  have hframe {l m : SimplexCategory} (α : l ⟶ m) (x : (nerve Q).obj (op m))
      (j : Fin (l.len + 1)) : frame l ((nerve Q).map α.op x) j =
        Units.map (M.map α.op).hom (frame m x (α j)) := by
    have hg : g.app _ ((nerve Q).map α.op x) = (BM).map α.op (g.app _ x) :=
      NatTrans.naturality_apply g α.op x
    have h0 : α 0 ≤ α j := α.toOrderHom.monotone (Fin.zero_le _)
    have hb : bar l ((nerve Q).map α.op x) 0 j (Fin.zero_le _) =
        Units.map (M.map α.op).hom (bar m x (α 0) (α j) h0) := by
      refine Units.ext ?_
      change barArrow (simplexArrows (g.app _ ((nerve Q).map α.op x))) 0 j (Fin.zero_le _) =
        (M.map α.op).hom (barArrow (simplexArrows (g.app (op m) x)) (α 0) (α j) h0)
      rw [hg]
      rfl
    change bar l ((nerve Q).map α.op x) 0 j (Fin.zero_le _) * f l ((nerve Q).map α.op x) = _
    rw [hb, hfn α x, ← map_mul]
    refine congrArg _ ?_
    change bar m x (α 0) (α j) h0 * (bar m x 0 (α 0) (Fin.zero_le _) * f m x) =
      bar m x 0 (α j) (Fin.zero_le _) * f m x
    rw [← mul_assoc, ← hbar m x 0 (α 0) (α j) (Fin.zero_le _) h0]
  let side (m : SimplexCategory) (e : (Δ[1] : SSet.{0}).obj (op m)) (j : Fin (m.len + 1)) :
      Fin 2 := SSet.stdSimplex.objEquiv e j
  obtain ⟨D, hDdef⟩ : ∃ D : (m : SimplexCategory) →
      (nerve Q ⊗ Δ[1] : SSet.{0}).obj (op m) → Fin (m.len + 1) → (MM m)ˣ,
      ∀ m z j, D m z j = if side m z.2 j = 0 then frame m z.1 j else 1 :=
    ⟨fun m z j => if side m z.2 j = 0 then frame m z.1 j else 1, fun _ _ _ => rfl⟩
  have hD {l m : SimplexCategory} (α : l ⟶ m)
      (z : (nerve Q ⊗ Δ[1] : SSet.{0}).obj (op m)) (j : Fin (l.len + 1)) :
      D l ((nerve Q ⊗ Δ[1] : SSet.{0}).map α.op z) j =
        Units.map (M.map α.op).hom (D m z (α j)) := by
    have hs : side l ((nerve Q ⊗ Δ[1] : SSet.{0}).map α.op z).2 j = side m z.2 (α j) := rfl
    have hfst : ((nerve Q ⊗ Δ[1] : SSet.{0}).map α.op z).1 = (nerve Q).map α.op z.1 := rfl
    simp only [hDdef, hs, hfst]
    split
    · exact hframe α z.1 j
    · exact (map_one _).symm
  obtain ⟨H, hH⟩ : ∃ H : nerve Q ⊗ Δ[1] ⟶ BM,
      ∀ (m : SimplexCategory) (z : (nerve Q ⊗ Δ[1] : SSet.{0}).obj (op m)),
        H.app (op m) z = cechSimplex (D m z) :=
    ⟨{ app := fun m => TypeCat.ofHom fun z => cechSimplex (D m.unop z)
       naturality := fun m l α => by
         ext z
         change cechSimplex (D l.unop ((nerve Q ⊗ Δ[1] : SSet.{0}).map α z)) =
           (BM).map α (cechSimplex (D m.unop z))
         have h := cechSimplex_map α.unop (D m.unop z)
         rw [Quiver.Hom.op_unop] at h
         rw [h]
         exact congrArg cechSimplex (funext fun j => hD α.unop z j) }, fun _ _ => rfl⟩
  let Y : SSet.{0} := nerve Q ⊗ Δ[1]
  let E (m : SimplexCategory) (z : (nerve Q ⊗ Δ[1] : SSet.{0}).obj (op m)) :
      FiberHomeomorphism (SimplexWeight m) (RealFiber n) := structureMap ι m (D m z 0)
  let raw : RealizationRaw Y × RealFiber n → τ.Total := fun w =>
    τ.point w.1.1 (H.app (op w.1.1) w.1.2.1) w.1.2.2
      (fiberAt (E w.1.1 w.1.2.1) w.1.2.2 w.2)
  have hraw : ∀ (a b : RealizationRaw Y) (v : RealFiber n), RealizationRelation Y a b →
      raw (a, v) = raw (b, v) := by
    intro a b v h
    cases h with
    | @step l m α z t =>
      change τ.point l (H.app (op l) (Y.map α.op z)) t (fiberAt (E l (Y.map α.op z)) t v) =
        τ.point m (H.app (op m) z) (deltaMap α t) (fiberAt (E m z) (deltaMap α t) v)
      have hn : H.app (op l) (Y.map α.op z) = (BM).map α.op (H.app (op m) z) :=
        NatTrans.naturality_apply H α.op z
      have htr : τ.transition α (H.app (op m) z) t (fiberAt (E m z) (deltaMap α t) v) =
          fiberAt (E l (Y.map α.op z)) t v := by
        have eb : barArrow (simplexArrows (H.app (op m) z)) 0 (α 0) (Fin.zero_le _) =
            ((D m z (α 0) * (D m z 0)⁻¹ : (MM m)ˣ) : MM m) := by
          rw [hH]
          rfl
        have e1 : E l (Y.map α.op z) = FiberHomeomorphism.changeBase (simplexWeightsMap α)
            (structureMap ι m (D m z (α 0))) := by
          change structureMap ι l (D l (Y.map α.op z) 0) = _
          rw [hD α z 0]
          exact hnat α _
        have e2 : structureMap ι m (D m z (α 0)) =
            (structureMap ι m ((D m z (α 0) * (D m z 0)⁻¹ : (MM m)ˣ) : MM m) :
              FiberHomeomorphism (SimplexWeight m) (RealFiber n)) * E m z := by
          change _ = _ * structureMap ι m (D m z 0)
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel_right]
        change fiberAt (τ.map α (H.app (op m) z)) t (fiberAt (E m z) (deltaMap α t) v) = _
        rw [hτ, eb, e1, e2, map_mul, fiberAt_mul]
        rfl
      rw [hn, ← htr, τ.point_step]
  let Φ : RealizationModel Y × RealFiber n → τ.Total := fun w =>
    Quot.lift (fun a => raw (a, w.2)) (fun a b h => hraw a b w.2 h) w.1
  have hΦ : Continuous Φ := by
    refine (isQuotientMap_quot_mk (r := RealizationRelation Y)).continuous_lift_prod_left ?_
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨⟨m, z, t⟩, v⟩
    have hs : IsOpenEmbedding (Prod.map (fun t : Delta m => realizationRawMk Y m z t)
        (id : RealFiber n → RealFiber n)) :=
      ((IsOpenEmbedding.sigmaMk (σ := fun m : SimplexCategory => Σ _ : Y.obj (op m), Delta m)
        (i := m)).comp (IsOpenEmbedding.sigmaMk (σ := fun _ : Y.obj (op m) => Delta m)
        (i := z))).prodMap IsOpenEmbedding.id
    have hc : Continuous fun w : Delta m × RealFiber n =>
        τ.point m (H.app (op m) z) w.1 (fiberAt (E m z) w.1 w.2) :=
      (τ.continuous_point m _).comp
        (continuous_fst.prodMk (continuous_snd.comp (E m z).val.continuous))
    exact (hs.continuousAt_iff (g := fun w : RealizationRaw Y × RealFiber n => raw w)
      (x := (t, v))).mp hc.continuousAt
  let idH : SSet.Homotopy (SSet.ι₀ : nerve Q ⟶ Y) SSet.ι₁ :=
    { h := 𝟙 Y
      h₀ := Category.comp_id _
      h₁ := Category.comp_id _
      rel := by
        ext m z <;> exact z.1.2.elim }
  let P := RealizedCylinder.homotopy idH
  let ρ : C(unitInterval × RealizationModel (nerve Q), RealizationModel Y) :=
    ⟨fun w => realizationToModel Y (P (w.1, realizationFromModel (nerve Q) w.2)),
      (realizationToModel Y).hom.continuous.comp (P.continuous.comp
        (continuous_fst.prodMk ((realizationFromModel (nerve Q)).hom.continuous.comp
          continuous_snd)))⟩
  let K : MFrame τ.universalMicrobundle (unitInterval × RealizationModel (nerve Q)) :=
    { base := τ.universalMicrobundle.projection.comp
        ⟨fun w => Φ (ρ w, 0), hΦ.comp (ρ.continuous.prodMk continuous_const)⟩
      toFun := ⟨fun w => Φ (ρ w.1, w.2),
        hΦ.comp ((ρ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
      projection := fun a v => by
        change τ.projection (Φ (ρ a, v)) = τ.projection (Φ (ρ a, 0))
        obtain ⟨⟨m, z, t⟩, hz⟩ := Quot.mk_surjective (ρ a)
        rw [← hz]
        rfl
      zero := fun a => by
        change Φ (ρ a, 0) = τ.zeroSection (τ.projection (Φ (ρ a, 0)))
        obtain ⟨⟨m, z, t⟩, hz⟩ := Quot.mk_surjective (ρ a)
        rw [← hz]
        change τ.point m (H.app (op m) z) t (fiberAt (E m z) t 0) =
          τ.point m (H.app (op m) z) t 0
        rw [fiberAt_zero]
      injective := fun a v w h => by
        change Φ (ρ a, v) = Φ (ρ a, w) at h
        obtain ⟨⟨m, z, t⟩, hz⟩ := Quot.mk_surjective (ρ a)
        rw [← hz] at h
        exact (fiberAt (E m z) t).injective (injective_point τ _ _ _ h) }
  refine ⟨K, MFrame.eq_of_toFun fun a v => ?_, MFrame.eq_of_toFun fun a v => ?_⟩
  · obtain ⟨⟨m, x, t⟩, rfl⟩ := Quot.mk_surjective a
    change Φ (ρ (0, realizationModelMk (nerve Q) m x t), v) =
      G.toFun (realizationModelMk (nerve Q) m x t, v)
    have hρ : ρ (0, realizationModelMk (nerve Q) m x t) =
        realizationModelMk Y m (SSet.ι₀.app (op m) x) t := by
      change realizationToModel Y (P (0, _)) = _
      rw [P.apply_zero]
      exact realizationToModel_map SSet.ι₀ m x t
    rw [hρ]
    have hs (j : Fin (m.len + 1)) : D m (SSet.ι₀.app (op m) x) j = frame m x j := by
      have h : side m (SSet.ι₀.app (op m) x).2 j = 0 := rfl
      rw [hDdef, ite_eq_left h]
      rfl
    have hc : H.app (op m) (SSet.ι₀.app (op m) x) = g.app _ x := by
      rw [hH]
      exact cechSimplex_eq _ (f m x) _ (fun j => by rw [hs]; rfl) (hu (op m))
    have h0 : frame m x 0 = f m x := by
      have e : bar m x 0 0 (Fin.zero_le _) = 1 := by
        have h := hbar m x 0 0 0 le_rfl le_rfl
        exact mul_right_cancel (h.symm.trans (one_mul _).symm)
      change bar m x 0 0 _ * f m x = f m x
      rw [e, one_mul]
    change τ.point m (H.app (op m) (SSet.ι₀.app (op m) x)) t
      (fiberAt (structureMap ι m (D m (SSet.ι₀.app (op m) x) 0)) t v) = _
    rw [hc, hs, h0]
    exact hf m x t v
  · obtain ⟨⟨m, x, t⟩, rfl⟩ := Quot.mk_surjective a
    change Φ (ρ (1, realizationModelMk (nerve Q) m x t), v) =
      τ.point ⦋0⦌ basePoint (StdSimplex.single 0) v
    have hρ : ρ (1, realizationModelMk (nerve Q) m x t) =
        realizationModelMk Y m (SSet.ι₁.app (op m) x) t := by
      change realizationToModel Y (P (1, _)) = _
      rw [P.apply_one]
      exact realizationToModel_map SSet.ι₁ m x t
    rw [hρ]
    have hs : D m (SSet.ι₁.app (op m) x) = fun _ => 1 := by
      funext j
      have h : side m (SSet.ι₁.app (op m) x).2 j = 1 := rfl
      rw [hDdef]
      exact ite_eq_right fun e => one_ne_zero (h.symm.trans e)
    change τ.point m (H.app (op m) (SSet.ι₁.app (op m) x)) t
      (fiberAt (structureMap ι m (D m (SSet.ι₁.app (op m) x) 0)) t v) = _
    have e1 : structureMap ι m (((1 : (MM m)ˣ)) : MM m) = 1 := by
      rw [Units.val_one, map_one]
    rw [hH, hs, e1]
    exact point_cechSimplex_one ι τ hτ m t v

theorem sphereTrivial_of_twist (hι : ∀ m, Function.Injective (structureMap ι m))
    (hu : ∀ m (a : M.obj m), IsUnit a)
    (P : RealizationModel (simplicialMonoidClassifyingSpace M) →
      ((Fin n → ℝ) → τ.Total) → Prop)
    (hP : ∀ H : MFrame τ.universalMicrobundle unitInterval,
      P (H.base 0) (fun v => H.toFun (0, v)) → ∀ t, P (H.base t) fun v => H.toFun (t, v))
    (h0 : FramePositive P (constantFrame τ))
    (hlift : ∀ (m : SimplexCategory) (y : (simplicialMonoidClassifyingSpace M).obj (op m))
      (f : FiberHomeomorphism (SimplexWeight m) (RealFiber n)),
      (∀ t, P (realizationModelMk (simplicialMonoidClassifyingSpace M) m y t)
        fun v => τ.point m y t (fiberAt f t v)) →
      ∃ u : (M.obj (op m))ˣ, structureMap ι m u = f) :
    SphereTrivial τ.universalMicrobundle P := by
  intro d F hF
  have hγ : IsFiberBundle τ.universalMicrobundle := isFiberBundle_universalMicrobundle τ
  obtain ⟨P₀, _, _, a, b, ⟨hab⟩⟩ := exists_chainSpace_dominating_sphere d
  set Q : PartOrd.{0} := PartOrd.of P₀
  have : Finite Q := inferInstanceAs (Finite P₀)
  let : Fintype Q := Fintype.ofFinite Q
  let e : SSet.toTop.obj (nerve Q) ≃ₜ ChainSpace P₀ := nerveChainHomeomorph P₀
  let base₀ : C(ChainSpace P₀, RealizationModel (simplicialMonoidClassifyingSpace M)) :=
    F.base.comp a
  let ψ : C(SSet.toTop.obj (nerve Q), SSet.toTop.obj (simplicialMonoidClassifyingSpace M)) :=
    (realizationFromModel _).hom.comp (base₀.comp ⟨e, e.continuous⟩)
  obtain ⟨r, g, ⟨H⟩⟩ := exists_simplicial_approximation Q (simplicialMonoidClassifyingSpace M) ψ
  have : Finite (iteratedChainPoset Q (r + 1)) := by
    let := Fintype.ofFinite (iteratedChainPoset Q r)
    exact finite_nonemptyFiniteChains (iteratedChainPoset Q r)
  set Q' := iteratedChainPoset Q (r + 1)
  let ρ : C(SSet.toTop.obj (nerve Q'), SSet.toTop.obj (nerve Q)) :=
    iteratedChainRealization Q (r + 1)
  let w := realizationWhiteheadEquiv (K := nerve Q') (L := nerve Q) (TopCat.ofHom ρ)
    (isWeakHomotopyEquivalence_iteratedChainRealization Q (r + 1))
  let A := RealizationModel (nerve Q')
  let h : A ≃ₜ SSet.toTop.obj (nerve Q') :=
    TopCat.homeoOfIso (realizationModelIso (nerve Q')).symm
  let hA : A ≃ₜ ChainSpace Q' := h.trans (nerveChainHomeomorph Q')
  have : Finite Q' := inferInstance
  have : CompactSpace (SSet.toTop.obj (nerve Q')) := by
    have := PosetGeometry.nerve_finite Q'
    exact RealizationPrism.compactSpace_of_finite (nerve Q')
  have : T2Space (ChainSpace Q') := by
    have : T2Space (StdSimplex ℝ Q') :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ Q').t2Space
    infer_instance
  have : CompactSpace A := h.symm.compactSpace
  have : T2Space A := hA.symm.t2Space
  have hAenr : IsEuclideanNeighborhoodRetract A := by
    let : Fintype Q' := Fintype.ofFinite Q'
    obtain ⟨N, V, hV, i, s, hsi⟩ := isEuclideanNeighborhoodRetract_chainSpace Q'
    refine ⟨N, V, hV, i.comp ⟨hA, hA.continuous⟩,
      (⟨hA.symm, hA.symm.continuous⟩ : C(ChainSpace Q', A)).comp s, fun x => ?_⟩
    change hA.symm (s (i (hA x))) = x
    rw [hsi, hA.symm_apply_apply]
  let u : C(A, Sphere d) :=
    a.comp ((⟨e, e.continuous⟩ : C(_, ChainSpace P₀)).comp (ρ.comp ⟨h, h.continuous⟩))
  let bg : C(A, RealizationModel (simplicialMonoidClassifyingSpace M)) :=
    (realizationToModel _).hom.comp ((SSet.toTop.map g).hom.comp ⟨h, h.continuous⟩)
  have hbase : (F.comp u).base.Homotopy bg := by
    have H' := (ContinuousMap.Homotopy.refl
      (realizationToModel (simplicialMonoidClassifyingSpace M)).hom).comp
      (H.comp (ContinuousMap.Homotopy.refl (⟨h, h.continuous⟩ : C(A, SSet.toTop.obj (nerve Q')))))
    refine H'.cast (ContinuousMap.ext fun x => ?_) rfl
    change (realizationFromModel _ ≫ realizationToModel _) (base₀ (e (ρ (h x)))) = F.base (u x)
    rw [realizationToModel_fromModel]
    rfl
  obtain ⟨G, hGb, hG⟩ := MFrame.exists_homotopic_of_homotopy hγ (F.comp u) hbase
  obtain ⟨G', hG'b, hG', hG's⟩ := MFrame.exists_surjective_homotopic hγ hAenr G
  have hG'p : FramePositive P G' :=
    framePositive_of_homotopic hP (hG.trans hG') fun x => hF (u x)
  have hbg (m : SimplexCategory) (x : (nerve Q').obj (op m)) (t : Delta m) :
      G'.base (realizationModelMk (nerve Q') m x t) =
        realizationModelMk (simplicialMonoidClassifyingSpace M) m (g.app _ x) t := by
    rw [hG'b, hGb]
    exact realizationToModel_map g m x t
  have : Finite (PartialOrder.NonemptyFiniteChains (iteratedChainPoset Q r)) := ‹Finite Q'›
  have hconst := homotopic_constant_of_simplicial ι τ hτ hι hu g G' hbg
    (fun x y hy => hG's x y (by rwa [hG'b] at hy)) fun m x f hf => by
      refine hlift m (g.app _ x) f fun t => ?_
      have e1 : (fun v => τ.point m (g.app _ x) t (fiberAt f t v)) =
          fun v => G'.toFun (realizationModelMk (nerve Q') m x t, v) := funext fun v => hf t v
      have h2 := hG'p (realizationModelMk (nerve Q') m x t)
      rw [hbg m x t] at h2
      rw [e1]
      exact h2
  have hu' : MFrame.Homotopic (F.comp u) ((constantFrame τ).comp
      (ContinuousMap.const A PUnit.unit)) := (hG.trans hG').trans hconst
  let v : C(Sphere d, A) := (⟨h.symm, h.symm.continuous⟩ : C(_, A)).comp
    (w.invFun.comp ((⟨e.symm, e.symm.continuous⟩ : C(ChainSpace P₀, _)).comp b))
  have huv : (u.comp v).Homotopic (ContinuousMap.id (Sphere d)) := by
    have hw : (ρ.comp w.invFun).Homotopic (ContinuousMap.id _) := w.right_inv
    have h1 : (u.comp v).Homotopic (a.comp b) := by
      have h2 := (ContinuousMap.Homotopic.refl (a.comp ⟨e, e.continuous⟩)).comp
        (hw.comp (ContinuousMap.Homotopic.refl
          ((⟨e.symm, e.symm.continuous⟩ : C(ChainSpace P₀, _)).comp b)))
      have e1 : u.comp v = (a.comp ⟨e, e.continuous⟩).comp ((ρ.comp w.invFun).comp
          ((⟨e.symm, e.symm.continuous⟩ : C(ChainSpace P₀, _)).comp b)) := by
        refine ContinuousMap.ext fun x => ?_
        change a (e (ρ (h (h.symm (w.invFun (e.symm (b x))))))) =
          a (e (ρ (w.invFun (e.symm (b x)))))
        rw [h.apply_symm_apply]
      have e2 : a.comp b = (a.comp ⟨e, e.continuous⟩).comp ((ContinuousMap.id _).comp
          ((⟨e.symm, e.symm.continuous⟩ : C(ChainSpace P₀, _)).comp b)) := by
        refine ContinuousMap.ext fun x => ?_
        change a (b x) = a (e (e.symm (b x)))
        rw [e.apply_symm_apply]
      rw [e1, e2]
      exact h2
    exact h1.trans ⟨hab⟩
  obtain ⟨K⟩ := huv
  refine ⟨constantFrame τ, h0, ?_⟩
  have h3 : MFrame.Homotopic F (F.comp (u.comp v)) := by
    have h4 := (F.comp_homotopy K).symm
    have e3 : F.comp (ContinuousMap.id (Sphere d)) = F := MFrame.eq_of_toFun fun _ _ => rfl
    rwa [e3] at h4
  exact h3.trans (hu'.comp v)

end Classifying

end Novikov
