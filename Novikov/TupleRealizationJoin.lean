module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Novikov.UniversalBundle
public import Novikov.ClassifyingPullback
public import Novikov.FiniteOrderRealization

@[expose] public section

noncomputable section

open AugmentedSimplexCategory CategoryTheory Convexity Opposite Topology
open scoped Simplicial unitInterval

namespace Novikov

universe u

def tupleJoinLabel {A : Type u} {n m : SimplexCategory}
    (a : (tupleSimplicial A).obj (op n)) (b : (tupleSimplicial A).obj (op m)) :
    (tupleSimplicial A).obj (op (tensorObjOf n m)) :=
  fun i => Fin.append a b (i.cast (Nat.succ_add n.len (m.len + 1)).symm)

@[simp] theorem tupleJoinLabel_inl {A : Type u} {n m : SimplexCategory}
    (a : (tupleSimplicial A).obj (op n)) (b : (tupleSimplicial A).obj (op m)) (i : Fin (n.len + 1)) :
    tupleJoinLabel a b (inl' n m i) = a i := by
  change tupleJoinLabel a b ((inl' n m).toOrderHom i) = a i
  rw [inl'_eval]
  exact Fin.append_left a b i

@[simp] theorem tupleJoinLabel_inr {A : Type u} {n m : SimplexCategory}
    (a : (tupleSimplicial A).obj (op n)) (b : (tupleSimplicial A).obj (op m)) (i : Fin (m.len + 1)) :
    tupleJoinLabel a b (inr' n m i) = b i := by
  change tupleJoinLabel a b ((inr' n m).toOrderHom i) = b i
  rw [inr'_eval]
  exact Fin.append_right a b i

theorem tupleJoin_inl_natural {n m n' m' : SimplexCategory} (f : n ⟶ n') (g : m ⟶ m') :
    inl' n m ≫ tensorHomOf f g = f ≫ inl' n' m' :=
  congrArg WithInitial.down (inl_comp_tensorHom (WithInitial.incl.map f) (WithInitial.incl.map g))

theorem tupleJoin_inr_natural {n m n' m' : SimplexCategory} (f : n ⟶ n') (g : m ⟶ m') :
    inr' n m ≫ tensorHomOf f g = g ≫ inr' n' m' :=
  congrArg WithInitial.down (inr_comp_tensorHom (WithInitial.incl.map f) (WithInitial.incl.map g))

theorem tupleJoinLabel_natural {A : Type u} {n m n' m' : SimplexCategory} (f : n ⟶ n') (g : m ⟶ m')
    (a : (tupleSimplicial A).obj (op n')) (b : (tupleSimplicial A).obj (op m')) :
    (tupleSimplicial A).map (tensorHomOf f g).op (tupleJoinLabel a b) =
      tupleJoinLabel ((tupleSimplicial A).map f.op a) ((tupleSimplicial A).map g.op b) := by
  funext i
  generalize hi : i.cast (Nat.succ_add n.len (m.len + 1)).symm = j
  induction j using Fin.addCases with
  | left j =>
    have he : i = inl' n m j := by
      apply Fin.ext
      rw [show (inl' n m : Fin (n.len + 1) → _) j = (inl' n m).toOrderHom j from rfl,inl'_eval]
      change i.val = j.val
      exact congrArg (fun k : Fin ((n.len+1)+(m.len+1)) => k.val) hi
    subst i
    change tupleJoinLabel a b ((inl' n m ≫ tensorHomOf f g) j) = tupleJoinLabel (a ∘ ⇑f) (b ∘ ⇑g) (inl' n m j)
    rw [tupleJoin_inl_natural]
    exact (tupleJoinLabel_inl a b (f j)).trans (tupleJoinLabel_inl (a ∘ ⇑f) (b ∘ ⇑g) j).symm
  | right j =>
    have he : i = inr' n m j := by
      apply Fin.ext
      rw [show (inr' n m : Fin (m.len + 1) → _) j = (inr' n m).toOrderHom j from rfl,inr'_eval]
      change i.val = n.len+1+j.val
      exact congrArg (fun k : Fin ((n.len+1)+(m.len+1)) => k.val) hi
    subst i
    change tupleJoinLabel a b ((inr' n m ≫ tensorHomOf f g) j) = tupleJoinLabel (a ∘ ⇑f) (b ∘ ⇑g) (inr' n m j)
    rw [tupleJoin_inr_natural]
    exact (tupleJoinLabel_inr a b (g j)).trans (tupleJoinLabel_inr (a ∘ ⇑f) (b ∘ ⇑g) j).symm

def tupleJoinWeight {n m : SimplexCategory} (r : unitInterval) (t : SimplexWeight n) (s : SimplexWeight m) :
    SimplexWeight (tensorObjOf n m) :=
  convexCombPair (1-r.val) r.val (sub_nonneg.mpr r.property.2) r.property.1 (by ring)
    (t.map (inl' n m)) (s.map (inr' n m))

theorem tupleJoinWeight_natural {n m n' m' : SimplexCategory} (f : n ⟶ n') (g : m ⟶ m')
    (r : unitInterval) (t : SimplexWeight n) (s : SimplexWeight m) :
    (tupleJoinWeight r t s).map (tensorHomOf f g) = tupleJoinWeight r (t.map f) (s.map g) := by
  unfold tupleJoinWeight
  rw [(StdSimplex.isAffineMap_map ℝ (tensorHomOf f g)).map_convexCombPair]
  have hl : (tensorHomOf f g : _ → _) ∘ ⇑(inl' n m) = ⇑(inl' n m ≫ tensorHomOf f g) := rfl
  have hr : (tensorHomOf f g : _ → _) ∘ ⇑(inr' n m) = ⇑(inr' n m ≫ tensorHomOf f g) := rfl
  rw [← StdSimplex.map_comp,← StdSimplex.map_comp,hl,hr,tupleJoin_inl_natural,tupleJoin_inr_natural]
  simp only [show ⇑(f ≫ inl' n' m') = ⇑(inl' n' m') ∘ ⇑f from rfl,
    show ⇑(g ≫ inr' n' m') = ⇑(inr' n' m') ∘ ⇑g from rfl,StdSimplex.map_comp]

def tupleJoinRaw {A : Type u} (r : unitInterval) (a b : RealizationRaw (tupleSimplicial A)) :
    RealizationModel (tupleSimplicial A) :=
  realizationModelMk (tupleSimplicial A) (tensorObjOf a.1 b.1)
    (tupleJoinLabel a.2.1 b.2.1) (tupleJoinWeight r a.2.2 b.2.2)

theorem tupleJoinRaw_left_relation {A : Type u} (r : unitInterval)
    {a a' : RealizationRaw (tupleSimplicial A)} (b : RealizationRaw (tupleSimplicial A))
    (h : RealizationRelation (tupleSimplicial A) a a') : tupleJoinRaw r a b = tupleJoinRaw r a' b := by
  cases h with
  | @step n n' f a t =>
    obtain ⟨m,b,s⟩ := b
    have hlabel : (tupleSimplicial A).map (tensorHomOf f (𝟙 m)).op (tupleJoinLabel a b) =
        tupleJoinLabel ((tupleSimplicial A).map f.op a) b := tupleJoinLabel_natural f (𝟙 m) a b
    have hweight := tupleJoinWeight_natural f (𝟙 m) r t s
    rw [show s.map (𝟙 m : m ⟶ m) = s from StdSimplex.map_id s] at hweight
    change realizationModelMk (tupleSimplicial A) _
        (tupleJoinLabel ((tupleSimplicial A).map f.op a) b) (tupleJoinWeight r t s) =
      realizationModelMk (tupleSimplicial A) _ (tupleJoinLabel a b) (tupleJoinWeight r (t.map f) s)
    rw [← hlabel, ← hweight]
    exact Quot.sound (RealizationRelation.step (tensorHomOf f (𝟙 m)) (tupleJoinLabel a b) _)

theorem tupleJoinRaw_right_relation {A : Type u} (r : unitInterval)
    (a : RealizationRaw (tupleSimplicial A)) {b b' : RealizationRaw (tupleSimplicial A)}
    (h : RealizationRelation (tupleSimplicial A) b b') : tupleJoinRaw r a b = tupleJoinRaw r a b' := by
  cases h with
  | @step m m' f b s =>
    obtain ⟨n,a,t⟩ := a
    have hlabel : (tupleSimplicial A).map (tensorHomOf (𝟙 n) f).op (tupleJoinLabel a b) =
        tupleJoinLabel a ((tupleSimplicial A).map f.op b) := tupleJoinLabel_natural (𝟙 n) f a b
    have hweight := tupleJoinWeight_natural (𝟙 n) f r t s
    rw [show t.map (𝟙 n : n ⟶ n) = t from StdSimplex.map_id t] at hweight
    change realizationModelMk (tupleSimplicial A) _
        (tupleJoinLabel a ((tupleSimplicial A).map f.op b)) (tupleJoinWeight r t s) =
      realizationModelMk (tupleSimplicial A) _ (tupleJoinLabel a b) (tupleJoinWeight r t (s.map f))
    rw [← hlabel, ← hweight]
    exact Quot.sound (RealizationRelation.step (tensorHomOf (𝟙 n) f) (tupleJoinLabel a b) _)

def tupleJoin {A : Type u} (r : unitInterval) (x y : RealizationModel (tupleSimplicial A)) :
    RealizationModel (tupleSimplicial A) :=
  Quot.liftOn₂ x y (tupleJoinRaw r)
    (fun a _ _ h => tupleJoinRaw_right_relation r a h)
    (fun _ _ b h => tupleJoinRaw_left_relation r b h)

@[simp]
theorem tupleJoin_zero {A : Type u} (x y : RealizationModel (tupleSimplicial A)) : tupleJoin 0 x y = x := by
  obtain ⟨⟨n,a,t⟩,rfl⟩ := Quot.mk_surjective x
  obtain ⟨⟨m,b,s⟩,rfl⟩ := Quot.mk_surjective y
  have ht : tupleJoinWeight 0 t s = t.map (inl' n m) := by
    apply StdSimplex.ext
    simp [tupleJoinWeight]
  have ha : (tupleSimplicial A).map (inl' n m).op (tupleJoinLabel a b) = a :=
    funext (tupleJoinLabel_inl a b)
  change realizationModelMk (tupleSimplicial A) _ (tupleJoinLabel a b) (tupleJoinWeight 0 t s) =
    realizationModelMk (tupleSimplicial A) n a t
  rw [ht]
  exact (Quot.sound (RealizationRelation.step (inl' n m) (tupleJoinLabel a b) t)).symm.trans
    (congrArg (fun c => realizationModelMk (tupleSimplicial A) n c t) ha)

@[simp]
theorem tupleJoin_one {A : Type u} (x y : RealizationModel (tupleSimplicial A)) : tupleJoin 1 x y = y := by
  obtain ⟨⟨n,a,t⟩,rfl⟩ := Quot.mk_surjective x
  obtain ⟨⟨m,b,s⟩,rfl⟩ := Quot.mk_surjective y
  have hs : tupleJoinWeight 1 t s = s.map (inr' n m) := by
    apply StdSimplex.ext
    simp [tupleJoinWeight]
  have hb : (tupleSimplicial A).map (inr' n m).op (tupleJoinLabel a b) = b :=
    funext (tupleJoinLabel_inr a b)
  change realizationModelMk (tupleSimplicial A) _ (tupleJoinLabel a b) (tupleJoinWeight 1 t s) =
    realizationModelMk (tupleSimplicial A) m b s
  rw [hs]
  exact (Quot.sound (RealizationRelation.step (inr' n m) (tupleJoinLabel a b) s)).symm.trans
    (congrArg (fun c => realizationModelMk (tupleSimplicial A) m c s) hb)

private theorem tupleJoinWeight_continuous (n m : SimplexCategory) :
    Continuous (fun p : SimplexWeight n × (unitInterval × SimplexWeight m) =>
      tupleJoinWeight p.2.1 p.1 p.2.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun p : SimplexWeight n × (unitInterval × SimplexWeight m) =>
    (tupleJoinWeight p.2.1 p.1 p.2.2).weights i)
  simp only [tupleJoinWeight, StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hr : Continuous (fun p : SimplexWeight n × (unitInterval × SimplexWeight m) => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hL : Continuous (fun p : SimplexWeight n × (unitInterval × SimplexWeight m) =>
      (p.1.map (inl' n m)).weights i) := (StdSimplex.continuous_weights_apply ℝ i).comp
    ((StdSimplex.continuous_map (R:=ℝ) (inl' n m)).comp continuous_fst)
  have hR : Continuous (fun p : SimplexWeight n × (unitInterval × SimplexWeight m) =>
      (p.2.2.map (inr' n m)).weights i) := (StdSimplex.continuous_weights_apply ℝ i).comp
    ((StdSimplex.continuous_map (R:=ℝ) (inr' n m)).comp (continuous_snd.comp continuous_snd))
  exact ((continuous_const.sub hr).mul hL).add (hr.mul hR)

theorem tupleJoin_continuous_simplex {A : Type u} (m : SimplexCategory) (b : (tupleSimplicial A).obj (op m)) :
    Continuous (fun p : RealizationModel (tupleSimplicial A) × (unitInterval × SimplexWeight m) =>
      tupleJoin p.2.1 p.1 (realizationModelMk (tupleSimplicial A) m b p.2.2)) := by
  let : T2Space (SimplexWeight m) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply isQuotientMap_quot_mk.continuous_lift_prod_left
  change Continuous (fun p : (Σ n : SimplexCategory, Σ _ : (tupleSimplicial A).obj (op n), SimplexWeight n) ×
      (unitInterval × SimplexWeight m) => tupleJoinRaw p.2.1 p.1 (realizationRawMk (tupleSimplicial A) m b p.2.2))
  apply (Homeomorph.sigmaProdDistrib (Y:=unitInterval × SimplexWeight m)).symm.comp_continuous_iff'.mp
  rw [continuous_sigma_iff]
  intro n
  apply (Homeomorph.sigmaProdDistrib (Y:=unitInterval × SimplexWeight m)).symm.comp_continuous_iff'.mp
  rw [continuous_sigma_iff]
  intro a
  exact (realizationModelSimplex (tupleSimplicial A) (tensorObjOf n m) (tupleJoinLabel a b)).continuous.comp
    (tupleJoinWeight_continuous n m)

theorem tupleJoin_continuous_finiteOrderNerve {A P : Type u} [PartialOrder P] [Finite P]
    (F : nerve P ⟶ tupleSimplicial A) :
    Continuous (fun p : RealizationModel (tupleSimplicial A) × (unitInterval × RealizationModel (nerve P)) =>
      tupleJoin p.2.1 p.1 (realizationModelMap F p.2.2)) := by
  let : SSet.Finite (nerve P) := finiteOrderNerve_finite P
  let : T2Space (StdSimplex ℝ P) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).t2Space
  let : T2Space (RealizationModel (nerve P)) := (orderNerveWeightsHomeomorph P).isEmbedding.t2Space
  let E := RealizationModel (tupleSimplicial A) × (unitInterval × RealizationModel (nerve P))
  let g (p : E) := tupleJoin p.2.1 p.1 (realizationModelMap F p.2.2)
  let simplex (a : (nerve P).N) := realizationModelSimplex (nerve P) ⦋a.dim⦌ a.simplex
  have hsimplex (a : (nerve P).N) : IsClosedEmbedding (simplex a) := by
    apply (simplex a).continuous.isClosedEmbedding
    intro s t hst
    have hweights := congrArg (fun z => (orderNerveWeights P z).val) hst
    change s.map a.simplex.obj = t.map a.simplex.obj at hweights
    have hinj := (PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mp a.nonDegenerate
    apply StdSimplex.ext
    ext i
    simpa only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hinj] using
      congrArg (fun w : StdSimplex ℝ P => w.weights (a.simplex.obj i)) hweights
  let S (a : (nerve P).N) : Set E := (fun p => p.2.2) ⁻¹' Set.range (simplex a)
  have hcover : (⋃ a, S a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨a,t,_,ht⟩ := orderNerve_positive_representation P p.2.2
    exact Set.mem_iUnion.mpr ⟨a,⟨t,ht⟩⟩
  change Continuous g
  apply (locallyFinite_of_finite S).continuous hcover
  · intro a
    exact (hsimplex a).isClosed_range.preimage (continuous_snd.comp continuous_snd)
  · intro a
    apply continuousOn_iff_continuous_domRestrict.mpr
    let e := (hsimplex a).isEmbedding.toHomeomorph
    let t (z : S a) := e.symm ⟨z.val.2.2,z.property⟩
    have ht : Continuous t := e.symm.continuous.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    let d (z : S a) : RealizationModel (tupleSimplicial A) × (unitInterval × SimplexWeight ⦋a.dim⦌) :=
      (z.val.1,(z.val.2.1,t z))
    have hd : Continuous d := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk ht)
    let h := fun p : RealizationModel (tupleSimplicial A) × (unitInterval × SimplexWeight ⦋a.dim⦌) =>
      tupleJoin p.2.1 p.1 (realizationModelMk (tupleSimplicial A) ⦋a.dim⦌ (F.app _ a.simplex) p.2.2)
    have hgd : (S a).domRestrict g = h ∘ d := by
      funext z
      have hz : simplex a (t z) = z.val.2.2 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨z.val.2.2,z.property⟩)
      exact congrArg (fun x => tupleJoin z.val.2.1 z.val.1 (realizationModelMap F x)) hz.symm
    rw [hgd]
    exact (tupleJoin_continuous_simplex _ (F.app _ a.simplex)).comp hd

theorem tupleJoin_map {A B : Type u} (f : A → B) (r : unitInterval)
    (x y : RealizationModel (tupleSimplicial A)) :
    realizationModelMap (tupleSimplicialMap f) (tupleJoin r x y) =
      tupleJoin r (realizationModelMap (tupleSimplicialMap f) x) (realizationModelMap (tupleSimplicialMap f) y) := by
  obtain ⟨⟨n,a,t⟩,rfl⟩ := Quot.mk_surjective x
  obtain ⟨⟨m,b,s⟩,rfl⟩ := Quot.mk_surjective y
  change realizationModelMk (tupleSimplicial B) _ (f ∘ tupleJoinLabel a b) (tupleJoinWeight r t s) =
    realizationModelMk (tupleSimplicial B) _ (tupleJoinLabel (f ∘ a) (f ∘ b)) (tupleJoinWeight r t s)
  apply congrArg (fun c => realizationModelMk (tupleSimplicial B) _ c (tupleJoinWeight r t s))
  have h (j : Fin ((n.len+1)+(m.len+1))) :
      f (Fin.append a b j) = Fin.append (f ∘ a) (f ∘ b) j := by
    induction j using Fin.addCases with
    | left j => exact (congrArg f (Fin.append_left a b j)).trans (Fin.append_left (f ∘ a) (f ∘ b) j).symm
    | right j => exact (congrArg f (Fin.append_right a b j)).trans (Fin.append_right (f ∘ a) (f ∘ b) j).symm
  funext i
  exact h (i.cast (Nat.succ_add n.len (m.len + 1)).symm)

theorem tupleJoin_smul {G : Type u} [Group G] (g : G) (r : unitInterval) (x y : UniversalGroupSpace G) :
    g • tupleJoin r x y = tupleJoin r (g • x) (g • y) :=
  tupleJoin_map (fun a => a * g⁻¹) r x y

def classifyingHomotopy_of_equivariantTupleJoin {G : Type u} [Group G] {X : TopCat.{u}}
    (f f' : X ⟶ classifyingSpace G) (lift : C(ClassifyingCover f, UniversalGroupSpace G))
    (hlift : ∀ z, universalGroupProjection G (lift z) = classifyingModelMap f' z.val.1)
    (hequiv : ∀ g z, lift (classifyingCoverTranslate f g z) = g • lift z)
    (hcont : Continuous (fun p : unitInterval × ClassifyingCover f => tupleJoin p.1 p.2.val.2 (lift p.2))) :
    ContinuousMap.Homotopy f.hom f'.hom := by
  let cover : ClassifyingCover f → X := classifyingCoverFirst f
  have hcover : Function.Surjective cover := by
    intro x
    obtain ⟨z,hz⟩ := (universalGroupProjection_quotientMap G).surjective (classifyingModelMap f x)
    exact ⟨⟨(x,z),hz.symm⟩,rfl⟩
  let pick (x : X) := (hcover x).choose
  have hpick (x : X) : (pick x).val.1 = x := (hcover x).choose_spec
  let q : unitInterval × ClassifyingCover f → unitInterval × X := Prod.map id cover
  have hq : IsQuotientMap q :=
    (IsOpenMap.id.prodMap (classifyingCover_isCoveringMap f).isOpenMap).isQuotientMap
      (continuous_id.prodMap (classifyingCoverFirst f).hom.continuous)
      (fun p => ⟨(p.1,pick p.2),Prod.ext rfl (hpick p.2)⟩)
  let H (p : unitInterval × X) : classifyingSpace G :=
    realizationFromModel (groupNerve G)
      (universalGroupProjection G (tupleJoin p.1 (pick p.2).val.2 (lift (pick p.2))))
  have hH (p : unitInterval × ClassifyingCover f) : H (q p) =
      realizationFromModel (groupNerve G) (universalGroupProjection G (tupleJoin p.1 p.2.val.2 (lift p.2))) := by
    let z := pick p.2.val.1
    have hproj : universalGroupProjection G z.val.2 = universalGroupProjection G p.2.val.2 :=
      z.property.symm.trans ((congrArg (classifyingModelMap f) (hpick p.2.val.1)).trans p.2.property)
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp ((universalGroupProjection_fiber _ _).mp hproj)
    have htranslate : classifyingCoverTranslate f g p.2 = z :=
      Subtype.ext (Prod.ext (hpick p.2.val.1).symm hg)
    have hliftTranslate : lift z = g • lift p.2 := (congrArg lift htranslate).symm.trans (hequiv g p.2)
    change realizationFromModel (groupNerve G) (universalGroupProjection G (tupleJoin p.1 z.val.2 (lift z))) = _
    rw [← hg, hliftTranslate, ← tupleJoin_smul, universalGroupProjection_smul]
  refine { toFun := H, continuous_toFun := hq.continuous_iff.mpr ?_, map_zero_left := ?_, map_one_left := ?_ }
  · change Continuous (fun p => H (q p))
    simp only [hH]
    exact (realizationFromModel (groupNerve G)).hom.continuous.comp
      ((universalGroupProjection_quotientMap G).continuous.comp hcont)
  · intro x
    change realizationFromModel (groupNerve G)
      (universalGroupProjection G (tupleJoin 0 (pick x).val.2 (lift (pick x)))) = f x
    have hz : universalGroupProjection G (pick x).val.2 = classifyingModelMap f x :=
      (pick x).property.symm.trans (congrArg (classifyingModelMap f) (hpick x))
    rw [tupleJoin_zero, hz]
    exact ConcreteCategory.congr_hom (realizationFromModel_toModel (groupNerve G)) (f x)
  · intro x
    change realizationFromModel (groupNerve G)
      (universalGroupProjection G (tupleJoin 1 (pick x).val.2 (lift (pick x)))) = f' x
    rw [tupleJoin_one, hlift, hpick]
    exact ConcreteCategory.congr_hom (realizationFromModel_toModel (groupNerve G)) (f' x)

end Novikov
