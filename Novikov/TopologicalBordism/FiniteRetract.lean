module

public import Novikov.TopologicalBordism.CellAttachment
public import Novikov.StableSmoothing.RealizationComparison
public import Novikov.FiniteOrderRealization
public import OAI.CategoryTheory.Thomason.Simplicial.RealizationCellClosure

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set Topology Convexity
open Novikov.RealizationComparison
open scoped Simplicial

namespace Novikov

def cellSpace (m : ℕ) : Submodule ℝ (Fin (m + 1) → ℝ) :=
  LinearMap.ker (∑ i : Fin (m + 1), LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)

theorem mem_cellSpace {m : ℕ} (v : Fin (m + 1) → ℝ) : v ∈ cellSpace m ↔ ∑ i, v i = 0 := by
  rw [cellSpace, LinearMap.mem_ker, LinearMap.sum_apply]
  rfl

def cellGaugeValue (m : ℕ) (v : cellSpace m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => -((m : ℝ) + 1) * v.1 i

theorem cellGaugeValue_le_iff (m : ℕ) (v : cellSpace m) (c : ℝ) :
    cellGaugeValue m v ≤ c ↔ ∀ i, -((m : ℝ) + 1) * v.1 i ≤ c := by
  unfold cellGaugeValue
  rw [Finset.sup'_le_iff]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

def cellGauge (m : ℕ) : RadialGauge (cellSpace m) where
  μ := cellGaugeValue m
  continuous := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
  smul c v hc := by
    unfold cellGaugeValue
    rw [Finset.mul₀_sup' hc]
    refine Finset.sup'_congr _ rfl fun i _ => ?_
    change -((m : ℝ) + 1) * (c * v.1 i) = c * (-((m : ℝ) + 1) * v.1 i)
    ring
  pos v hv := by
    by_contra h
    have h0 := (cellGaugeValue_le_iff m v 0).mp (not_lt.mp h)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : ∀ i ∈ Finset.univ, 0 ≤ v.1 i := fun i _ => by
      have := h0 i
      nlinarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp ((mem_cellSpace v.1).mp v.2)
    exact hv (Subtype.ext (funext fun i => hz i (Finset.mem_univ i)))

def cellWeights (m : ℕ) (v : cellSpace m) (i : Fin (m + 1)) : ℝ :=
  (max 1 (cellGaugeValue m v))⁻¹ * v.1 i + ((m : ℝ) + 1)⁻¹

theorem cellWeights_nonneg (m : ℕ) (v : cellSpace m) (i : Fin (m + 1)) :
    0 ≤ cellWeights m v i := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) < max 1 (cellGaugeValue m v) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h : -((m : ℝ) + 1) * v.1 i ≤ max 1 (cellGaugeValue m v) :=
    ((cellGaugeValue_le_iff m v _).mp le_rfl i).trans (le_max_right _ _)
  have h2 : -(((m : ℝ) + 1)⁻¹) * max 1 (cellGaugeValue m v) ≤ v.1 i := by
    rw [neg_mul, neg_le, inv_mul_eq_div, le_div_iff₀ hm]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hs.le)
  rw [mul_left_comm, inv_mul_cancel₀ hs.ne', mul_one] at h3
  unfold cellWeights
  linarith

theorem sum_cellWeights (m : ℕ) (v : cellSpace m) : ∑ i, cellWeights m v i = 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold cellWeights
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_cellSpace v.1).mp v.2, mul_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_inv_cancel₀ hm.ne']

def cellPoint (m : ℕ) (v : cellSpace m) : StdSimplex ℝ (Fin (m + 1)) :=
  (radialHomeomorph m).symm ⟨cellWeights m v, cellWeights_nonneg m v, sum_cellWeights m v⟩

theorem cellPoint_weights (m : ℕ) (v : cellSpace m) (i : Fin (m + 1)) :
    (cellPoint m v).weights i = cellWeights m v i :=
  (radialHomeomorph_apply m _ i).symm.trans
    (congrArg (fun z => z.1 i) ((radialHomeomorph m).apply_symm_apply _))

theorem continuous_cellPoint (m : ℕ) : Continuous (cellPoint m) := by
  refine (radialHomeomorph m).symm.continuous.comp (Continuous.subtype_mk
    (continuous_pi fun i => ?_) _)
  have h : Continuous fun v : cellSpace m => max 1 (cellGaugeValue m v) :=
    continuous_const.max (cellGauge m).continuous
  exact ((h.inv₀ fun v => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').mul
    ((continuous_apply i).comp continuous_subtype_val)).add continuous_const

theorem cellWeights_of_le (m : ℕ) (v : cellSpace m) (h : cellGaugeValue m v ≤ 1)
    (i : Fin (m + 1)) : cellWeights m v i = v.1 i + ((m : ℝ) + 1)⁻¹ := by
  unfold cellWeights
  rw [max_eq_left h, inv_one, one_mul]

theorem cellPoint_injective_of_le {m : ℕ} {v w : cellSpace m} (hv : cellGaugeValue m v ≤ 1)
    (hw : cellGaugeValue m w ≤ 1) (h : cellPoint m v = cellPoint m w) : v = w := by
  refine Subtype.ext (funext fun i => ?_)
  have e := congrArg (fun z : StdSimplex ℝ (Fin (m + 1)) => z.weights i) h
  simp only [cellPoint_weights, cellWeights_of_le m v hv, cellWeights_of_le m w hw] at e
  linarith

theorem exists_cellWeights_eq_zero_iff {m : ℕ} {v : cellSpace m} (hv : cellGaugeValue m v ≤ 1) :
    (∃ i, (cellPoint m v).weights i = 0) ↔ cellGaugeValue m v = 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key (i : Fin (m + 1)) : (cellPoint m v).weights i = 0 ↔ -((m : ℝ) + 1) * v.1 i = 1 := by
    rw [cellPoint_weights, cellWeights_of_le m v hv, add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      rw [h, neg_mul_neg, mul_inv_cancel₀ hm.ne']
    · intro h
      refine eq_neg_of_add_eq_zero_left ?_
      have : ((m : ℝ) + 1) * (v.1 i + ((m : ℝ) + 1)⁻¹) = 0 := by
        rw [mul_add, mul_inv_cancel₀ hm.ne']
        linarith
      exact (mul_eq_zero.mp this).resolve_left hm.ne'
  constructor
  · rintro ⟨i, hi⟩
    exact le_antisymm hv (((key i).mp hi).symm.le.trans ((cellGaugeValue_le_iff m v _).mp le_rfl i))
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i => -((m : ℝ) + 1) * v.1 i
    exact ⟨i, (key i).mpr (hi.symm.trans h)⟩

theorem exists_cellPoint_eq (m : ℕ) (t : StdSimplex ℝ (Fin (m + 1))) :
    ∃ v : cellSpace m, cellGaugeValue m v ≤ 1 ∧ cellPoint m v = t := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ht : (fun i => t.weights i) ∈ radialCarrier m := (radialHomeomorph m t).2
  let v : cellSpace m := ⟨fun i => t.weights i - ((m : ℝ) + 1)⁻¹, (mem_cellSpace _).mpr (by
    rw [Finset.sum_sub_distrib, ht.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hm.ne', sub_self])⟩
  have hv : cellGaugeValue m v ≤ 1 := by
    refine (cellGaugeValue_le_iff m v 1).mpr fun i => ?_
    change -((m : ℝ) + 1) * (t.weights i - ((m : ℝ) + 1)⁻¹) ≤ 1
    rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hm.ne']
    have := mul_nonneg hm.le (ht.1 i)
    linarith
  refine ⟨v, hv, (radialHomeomorph m).injective (Subtype.ext (funext fun i => ?_))⟩
  change (cellPoint m v).weights i = t.weights i
  rw [cellPoint_weights, cellWeights_of_le m v hv]
  exact sub_add_cancel _ _

theorem isEuclideanNeighborhoodRetract_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsEuclideanNeighborhoodRetract X :=
  ⟨0, ∅, isOpen_empty, ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩,
    ⟨fun v => v.2.elim, continuous_of_discreteTopology⟩, fun x => isEmptyElim x⟩

theorem IsEuclideanNeighborhoodRetract.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : IsEuclideanNeighborhoodRetract X) :
    IsEuclideanNeighborhoodRetract Y := by
  obtain ⟨N, V, hV, i, r, hr⟩ := h
  refine ⟨N, V, hV, i.comp (e.symm : C(Y, X)), (e : C(X, Y)).comp r, fun y => ?_⟩
  change e (r (i (e.symm y))) = y
  rw [hr, e.apply_symm_apply]

theorem isEuclideanNeighborhoodRetract_attach (m : ℕ) {X Y : SSet.{0}}
    (t : (∂Δ[m] : SSet.{0}) ⟶ X) (r : X ⟶ Y) (b : (Δ[m] : SSet.{0}) ⟶ Y)
    (sq : IsPushout t (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι r b) [Mono r] [Y.Finite]
    (hX : IsEuclideanNeighborhoodRetract (SSet.toTop.obj X)) :
    IsEuclideanNeighborhoodRetract (SSet.toTop.obj Y) := by
  have : T2Space (SSet.toTop.obj Y) :=
    OAI.Thomason.Construction.RealizationPrism.finite_realization_t2Space _
  have : CompactSpace (RealizationModel Y) := realizationModel_compactSpace_of_finite Y
  have : CompactSpace (SSet.toTop.obj Y) :=
    (TopCat.homeoOfIso (realizationModelIso Y).symm).compactSpace
  let ι := (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι
  let l := SSet.toTop.map ι
  let f := SSet.toTop.map b
  let g := SSet.toTop.map r
  let u := SSet.toTop.map t
  have sq' : IsPushout u l g f := sq.map SSet.toTop
  have T : IsPushout ((forget TopCat).map u) ((forget TopCat).map l) ((forget TopCat).map g)
      ((forget TopCat).map f) := sq'.map (forget TopCat)
  have hl : IsClosedEmbedding l := Novikov.realization_mono_closedEmbedding ι
  have hg : IsClosedEmbedding g := Novikov.realization_mono_closedEmbedding r
  have hcomm (a : SSet.toTop.obj (∂Δ[m] : SSet.{0})) : f (l a) = g (u a) :=
    (ConcreteCategory.congr_hom sq'.w a).symm
  have hpull (y : SSet.toTop.obj (Δ[m] : SSet.{0})) (x : SSet.toTop.obj X) (h : g x = f y) :
      ∃ a, u a = x ∧ l a = y := by
    have P := Types.isPullback_of_isPushout T.flip (by exact hl.injective)
    exact Types.exists_of_isPullback P.flip x y h
  have hsplit (y : SSet.toTop.obj Y) : (∃ x, g x = y) ∨ ∃ z, f z = y :=
    Types.eq_or_eq_of_isPushout T y
  have hpre (y : SSet.toTop.obj (Δ[m] : SSet.{0})) (h : f y ∈ range g) : y ∈ range l := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨a, _, ha⟩ := hpull y x hx
    exact ⟨a, ha⟩
  have hinj : InjOn f (range l)ᶜ := by
    classical
    intro y hy y' hy' h
    let φ : SSet.toTop.obj (Δ[m] : SSet.{0}) → Option (SSet.toTop.obj (Δ[m] : SSet.{0})) :=
      fun z => if z ∈ range l then none else some z
    have w : (forget TopCat).map u ≫ TypeCat.ofHom (fun _ => (none : Option _)) =
        (forget TopCat).map l ≫ TypeCat.ofHom φ := by
      apply ConcreteCategory.hom_ext
      intro a
      change none = φ (l a)
      exact (ite_eq_left (mem_range_self a)).symm
    have e (z : SSet.toTop.obj (Δ[m] : SSet.{0})) : (T.desc _ _ w) (f z) = φ z :=
      ConcreteCategory.congr_hom (T.inr_desc _ _ w) z
    have h1 : φ y = φ y' := (e y).symm.trans ((congrArg (T.desc _ _ w) h).trans (e y'))
    simp only [φ, ite_eq_right (show y ∉ range l from hy),
      ite_eq_right (show y' ∉ range l from hy'), Option.some.injEq] at h1
    exact h1
  let h := SimplexCategory.toTopHomeo ⦋m⦌
  let P : C(cellSpace m, SSet.toTop.obj (Δ[m] : SSet.{0})) :=
    ⟨fun v => h.symm (cellPoint m v), h.symm.continuous.comp (continuous_cellPoint m)⟩
  have hP (v : cellSpace m) (hv : cellGaugeValue m v ≤ 1) :
      P v ∈ range l ↔ cellGaugeValue m v = 1 := by
    rw [mem_range_realization_boundary_iff m (P v)]
    change (∃ i, (h (h.symm (cellPoint m v))).weights i = 0) ↔ _
    rw [h.apply_symm_apply]
    exact exists_cellWeights_eq_zero_iff hv
  have hXr : IsEuclideanNeighborhoodRetract (range g) :=
    hX.of_homeomorph hg.isEmbedding.toHomeomorph
  refine isEuclideanNeighborhoodRetract_of_cell (cellGauge m) (range g) hg.isClosed_range hXr
    (f.hom.comp P) (fun v hv => ?_) (fun v w hv hw e => ?_) (fun v hv hm => ?_) (fun y => ?_)
  · obtain ⟨a, ha⟩ := (hP v (le_of_eq hv)).mpr hv
    exact ⟨u a, (hcomm a).symm.trans (congrArg f ha)⟩
  · have hv' : P v ∉ range l := fun c => (ne_of_lt hv) ((hP v hv.le).mp c)
    have hw' : P w ∉ range l := by
      intro c
      obtain ⟨a, ha⟩ := c
      refine hv' (hpre _ ⟨u a, ?_⟩)
      exact (hcomm a).symm.trans ((congrArg f ha).trans e.symm)
    have e' : P v = P w := hinj hv' hw' e
    exact cellPoint_injective_of_le hv.le hw (h.symm.injective e')
  · exact (ne_of_lt hv) ((hP v hv.le).mp (hpre _ hm))
  · rcases hsplit y with ⟨x, hx⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨x, hx⟩
    · obtain ⟨v, hv, e⟩ := exists_cellPoint_eq m (h z)
      refine Or.inr ⟨v, hv, ?_⟩
      change f (h.symm (cellPoint m v)) = y
      rw [e, h.symm_apply_apply, hz]

theorem isEmpty_realization_of_isEmpty (S : SSet.{0}) (h : ∀ n, IsEmpty (S.obj n)) :
    IsEmpty (SSet.toTop.obj S) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨m, x, _, _⟩ := Novikov.realizationActualSimplex_surjective S y
  exact (h _).false x

theorem isEuclideanNeighborhoodRetract_toTop (S : SSet.{0}) [S.Finite] :
    IsEuclideanNeighborhoodRetract (SSet.toTop.obj S) := by
  let P (B : S.Subcomplex) : Set S.N := Set.ofPred fun z => z.simplex ∈ B.obj (op ⦋z.dim⦌)
  have key : ∀ (N : ℕ) (B : S.Subcomplex), (P B).ncard = N →
      IsEuclideanNeighborhoodRetract (SSet.toTop.obj (B : SSet.{0})) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro B hN
      rcases (P B).eq_empty_or_nonempty with he | hne
      · have hB : IsEmpty (SSet.toTop.obj (B : SSet.{0})) := by
          refine isEmpty_realization_of_isEmpty _ fun n => ⟨fun a => ?_⟩
          let v : S.obj (op ⦋0⦌) := S.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a.1
          have hv : v ∈ B.obj (op ⦋0⦌) := B.map _ a.2
          have hnd : v ∈ S.nonDegenerate 0 := by
            rw [SSet.nonDegenerate_zero]
            exact Set.mem_univ _
          have : SSet.N.mk v hnd ∈ P B := hv
          rw [he] at this
          exact this
        exact isEuclideanNeighborhoodRetract_of_isEmpty _
      obtain ⟨z₀, hzB, hmax⟩ := Set.exists_max_image _ (fun z : S.N => z.dim) (Set.toFinite _) hne
      obtain ⟨m, x, hx, rfl⟩ : ∃ (m : ℕ) (x : S _⦋m⦌) (hx : x ∈ S.nonDegenerate m),
          z₀ = SSet.N.mk x hx := ⟨z₀.dim, z₀.simplex, z₀.nonDegenerate, rfl⟩
      change x ∈ B.obj (op ⦋m⦌) at hzB
      let z : S.N := SSet.N.mk x hx
      let A : S.Subcomplex :=
        (⨆ w : {w : S.N // w.simplex ∈ B.obj (op ⦋w.dim⦌) ∧ w ≠ z},
          SSet.Subcomplex.ofSimplex w.1.simplex) ⊔
        SSet.Subcomplex.range ((∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm x)
      have hrange : SSet.Subcomplex.range (SSet.yonedaEquiv.symm x) =
          SSet.Subcomplex.ofSimplex x := by
        rw [SSet.Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
      have hxB : SSet.Subcomplex.ofSimplex x ≤ B := (SSet.Subcomplex.ofSimplex_le_iff _ _).mpr hzB
      have hAB : A ≤ B := by
        refine sup_le (iSup_le fun w => (SSet.Subcomplex.ofSimplex_le_iff _ _).mpr w.2.1) ?_
        refine le_trans ?_ (hrange.le.trans hxB)
        rintro k _ ⟨y, rfl⟩
        exact ⟨y.1, rfl⟩
      have hxA : x ∉ A.obj (op ⦋m⦌) := by
        rintro (h | ⟨y, hy⟩)
        · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
          obtain ⟨⟨w, hwB, hwz⟩, h⟩ := h
          obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff w.simplex x).mp h
          have key : ∀ (k : ℕ) (y : S _⦋k⦌) (hy : y ∈ S.nonDegenerate k) (f : ⦋m⦌ ⟶ ⦋k⦌),
              S.map f.op y = x → k ≤ m → SSet.N.mk y hy = SSet.N.mk x hx := by
            intro k y hy f hf h2
            have : Mono f := S.mono_of_nonDegenerate ⟨x, hx⟩ f y hf
            have h1 : m ≤ k := SimplexCategory.len_le_of_mono f
            obtain rfl : k = m := le_antisymm h2 h1
            obtain rfl := SimplexCategory.eq_id_of_mono f
            change S.map (𝟙 ⦋k⦌).op y = x at hf
            rw [op_id, Functor.map_id_apply] at hf
            subst hf
            rfl
          exact hwz (key w.dim w.simplex w.nonDegenerate f hf (hmax w hwB))
        · have e : S.map (SSet.stdSimplex.objEquiv y.1).op x = x := hy
          have : Mono (SSet.stdSimplex.objEquiv y.1) := S.mono_of_nonDegenerate ⟨x, hx⟩ _ x e
          have h1 := SimplexCategory.eq_id_of_mono (SSet.stdSimplex.objEquiv y.1)
          refine y.2 ?_
          change Function.Surjective (SSet.stdSimplex.objEquiv y.1).toOrderHom
          rw [h1]
          exact Function.surjective_id
      have hsup : A ⊔ SSet.Subcomplex.ofSimplex x = B := by
        refine le_antisymm (sup_le hAB hxB) ?_
        rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
        intro k y hyB
        by_cases h : SSet.N.mk y.1 y.2 = z
        · have e : SSet.Subcomplex.ofSimplex y.1 = SSet.Subcomplex.ofSimplex x :=
            congrArg (fun w : S.N => SSet.Subcomplex.ofSimplex w.simplex) h
          exact Or.inr (e.le _ (SSet.Subcomplex.mem_ofSimplex_obj y.1))
        · refine Or.inl (Or.inl ?_)
          simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨SSet.N.mk y.1 y.2, hyB, h⟩, SSet.Subcomplex.mem_ofSimplex_obj y.1⟩
      have hlt : (P A).ncard < N := by
        rw [← hN]
        refine Set.ncard_lt_ncard ⟨fun w hw => hAB _ hw, fun h => hxA ?_⟩ (Set.toFinite _)
        exact h (show z ∈ P B from hzB)
      have hA := ih _ hlt A rfl
      have ht : SSet.Subcomplex.range
          ((∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm x) ≤ A := le_sup_right
      have hb : SSet.Subcomplex.range (SSet.yonedaEquiv.symm x) ≤
          A ⊔ SSet.Subcomplex.ofSimplex x := hrange.le.trans le_sup_right
      have sq := isPushout_attach S A m x hx hxA ht hb
      have hY := isEuclideanNeighborhoodRetract_attach m _ _ _ sq hA
      exact hsup ▸ hY
  exact (key _ ⊤ rfl).of_homeomorph
    (TopCat.homeoOfIso (SSet.toTop.mapIso (SSet.Subcomplex.topIso S)))

theorem isEuclideanNeighborhoodRetract_realizationModel (S : SSet.{0}) [S.Finite] :
    IsEuclideanNeighborhoodRetract (RealizationModel S) :=
  (isEuclideanNeighborhoodRetract_toTop S).of_homeomorph
    (TopCat.homeoOfIso (realizationModelIso S))

end Novikov
