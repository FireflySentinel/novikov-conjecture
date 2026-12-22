module

public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory Opposite Convexity
open scoped Simplicial unitInterval

namespace Novikov.WallSurgery.Tori

open Novikov.PontryaginDef

variable {d : ℕ}

def nerveBarycenter {n : SimplexCategory} (x : (groupNerve (FreeAbelian d)).obj (op n))
    (t : Weight n) : Torus d :=
  torusMk fun c => ∑ i, t.weights i * ((Multiplicative.toAdd (nervePrefix x i) c : ℤ) : ℝ)

theorem continuous_nerveBarycenter {n : SimplexCategory}
    (x : (groupNerve (FreeAbelian d)).obj (op n)) : Continuous (nerveBarycenter x) :=
  (continuous_torusMk d).comp (continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const)

theorem nerveBarycenter_map {n m : SimplexCategory} (f : n ⟶ m)
    (x : (groupNerve (FreeAbelian d)).obj (op m)) (t : Weight n) :
    nerveBarycenter ((groupNerve (FreeAbelian d)).map f.op x) t =
      nerveBarycenter x (weightMap f t) := by
  funext c
  set p : Fin (m.len + 1) → ℝ := fun j => ((Multiplicative.toAdd (nervePrefix x j) c : ℤ) : ℝ)
    with hp
  have e : ∀ i, ((Multiplicative.toAdd
      (nervePrefix ((groupNerve (FreeAbelian d)).map f.op x) i) c : ℤ) : ℝ) = p (f i) - p (f 0) := by
    intro i
    rw [nervePrefix_map, nerveRatio, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply]
    push_cast
    ring
  have total : ∑ i, t.weights i = 1 := by
    have h := t.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have push : ∑ j, (weightMap f t).weights j * p j = ∑ i, t.weights i * p (f i) := by
    have h : (weightMap f t).weights = Finsupp.mapDomain f t.weights := rfl
    rw [h, ← Finsupp.sum_fintype (Finsupp.mapDomain f t.weights) (fun j a => a * p j)
        (fun _ => zero_mul _),
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  change (((∑ i, t.weights i * ((Multiplicative.toAdd
      (nervePrefix ((groupNerve (FreeAbelian d)).map f.op x) i) c : ℤ) : ℝ) : ℝ)) :
        AddCircle (1 : ℝ)) =
    ((∑ j, (weightMap f t).weights j * p j : ℝ) : AddCircle (1 : ℝ))
  simp only [e, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, total, one_mul, push, AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff 1).2
    ⟨Multiplicative.toAdd (nervePrefix x (f 0)) c, by simp [hp]⟩

def barycenterSimplices (d : ℕ) :
    groupNerve (FreeAbelian d) ⟶ TopCat.toSSet.obj (TopCat.of (Torus d)) where
  app n := TypeCat.ofHom fun x => ((TopCat.of (Torus d)).toSSetObjEquiv n).symm
    ⟨nerveBarycenter x, continuous_nerveBarycenter x⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ((TopCat.of (Torus d)).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun t => ?_
    change (((TopCat.of (Torus d)).toSSetObjEquiv m) (((TopCat.of (Torus d)).toSSetObjEquiv m).symm
        ⟨nerveBarycenter ((groupNerve (FreeAbelian d)).map f x),
          continuous_nerveBarycenter _⟩)) t =
      (((TopCat.of (Torus d)).toSSetObjEquiv m) ((TopCat.toSSet.obj (TopCat.of (Torus d))).map f
        (((TopCat.of (Torus d)).toSSetObjEquiv n).symm
          ⟨nerveBarycenter x, continuous_nerveBarycenter x⟩))) t
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of (Torus d))
      f.unop _ t).symm
    rw [Equiv.apply_symm_apply]
    exact nerveBarycenter_map f.unop x t

def classifyingRetraction (d : ℕ) : C(classifyingSpace (FreeAbelian d), Torus d) :=
  ((sSetTopAdj.homEquiv (groupNerve (FreeAbelian d)) (TopCat.of (Torus d))).symm
    (barycenterSimplices d)).hom

def nervePoint {n : SimplexCategory} (x : (groupNerve (FreeAbelian d)).obj (op n)) :
    C(Weight n, classifyingSpace (FreeAbelian d)) :=
  (classifyingSpace (FreeAbelian d)).toSSetObjEquiv (op n)
    ((sSetTopAdj.unit.app (groupNerve (FreeAbelian d))).app (op n) x)

theorem nervePoint_map {n m : SimplexCategory} (f : n ⟶ m)
    (x : (groupNerve (FreeAbelian d)).obj (op m)) (t : Weight n) :
    nervePoint ((groupNerve (FreeAbelian d)).map f.op x) t = nervePoint x (weightMap f t) := by
  have h := ConcreteCategory.congr_hom
    ((sSetTopAdj.unit.app (groupNerve (FreeAbelian d))).naturality f.op) x
  have h' := congrArg ((classifyingSpace (FreeAbelian d)).toSSetObjEquiv (op n)) h
  exact (DFunLike.congr_fun h' t).trans
    (TopCat.toSSetObjEquiv_naturality_apply f _ t)

theorem classifyingRetraction_nervePoint {n : SimplexCategory}
    (x : (groupNerve (FreeAbelian d)).obj (op n)) (t : Weight n) :
    classifyingRetraction d (nervePoint x t) = nerveBarycenter x t := by
  have h : sSetTopAdj.unit.app (groupNerve (FreeAbelian d)) ≫
      TopCat.toSSet.map ((sSetTopAdj.homEquiv (groupNerve (FreeAbelian d))
        (TopCat.of (Torus d))).symm (barycenterSimplices d)) = barycenterSimplices d := by
    exact (sSetTopAdj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) x
  have h'' := congrArg ((TopCat.of (Torus d)).toSSetObjEquiv (op n)) h'
  have h3 := DFunLike.congr_fun h'' t
  refine h3.trans ?_
  change (((TopCat.of (Torus d)).toSSetObjEquiv (op n)) (((TopCat.of (Torus d)).toSSetObjEquiv
    (op n)).symm ⟨nerveBarycenter x, _⟩)) t = _
  rw [Equiv.apply_symm_apply]
  rfl

def latticeNerve {n : ℕ} (a : Fin (n + 1) → Fin d → ℤ) :
    (groupNerve (FreeAbelian d)).obj (op ⦋n⦌) where
  obj _ := SingleObj.star (FreeAbelian d)
  map {i j} _ := show FreeAbelian d from Multiplicative.ofAdd (a j - a i)
  map_id i := by
    change Multiplicative.ofAdd (a i - a i) = 1
    rw [sub_self, ofAdd_zero]
  map_comp {i j k} _ _ := by
    change Multiplicative.ofAdd (a k - a i) =
      Multiplicative.ofAdd (a k - a j) * Multiplicative.ofAdd (a j - a i)
    rw [← ofAdd_add, sub_add_sub_cancel]

def latticeOrder (F : Finset (Lex (Fin d → ℤ))) {n : ℕ} (h : F.card = n + 1) :
    Fin (n + 1) → Fin d → ℤ :=
  fun i => ofLex (F.orderEmbOfFin h i)

def latticeSimplex {n : ℕ} (F : Finset (Lex (Fin d → ℤ))) (h : F.card = n + 1)
    (w : Lex (Fin d → ℤ) → ℝ) (h0 : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ F, w v = 1) : Weight ⦋n⦌ :=
  { weights := Finsupp.equivFunOnFinite.symm fun i => w (F.orderEmbOfFin h i)
    nonneg := fun i => h0 _
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ i : Fin (n + 1), w (F.orderEmbOfFin h i) = 1
      have e : F = Finset.image (F.orderEmbOfFin h) Finset.univ := by
        convert (Finset.image_orderEmbOfFin_univ F h).symm
      conv_rhs => rw [← h1, e]
      rw [Finset.sum_image fun _ _ _ _ eq => (F.orderEmbOfFin h).injective eq] }

structure LatticeWeight (d : ℕ) where
  weight : Lex (Fin d → ℤ) → ℝ
  nonneg : ∀ v, 0 ≤ weight v

def latticePoint (w : LatticeWeight d) (F : Finset (Lex (Fin d → ℤ))) {n : ℕ} (h : F.card = n + 1)
    (h1 : ∑ v ∈ F, w.weight v = 1) : classifyingSpace (FreeAbelian d) :=
  nervePoint (latticeNerve (latticeOrder F h)) (latticeSimplex F h w.weight w.nonneg h1)

theorem latticePoint_mono (w : LatticeWeight d) {F G : Finset (Lex (Fin d → ℤ))} {m n : ℕ}
    (hF : F.card = m + 1) (hG : G.card = n + 1) (sub : F ⊆ G) (h1 : ∑ v ∈ F, w.weight v = 1)
    (h2 : ∑ v ∈ G, w.weight v = 1) (out : ∀ v ∈ G, v ∉ F → w.weight v = 0) :
    latticePoint w F hF h1 = latticePoint w G hG h2 := by
  have pos : ∀ i : Fin (m + 1), ∃ j : Fin (n + 1), G.orderEmbOfFin hG j = F.orderEmbOfFin hF i := by
    intro i
    have h : F.orderEmbOfFin hF i ∈ range (G.orderEmbOfFin hG) := by
      rw [Finset.range_orderEmbOfFin]
      exact sub (Finset.orderEmbOfFin_mem F hF i)
    exact h
  choose e he using pos
  have mono : Monotone e := fun i j hij => by
    rw [← (G.orderEmbOfFin hG).le_iff_le, he, he]
    exact (F.orderEmbOfFin hF).monotone hij
  set f : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨e, mono⟩ with hf
  have nerve : latticeNerve (latticeOrder F hF) =
      (groupNerve (FreeAbelian d)).map f.op (latticeNerve (latticeOrder G hG)) := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j _ => heq_of_eq ?_
    change Multiplicative.ofAdd (ofLex (F.orderEmbOfFin hF j) - ofLex (F.orderEmbOfFin hF i)) =
      Multiplicative.ofAdd (ofLex (G.orderEmbOfFin hG (e j)) - ofLex (G.orderEmbOfFin hG (e i)))
    rw [he, he]
  have simplex : weightMap f (latticeSimplex F hF w.weight w.nonneg h1) =
      latticeSimplex G hG w.weight w.nonneg h2 := by
    apply StdSimplex.ext
    change Finsupp.mapDomain e (Finsupp.equivFunOnFinite.symm
        fun i => w.weight (F.orderEmbOfFin hF i)) =
      Finsupp.equivFunOnFinite.symm fun j => w.weight (G.orderEmbOfFin hG j)
    have inj : Function.Injective e := fun i j eq => (F.orderEmbOfFin hF).injective (by rw [← he, ← he, eq])
    refine Finsupp.ext fun j => ?_
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      exact (Finsupp.mapDomain_apply_of_injective inj _ _).trans (congrArg w.weight (he i)).symm
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
      refine (out _ (Finset.orderEmbOfFin_mem G hG j) fun mem => hj ?_).symm
      have h : G.orderEmbOfFin hG j ∈ range (F.orderEmbOfFin hF) := by
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i, hi⟩ := h
      exact ⟨i, (G.orderEmbOfFin hG).injective (by rw [he, hi])⟩
  unfold latticePoint
  rw [nerve, nervePoint_map, simplex]

theorem latticePoint_eq (w : LatticeWeight d) {F G : Finset (Lex (Fin d → ℤ))} {m n : ℕ}
    (hF : F.card = m + 1) (hG : G.card = n + 1) (h1 : ∑ v ∈ F, w.weight v = 1)
    (h2 : ∑ v ∈ G, w.weight v = 1) (outF : ∀ v, v ∉ F → w.weight v = 0)
    (outG : ∀ v, v ∉ G → w.weight v = 0) :
    latticePoint w F hF h1 = latticePoint w G hG h2 := by
  have ne : (F ∪ G).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < F.card)).mono Finset.subset_union_left
  obtain ⟨k, hk⟩ : ∃ k, (F ∪ G).card = k + 1 :=
    ⟨(F ∪ G).card - 1, by have := Finset.card_pos.mpr ne; omega⟩
  have h3 : ∑ v ∈ F ∪ G, w.weight v = 1 := by
    rw [← h1]
    exact (Finset.sum_subset Finset.subset_union_left fun v _ hv => outF v hv).symm
  rw [latticePoint_mono w hF hk Finset.subset_union_left h1 h3 fun v _ hv => outF v hv,
    latticePoint_mono w hG hk Finset.subset_union_right h2 h3 fun v _ hv => outG v hv]

def latticeBox (x : Fin d → ℝ) : Finset (Lex (Fin d → ℤ)) :=
  (Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 2) (⌊x i⌋ + 3)).map
    ⟨toLex, toLex.injective⟩

def latticeReal (v : Lex (Fin d → ℤ)) : Fin d → ℝ := fun i => (ofLex v i : ℝ)

def latticeBump (x : Fin d → ℝ) (v : Lex (Fin d → ℤ)) : ℝ := max 0 (1 - ‖x - latticeReal v‖)

theorem mem_latticeBox_iff {x : Fin d → ℝ} {v : Lex (Fin d → ℤ)} :
    v ∈ latticeBox x ↔ ∀ i, ofLex v i ∈ Finset.Icc (⌊x i⌋ - 2) (⌊x i⌋ + 3) := by
  rw [latticeBox, Finset.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Fintype.mem_piFinset.mp hu
  · exact fun h => ⟨ofLex v, Fintype.mem_piFinset.mpr h, rfl⟩

theorem mem_latticeBox {x : Fin d → ℝ} {v : Lex (Fin d → ℤ)} (h : ‖x - latticeReal v‖ < 2) :
    v ∈ latticeBox x := by
  refine mem_latticeBox_iff.mpr fun i => ?_
  have hi : ‖x i - (ofLex v i : ℝ)‖ < 2 := (norm_le_pi_norm (x - latticeReal v) i).trans_lt h
  rw [Real.norm_eq_abs, abs_lt] at hi
  have h1 := Int.floor_le (x i)
  have h2 := Int.lt_floor_add_one (x i)
  rw [Finset.mem_Icc]
  have a : ((⌊x i⌋ - 3 : ℤ) : ℝ) < (ofLex v i : ℝ) := by
    push_cast
    linarith [hi.2]
  have b : (ofLex v i : ℝ) < ((⌊x i⌋ + 4 : ℤ) : ℝ) := by
    push_cast
    linarith [hi.1]
  have a' := Int.cast_lt.mp a
  have b' := Int.cast_lt.mp b
  omega

theorem latticeBump_eq_zero {x : Fin d → ℝ} {v : Lex (Fin d → ℤ)} (h : 1 ≤ ‖x - latticeReal v‖) :
    latticeBump x v = 0 := max_eq_left (by linarith)

def latticeTotal (x : Fin d → ℝ) : ℝ := ∑ v ∈ latticeBox x, latticeBump x v

theorem latticeTotal_pos (x : Fin d → ℝ) : 0 < latticeTotal x := by
  set v : Lex (Fin d → ℤ) := toLex fun i => round (x i) with hv
  have h : ‖x - latticeReal v‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_sub_round (x i)
  have pos : 0 < latticeBump x v := lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 - ‖x - latticeReal v‖)
    (le_max_right _ _)
  exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
    ⟨v, mem_latticeBox (h.trans_lt (by norm_num)), pos⟩

def latticeWeight (x : Fin d → ℝ) : LatticeWeight d :=
  ⟨fun v => latticeBump x v / latticeTotal x,
    fun _ => div_nonneg (le_max_left _ _) (latticeTotal_pos x).le⟩

theorem latticeWeight_eq_zero {x : Fin d → ℝ} {v : Lex (Fin d → ℤ)}
    (h : 1 ≤ ‖x - latticeReal v‖) : (latticeWeight x).weight v = 0 := by
  change latticeBump x v / latticeTotal x = 0
  rw [latticeBump_eq_zero h, zero_div]

theorem latticeWeight_sum (x : Fin d → ℝ) :
    ∑ v ∈ latticeBox x, (latticeWeight x).weight v = 1 := by
  change ∑ v ∈ latticeBox x, latticeBump x v / latticeTotal x = 1
  rw [← Finset.sum_div]
  exact div_self (latticeTotal_pos x).ne'

theorem latticeBox_card (x : Fin d → ℝ) :
    (latticeBox x).card = ((latticeBox x).card - 1) + 1 := by
  have ne : (latticeBox x).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun h => ?_
    have s := latticeWeight_sum x
    rw [h, Finset.sum_empty] at s
    exact zero_ne_one s
  have := Finset.card_pos.mpr ne
  omega

def latticeLift (x : Fin d → ℝ) : classifyingSpace (FreeAbelian d) :=
  latticePoint (latticeWeight x) (latticeBox x) (latticeBox_card x) (latticeWeight_sum x)

theorem mem_latticeBox_of_near {x₀ x : Fin d → ℝ} (hx : x ∈ ball x₀ 1)
    {v : Lex (Fin d → ℤ)} (hv : ‖x - latticeReal v‖ < 1) : v ∈ latticeBox x₀ := by
  refine mem_latticeBox ?_
  have h := norm_sub_le_norm_sub_add_norm_sub x₀ x (latticeReal v)
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx
  linarith

theorem latticeWeight_near {x₀ x : Fin d → ℝ} (hx : x ∈ ball x₀ 1) :
    ∀ v, v ∉ latticeBox x₀ → (latticeWeight x).weight v = 0 := fun _ hv =>
  latticeWeight_eq_zero (not_lt.mp fun c => hv (mem_latticeBox_of_near hx c))

theorem latticeTotal_near {x₀ x : Fin d → ℝ} (hx : x ∈ ball x₀ 1) :
    latticeTotal x = ∑ v ∈ latticeBox x₀, latticeBump x v := by
  have key : ∀ A B : Finset (Lex (Fin d → ℤ)), (∀ v, ‖x - latticeReal v‖ < 1 → v ∈ B) →
      ∑ v ∈ A, latticeBump x v = ∑ v ∈ A ∩ B, latticeBump x v := by
    intro A B h
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hv' => ?_).symm
    exact latticeBump_eq_zero (not_lt.mp fun c => hv' (Finset.mem_inter.mpr ⟨hv, h v c⟩))
  rw [latticeTotal, key (latticeBox x) (latticeBox x₀) fun _ => mem_latticeBox_of_near hx,
    key (latticeBox x₀) (latticeBox x) fun v hv => mem_latticeBox (hv.trans (by norm_num)),
    Finset.inter_comm]

theorem latticeWeight_sum_near {x₀ x : Fin d → ℝ} (hx : x ∈ ball x₀ 1) :
    ∑ v ∈ latticeBox x₀, (latticeWeight x).weight v = 1 := by
  change ∑ v ∈ latticeBox x₀, latticeBump x v / latticeTotal x = 1
  rw [← Finset.sum_div, ← latticeTotal_near hx]
  exact div_self (latticeTotal_pos x).ne'

theorem continuous_latticeBump (v : Lex (Fin d → ℤ)) :
    Continuous fun x : Fin d → ℝ => latticeBump x v :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

theorem continuous_latticeWeight (v : Lex (Fin d → ℤ)) :
    Continuous fun x : Fin d → ℝ => (latticeWeight x).weight v := by
  have total : Continuous (latticeTotal (d := d)) := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have c : Continuous fun x : Fin d → ℝ => ∑ v ∈ latticeBox x₀, latticeBump x v :=
      continuous_finsetSum _ fun v _ => continuous_latticeBump v
    refine c.continuousAt.congr ?_
    filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    exact (latticeTotal_near hx).symm
  exact (continuous_latticeBump v).div total fun x => (latticeTotal_pos x).ne'

theorem continuous_latticeLift : Continuous (latticeLift (d := d)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set G := latticeBox x₀ with hG
  have hc : G.card = (G.card - 1) + 1 := latticeBox_card x₀
  have cont : ContinuousOn (latticeLift (d := d)) (ball x₀ 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (ball x₀ 1).domRestrict latticeLift = fun x : ball x₀ 1 =>
        latticePoint (latticeWeight x.1) G hc (latticeWeight_sum_near x.2) := by
      funext x
      exact latticePoint_eq _ (latticeBox_card x.1) hc (latticeWeight_sum x.1)
        (latticeWeight_sum_near x.2)
        (fun v hv => latticeWeight_eq_zero (not_lt.mp fun c =>
          hv (mem_latticeBox (c.trans (by norm_num))))) (latticeWeight_near x.2)
    rw [e]
    refine (nervePoint _).continuous.comp ?_
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2 ?_
    exact continuous_pi fun i => (continuous_latticeWeight _).comp continuous_subtype_val
  exact cont.continuousAt (ball_mem_nhds x₀ one_pos)

def latticeShift (u : Fin d → ℤ) : Lex (Fin d → ℤ) ↪ Lex (Fin d → ℤ) :=
  (Equiv.addRight (toLex u)).toEmbedding

theorem latticeReal_shift (u : Fin d → ℤ) (v : Lex (Fin d → ℤ)) :
    latticeReal (latticeShift u v) = latticeReal v + fun i => (u i : ℝ) := by
  funext i
  change ((ofLex v i + u i : ℤ) : ℝ) = (ofLex v i : ℝ) + (u i : ℝ)
  push_cast
  ring

theorem latticeBump_shift (x : Fin d → ℝ) (u : Fin d → ℤ) (v : Lex (Fin d → ℤ)) :
    latticeBump (x + fun i => (u i : ℝ)) (latticeShift u v) = latticeBump x v := by
  unfold latticeBump
  rw [latticeReal_shift, add_sub_add_right_eq_sub]

theorem latticeBox_shift (x : Fin d → ℝ) (u : Fin d → ℤ) :
    latticeBox (x + fun i => (u i : ℝ)) = (latticeBox x).map (latticeShift u) := by
  ext v
  obtain ⟨v, rfl⟩ : ∃ w, v = latticeShift u w :=
    ⟨v - toLex u, (sub_add_cancel v (toLex u)).symm⟩
  rw [Finset.mem_map' (latticeShift u), mem_latticeBox_iff, mem_latticeBox_iff]
  refine forall_congr' fun i => ?_
  change ofLex v i + u i ∈ Finset.Icc (⌊x i + (u i : ℝ)⌋ - 2) (⌊x i + (u i : ℝ)⌋ + 3) ↔ _
  rw [Int.floor_add_intCast, Finset.mem_Icc, Finset.mem_Icc]
  omega

theorem latticeWeight_shift (x : Fin d → ℝ) (u : Fin d → ℤ) (v : Lex (Fin d → ℤ)) :
    (latticeWeight (x + fun i => (u i : ℝ))).weight (latticeShift u v) =
      (latticeWeight x).weight v := by
  have total : latticeTotal (x + fun i => (u i : ℝ)) = latticeTotal x := by
    rw [latticeTotal, latticeBox_shift, Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ => latticeBump_shift x u v
  change latticeBump _ (latticeShift u v) / latticeTotal _ = latticeBump x v / latticeTotal x
  rw [latticeBump_shift, total]

theorem latticeLift_add (x : Fin d → ℝ) (u : Fin d → ℤ) :
    latticeLift (x + fun i => (u i : ℝ)) = latticeLift x := by
  set z : Fin d → ℝ := x + fun i => (u i : ℝ) with hz
  set m := (latticeBox x).card - 1 with hm
  have hx : (latticeBox x).card = m + 1 := latticeBox_card x
  have hz' : (latticeBox z).card = m + 1 := by rw [hz, latticeBox_shift, Finset.card_map, hx]
  have order : ∀ i, (latticeBox z).orderEmbOfFin hz' i =
      latticeShift u ((latticeBox x).orderEmbOfFin hx i) := by
    have h := Finset.orderEmbOfFin_unique hz'
      (f := fun i => latticeShift u ((latticeBox x).orderEmbOfFin hx i))
      (fun i => by
        rw [hz, latticeBox_shift, Finset.mem_map' (latticeShift u)]
        exact Finset.orderEmbOfFin_mem _ _ _)
      (fun i j hij => add_lt_add_left (((latticeBox x).orderEmbOfFin hx).strictMono hij) _)
    exact fun i => (congrFun h i).symm
  have e : latticeLift z = latticePoint (latticeWeight z) (latticeBox z) hz'
      (latticeWeight_sum z) :=
    latticePoint_eq _ (latticeBox_card z) hz' _ _
      (fun v hv => latticeWeight_eq_zero (not_lt.mp fun c =>
        hv (mem_latticeBox (c.trans (by norm_num)))))
      (fun v hv => latticeWeight_eq_zero (not_lt.mp fun c =>
        hv (mem_latticeBox (c.trans (by norm_num)))))
  rw [e]
  have nerve : latticeNerve (latticeOrder (latticeBox z) hz') =
      latticeNerve (latticeOrder (latticeBox x) hx) := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j _ => heq_of_eq ?_
    change Multiplicative.ofAdd (ofLex ((latticeBox z).orderEmbOfFin hz' j) -
        ofLex ((latticeBox z).orderEmbOfFin hz' i)) =
      Multiplicative.ofAdd (ofLex ((latticeBox x).orderEmbOfFin hx j) -
        ofLex ((latticeBox x).orderEmbOfFin hx i))
    rw [order, order]
    exact congrArg Multiplicative.ofAdd (add_sub_add_right_eq_sub _ _ _)
  unfold latticeLift latticePoint
  rw [nerve]
  refine congrArg _ ?_
  apply StdSimplex.ext
  refine Finsupp.ext fun i => ?_
  change (latticeWeight z).weight ((latticeBox z).orderEmbOfFin hz' i) =
    (latticeWeight x).weight ((latticeBox x).orderEmbOfFin hx i)
  rw [order, hz, latticeWeight_shift]

def latticeCenter (x : Fin d → ℝ) : Fin d → ℝ :=
  fun c => ∑ v ∈ latticeBox x, (latticeWeight x).weight v * latticeReal v c

theorem classifyingRetraction_latticeLift (x : Fin d → ℝ) :
    classifyingRetraction d (latticeLift x) = torusMk (latticeCenter x) := by
  unfold latticeLift latticePoint
  rw [classifyingRetraction_nervePoint]
  set m := (latticeBox x).card - 1 with hm
  have hx : (latticeBox x).card = m + 1 := latticeBox_card x
  set e := (latticeBox x).orderEmbOfFin hx with he
  set t := latticeSimplex (latticeBox x) hx (latticeWeight x).weight (latticeWeight x).nonneg
    (latticeWeight_sum x) with ht
  funext c
  have total : ∑ i, t.weights i = 1 := by
    have h := t.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have center : ∑ i, t.weights i * (ofLex (e i) c : ℝ) = latticeCenter x c := by
    have image : latticeBox x = Finset.image e Finset.univ := by
      convert (Finset.image_orderEmbOfFin_univ (latticeBox x) hx).symm
    unfold latticeCenter
    conv_rhs => arg 1; rw [image]
    rw [Finset.sum_image fun _ _ _ _ eq => e.injective eq]
    rfl
  have prefix' : ∀ i, ((Multiplicative.toAdd (nervePrefix
      (latticeNerve (latticeOrder (latticeBox x) hx)) i) c : ℤ) : ℝ) =
      (ofLex (e i) c : ℝ) - (ofLex (e 0) c : ℝ) := fun i => by
    change ((ofLex (e i) c - ofLex (e 0) c : ℤ) : ℝ) = _
    push_cast
    ring
  change ((∑ i, t.weights i * ((Multiplicative.toAdd (nervePrefix
      (latticeNerve (latticeOrder (latticeBox x) hx)) i) c : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
    ((latticeCenter x c : ℝ) : AddCircle (1 : ℝ))
  simp only [prefix', mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, total, one_mul, center, AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨ofLex (e 0) c, by simp⟩

theorem continuous_latticeCenter : Continuous (latticeCenter (d := d)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have c : Continuous fun x : Fin d → ℝ => fun c =>
      ∑ v ∈ latticeBox x₀, (latticeWeight x).weight v * latticeReal v c :=
    continuous_pi fun _ => continuous_finsetSum _ fun v _ =>
      (continuous_latticeWeight v).mul continuous_const
  refine c.continuousAt.congr ?_
  filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
  funext c
  have key : ∀ A B : Finset (Lex (Fin d → ℤ)), (∀ v, v ∉ B → (latticeWeight x).weight v = 0) →
      ∑ v ∈ A, (latticeWeight x).weight v * latticeReal v c =
        ∑ v ∈ A ∩ B, (latticeWeight x).weight v * latticeReal v c := by
    intro A B h
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hv' => ?_).symm
    rw [h v fun c => hv' (Finset.mem_inter.mpr ⟨hv, c⟩), zero_mul]
  change _ = ∑ v ∈ latticeBox x, (latticeWeight x).weight v * latticeReal v c
  rw [key (latticeBox x₀) (latticeBox x) fun v hv => latticeWeight_eq_zero (not_lt.mp fun c =>
      hv (mem_latticeBox (c.trans (by norm_num)))),
    key (latticeBox x) (latticeBox x₀) (latticeWeight_near hx), Finset.inter_comm]

theorem latticeCenter_add (x : Fin d → ℝ) (u : Fin d → ℤ) :
    latticeCenter (x + fun i => (u i : ℝ)) = latticeCenter x + fun i => (u i : ℝ) := by
  funext c
  change _ = latticeCenter x c + (u c : ℝ)
  unfold latticeCenter
  rw [latticeBox_shift, Finset.sum_map]
  simp only [latticeWeight_shift, latticeReal_shift, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, latticeWeight_sum, one_mul]

theorem exists_int_of_torusMk_eq {x z : Fin d → ℝ} (h : torusMk x = torusMk z) :
    ∃ u : Fin d → ℤ, z = x + fun i => (u i : ℝ) := by
  have key : ∀ i, ∃ m : ℤ, (m : ℝ) = z i - x i := by
    intro i
    have e : ((z i - x i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun h i).symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 e
    exact ⟨m, by simpa using hm⟩
  choose u hu using key
  refine ⟨u, funext fun i => ?_⟩
  change z i = x i + (u i : ℝ)
  rw [hu]
  ring

def torusMkMap (d : ℕ) : C(Fin d → ℝ, Torus d) := ⟨torusMk, continuous_torusMk d⟩

theorem isQuotientMap_torusMkMap (d : ℕ) : IsQuotientMap (torusMkMap d) :=
  (isOpenQuotientMap_torusMk d).isQuotientMap

theorem factorsThrough_latticeLift (d : ℕ) :
    FactorsThrough (⟨latticeLift, continuous_latticeLift⟩ :
      C(Fin d → ℝ, classifyingSpace (FreeAbelian d))) (torusMkMap d) := fun x z h => by
  obtain ⟨u, rfl⟩ := exists_int_of_torusMk_eq (x := x) (z := z) h
  exact (latticeLift_add x u).symm

def torusClassifying (d : ℕ) : C(Torus d, classifyingSpace (FreeAbelian d)) :=
  (isQuotientMap_torusMkMap d).lift ⟨latticeLift, continuous_latticeLift⟩
    (factorsThrough_latticeLift d)

theorem torusClassifying_torusMk (x : Fin d → ℝ) :
    torusClassifying d (torusMk x) = latticeLift x :=
  DFunLike.congr_fun ((isQuotientMap_torusMkMap d).lift_comp
    ⟨latticeLift, continuous_latticeLift⟩ (factorsThrough_latticeLift d)) x

theorem classifyingRetraction_comp_homotopic (d : ℕ) :
    ((classifyingRetraction d).comp (torusClassifying d)).Homotopic
      (ContinuousMap.id (Torus d)) := by
  set path : unitInterval × (Fin d → ℝ) → Torus d := fun p =>
    torusMk (latticeCenter p.2 + (p.1 : ℝ) • (p.2 - latticeCenter p.2)) with hpath
  have pc : Continuous path :=
    (continuous_torusMk d).comp ((continuous_latticeCenter.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_snd.sub (continuous_latticeCenter.comp continuous_snd))))
  have q : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) (torusMk (n := d))) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusMk d)
  have periodic : ∀ p p' : unitInterval × (Fin d → ℝ),
      Prod.map id torusMk p = Prod.map id torusMk p' → path p = path p' := by
    rintro ⟨s, x⟩ ⟨s', z⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    obtain ⟨u, rfl⟩ := exists_int_of_torusMk_eq h
    change torusMk _ = torusMk _
    funext c
    change ((latticeCenter x c + (s : ℝ) * (x c - latticeCenter x c) : ℝ) : AddCircle (1 : ℝ)) =
      ((latticeCenter (x + fun i => (u i : ℝ)) c + (s : ℝ) *
        ((x c + (u c : ℝ)) - latticeCenter (x + fun i => (u i : ℝ)) c) : ℝ) : AddCircle (1 : ℝ))
    rw [latticeCenter_add]
    change _ = ((latticeCenter x c + (u c : ℝ) + (s : ℝ) *
      ((x c + (u c : ℝ)) - (latticeCenter x c + (u c : ℝ))) : ℝ) : AddCircle (1 : ℝ))
    rw [add_sub_add_right_eq_sub, add_right_comm,
      AddCircle.coe_add _ (_ + _) (u c : ℝ), left_eq_add]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨u c, by simp⟩
  let qm : C(unitInterval × (Fin d → ℝ), unitInterval × Torus d) :=
    ⟨Prod.map id torusMk, continuous_id.prodMap (continuous_torusMk d)⟩
  have hq : IsQuotientMap qm := q.isQuotientMap
  let H : C(unitInterval × Torus d, Torus d) := hq.lift ⟨path, pc⟩ fun a b h => periodic a b h
  have value : ∀ s x, H (s, torusMk x) = path (s, x) := fun s x =>
    DFunLike.congr_fun (hq.lift_comp ⟨path, pc⟩ fun a b h => periodic a b h) (s, x)
  refine ⟨⟨H, fun w => ?_, fun w => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (isOpenQuotientMap_torusMk d).surjective w
    change H (0, torusMk x) = classifyingRetraction d (torusClassifying d (torusMk x))
    rw [value, torusClassifying_torusMk, classifyingRetraction_latticeLift, hpath]
    simp
  · obtain ⟨x, rfl⟩ := (isOpenQuotientMap_torusMk d).surjective w
    change H (1, torusMk x) = torusMk x
    rw [value, hpath]
    simp

end Novikov.WallSurgery.Tori
