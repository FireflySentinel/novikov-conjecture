module

public import Novikov.RealizationModel
public import Novikov.WallSurgery.Tori.Basic
public import NovikovDefinitions.HigherSignature
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section

open Set Function Topology CategoryTheory Opposite Convexity
open scoped unitInterval Simplicial

namespace Novikov.WallSurgery.Tori

variable {n m : ℕ}

abbrev abelianNerve (n : ℕ) : SSet.{0} := nerve (SingleObj (FreeAbelian n))

def vertexSimplex (a : Fin (m + 1) → Fin n → ℤ) : (abelianNerve n).obj (op ⦋m⦌) :=
  { obj := fun _ => SingleObj.star _
    map := fun {i j} _ => Multiplicative.ofAdd (a j - a i)
    map_id := fun i => congrArg Multiplicative.ofAdd (sub_self (a i))
    map_comp := fun {i j k} _ _ => by
      change Multiplicative.ofAdd (a k - a i) =
        Multiplicative.ofAdd (a k - a j) * Multiplicative.ofAdd (a j - a i)
      rw [← ofAdd_add, sub_add_sub_cancel] }

theorem vertexSimplex_map {p : ℕ} (f : ⦋p⦌ ⟶ ⦋m⦌) (a : Fin (m + 1) → Fin n → ℤ) :
    (abelianNerve n).map f.op (vertexSimplex a) = vertexSimplex (a ∘ f.toOrderHom) := rfl

theorem vertexSimplex_congr {a b : Fin (m + 1) → Fin n → ℤ} (c : Fin n → ℤ)
    (h : ∀ i, a i = b i + c) : vertexSimplex a = vertexSimplex b := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j _ => ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  refine congrArg Multiplicative.ofAdd (?_ : a j - a i = b j - b i)
  rw [h i, h j, add_sub_add_right_eq_sub]

theorem realizationModelMk_step {p : ℕ} (f : ⦋p⦌ ⟶ ⦋m⦌) (x : (abelianNerve n).obj (op ⦋m⦌))
    (t : StdSimplex ℝ (Fin (p + 1))) :
    realizationModelMk (abelianNerve n) ⦋p⦌ ((abelianNerve n).map f.op x) t =
      realizationModelMk (abelianNerve n) ⦋m⦌ x (StdSimplex.map f.toOrderHom t) :=
  Quot.sound (RealizationRelation.step f x t)

theorem realizationModelMk_vertex_congr (a b : Fin (m + 1) → Fin n → ℤ) (c : Fin n → ℤ)
    (w : StdSimplex ℝ (Fin (m + 1))) (h : ∀ i, w.weights i ≠ 0 → a i = b i + c) :
    realizationModelMk (abelianNerve n) ⦋m⦌ (vertexSimplex a) w =
      realizationModelMk (abelianNerve n) ⦋m⦌ (vertexSimplex b) w := by
  set s := w.weights.support with hs
  have hne : s.Nonempty := w.support_weights_nonempty
  obtain ⟨p, hp⟩ : ∃ p, s.card = p + 1 := ⟨s.card - 1, by
    have := hne.card_pos
    omega⟩
  let e : Fin (p + 1) →o Fin (m + 1) := OrderEmbedding.toOrderHom (s.orderEmbOfFin hp)
  have he : range e = (s : Set (Fin (m + 1))) := s.range_orderEmbOfFin hp
  have hei : Function.Injective e := (s.orderEmbOfFin hp).injective
  let v : StdSimplex ℝ (Fin (p + 1)) :=
    { weights := w.weights.comapDomain e hei.injOn
      nonneg := fun i => w.weights_nonneg (e i)
      total := by
        have h₁ : (w.weights.comapDomain e hei.injOn).mapDomain e = w.weights :=
          Finsupp.mapDomain_comapDomain e hei _ (by rw [he, hs])
        have h₂ := Finsupp.sum_mapDomain_index (s := w.weights.comapDomain e hei.injOn) (f := e)
          (h := fun _ (r : ℝ) => r) (fun _ => rfl) (fun _ _ _ => rfl)
        rw [h₁] at h₂
        rw [← h₂]
        exact w.total }
  have hv : StdSimplex.map e v = w := by
    refine StdSimplex.ext ?_
    exact Finsupp.mapDomain_comapDomain e hei _ (by rw [he, hs])
  let f : ⦋p⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk e
  have key (a : Fin (m + 1) → Fin n → ℤ) :
      realizationModelMk (abelianNerve n) ⦋m⦌ (vertexSimplex a) w =
        realizationModelMk (abelianNerve n) ⦋p⦌ (vertexSimplex (a ∘ e)) v := by
    rw [← hv]
    exact (realizationModelMk_step f (vertexSimplex a) v).symm
  rw [key a, key b, vertexSimplex_congr (a := a ∘ e) (b := b ∘ e) c fun i => h _ ?_]
  have : e i ∈ (s : Set (Fin (m + 1))) := he ▸ mem_range_self i
  exact Finsupp.mem_support_iff.1 this

def nerveVertex {p : ℕ} (x : (abelianNerve n).obj (op ⦋p⦌)) (k : Fin (p + 1)) : Fin n → ℤ :=
  Multiplicative.toAdd (x.map (homOfLE (Fin.zero_le k)) : FreeAbelian n)

theorem nerveVertex_map {p q : ℕ} (f : ⦋p⦌ ⟶ ⦋q⦌) (x : (abelianNerve n).obj (op ⦋q⦌))
    (k : Fin (p + 1)) :
    nerveVertex ((abelianNerve n).map f.op x) k =
      nerveVertex x (f.toOrderHom k) - nerveVertex x (f.toOrderHom 0) := by
  have h := x.map_comp (homOfLE (Fin.zero_le (f.toOrderHom 0)))
    (homOfLE (f.toOrderHom.monotone (Fin.zero_le k)))
  exact eq_sub_of_add_eq (congrArg Multiplicative.toAdd h).symm

theorem nerveVertex_vertexSimplex (a : Fin (m + 1) → Fin n → ℤ) (k : Fin (m + 1)) :
    nerveVertex (vertexSimplex a) k = a k - a 0 := rfl

def torusOfRaw (r : RealizationRaw (abelianNerve n)) : Torus n :=
  torusMk fun i => ∑ k, r.2.2.weights k * (nerveVertex r.2.1 k i : ℝ)

theorem torusOfRaw_rel (a b : RealizationRaw (abelianNerve n))
    (h : RealizationRelation (abelianNerve n) a b) : torusOfRaw a = torusOfRaw b := by
  cases h with
  | @step p q f x t =>
    induction p using SimplexCategory.rec with | _ p
    induction q using SimplexCategory.rec with | _ q
    funext i
    have e : ∑ k, (StdSimplex.map f.toOrderHom t).weights k * (nerveVertex x k i : ℝ) =
        ∑ k, t.weights k * (nerveVertex x (f.toOrderHom k) i : ℝ) := by
      rw [← Finsupp.sum_fintype (StdSimplex.map f.toOrderHom t).weights
          (fun k r => r * (nerveVertex x k i : ℝ)) (fun _ => zero_mul _),
        ← Finsupp.sum_fintype t.weights
          (fun k r => r * (nerveVertex x (f.toOrderHom k) i : ℝ)) (fun _ => zero_mul _)]
      exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
    have e' : ∑ k, t.weights k * (nerveVertex ((abelianNerve n).map f.op x) k i : ℝ) =
        (∑ k, t.weights k * (nerveVertex x (f.toOrderHom k) i : ℝ)) -
          (nerveVertex x (f.toOrderHom 0) i : ℝ) := by
      simp only [nerveVertex_map, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      rw [t.total_of_fintype, one_mul]
    change ((∑ k, t.weights k * (nerveVertex ((abelianNerve n).map f.op x) k i : ℝ) : ℝ) :
        AddCircle (1 : ℝ)) =
      ((∑ k, (StdSimplex.map f.toOrderHom t).weights k * (nerveVertex x k i : ℝ) : ℝ) :
        AddCircle (1 : ℝ))
    rw [e, e', AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨nerveVertex x (f.toOrderHom 0) i, zsmul_one _⟩

def nerveTorusMap (n : ℕ) : C(RealizationModel (abelianNerve n), Torus n) :=
  ⟨Quot.lift torusOfRaw torusOfRaw_rel, isQuotientMap_quot_mk.continuous_iff.2 (by
    change Continuous (fun r : Σ p : SimplexCategory,
      Σ _ : (abelianNerve n).obj (op p), StdSimplex ℝ (Fin (p.len + 1)) => torusOfRaw r)
    rw [continuous_sigma_iff]
    intro p
    rw [continuous_sigma_iff]
    intro x
    change Continuous fun t : StdSimplex ℝ (Fin (p.len + 1)) =>
      torusMk fun i => ∑ k, t.weights k * (nerveVertex x k i : ℝ)
    have hk (k : Fin (p.len + 1)) :
        Continuous fun t : StdSimplex ℝ (Fin (p.len + 1)) => t.weights k :=
      StdSimplex.continuous_weights_apply ℝ k
    have hs (i : Fin n) : Continuous fun t : StdSimplex ℝ (Fin (p.len + 1)) =>
        ∑ k, t.weights k * (nerveVertex x k i : ℝ) :=
      continuous_finsetSum Finset.univ fun k _ => (hk k).mul continuous_const
    exact (continuous_torusMk n).comp (continuous_pi hs))⟩

def sortedLevels (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) : Fin (n + 2) → ℝ :=
  Fin.cons 1 (Fin.snoc (α := fun _ => ℝ) (fun k => (t (ρ k) : ℝ)) 0)

def cubePiece (ρ : Equiv.Perm (Fin n)) : Set (Fin n → I) :=
  {t | ∀ j k : Fin n, j ≤ k → t (ρ k) ≤ t (ρ j)}

theorem sortedLevels_zero (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) : sortedLevels ρ t 0 = 1 := rfl

theorem sortedLevels_last (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) :
    sortedLevels ρ t (Fin.last (n + 1)) = 0 := by
  rw [← Fin.succ_last]
  exact (Fin.cons_succ _ _ _).trans (Fin.snoc_last _ _)

theorem sortedLevels_succ_castSucc (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) (k : Fin n) :
    sortedLevels ρ t k.castSucc.succ = (t (ρ k) : ℝ) :=
  (Fin.cons_succ _ _ _).trans (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _)

theorem snoc_levels_mem (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) (k : Fin (n + 1)) :
    Fin.snoc (α := fun _ => ℝ) (fun k => (t (ρ k) : ℝ)) 0 k ∈ Icc (0 : ℝ) 1 := by
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact ⟨le_rfl, zero_le_one⟩
  | cast k =>
    rw [Fin.snoc_castSucc]
    exact (t (ρ k)).2

theorem antitone_sortedLevels {ρ : Equiv.Perm (Fin n)} {t : Fin n → I} (h : t ∈ cubePiece ρ) :
    Antitone (sortedLevels ρ t) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact le_rfl
    | succ b => exact (Fin.cons_succ (α := fun _ => ℝ) _ _ b).trans_le (snoc_levels_mem ρ t b).2
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (not_le.2 (Fin.succ_pos a))
    | succ b =>
      have hab' : a ≤ b := Fin.succ_le_succ_iff.1 hab
      change sortedLevels ρ t b.succ ≤ sortedLevels ρ t a.succ
      simp only [sortedLevels, Fin.cons_succ]
      induction b using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact (snoc_levels_mem ρ t a).1
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact absurd hab' (not_le.2 (Fin.castSucc_lt_last b))
        | cast a =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact h a b (Fin.castSucc_le_castSucc_iff.1 hab')

def levelWeight (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) (k : Fin (n + 1)) : ℝ :=
  sortedLevels ρ t k.castSucc - sortedLevels ρ t k.succ

theorem sum_levelWeight_Ioi (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) (j : Fin (n + 1)) :
    ∑ k ∈ Finset.Ici j, levelWeight ρ t k = sortedLevels ρ t j.castSucc := by
  induction j using Fin.reverseInduction with
  | last =>
    have e : Finset.Ici (Fin.last n) = {Fin.last n} := by
      ext k
      simp [Fin.last_le_iff]
    rw [e, Finset.sum_singleton, levelWeight, Fin.succ_last, sortedLevels_last, sub_zero]
  | cast j ih =>
    have e : Finset.Ici j.castSucc = insert j.castSucc (Finset.Ici j.succ) := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      omega
    rw [e, Finset.sum_insert (by simp [Fin.le_def]), ih, levelWeight, Fin.succ_castSucc,
      sub_add_cancel]

theorem sum_levelWeight (ρ : Equiv.Perm (Fin n)) (t : Fin n → I) : ∑ k, levelWeight ρ t k = 1 := by
  have h := sum_levelWeight_Ioi ρ t 0
  have e : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by
    ext k
    simp
  rwa [e, Fin.castSucc_zero, sortedLevels_zero] at h

def levelSimplex {ρ : Equiv.Perm (Fin n)} {t : Fin n → I} (h : t ∈ cubePiece ρ) :
    StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (levelWeight ρ t)
  nonneg := fun k => sub_nonneg.2 (antitone_sortedLevels h (Fin.castSucc_le_succ k))
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact sum_levelWeight ρ t

def levelVertex (ρ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Fin n → ℤ :=
  fun i => if (ρ.symm i : ℕ) < k then 1 else 0

def piecePoint {ρ : Equiv.Perm (Fin n)} {t : Fin n → I} (h : t ∈ cubePiece ρ) :
    RealizationModel (abelianNerve n) :=
  realizationModelMk (abelianNerve n) ⦋n⦌ (vertexSimplex (levelVertex ρ)) (levelSimplex h)

theorem levels_comp_eq {ρ ρ' : Equiv.Perm (Fin n)} {t : Fin n → I} (h : t ∈ cubePiece ρ)
    (h' : t ∈ cubePiece ρ') : (fun k => t (ρ k)) = fun k => t (ρ' k) :=
  Tuple.unique_antitone (f := t) (fun j k hjk => h j k hjk) fun j k hjk => h' j k hjk

theorem piecePoint_eq {ρ ρ' : Equiv.Perm (Fin n)} {t : Fin n → I} (h : t ∈ cubePiece ρ)
    (h' : t ∈ cubePiece ρ') : piecePoint h = piecePoint h' := by
  have e : sortedLevels ρ t = sortedLevels ρ' t := by
    have e₀ := levels_comp_eq h h'
    have e₁ : (fun k => (t (ρ k) : ℝ)) = fun k => (t (ρ' k) : ℝ) :=
      funext fun k => congrArg Subtype.val (congrFun e₀ k)
    rw [sortedLevels, sortedLevels, e₁]
  have ew : levelSimplex h = levelSimplex h' := by
    refine StdSimplex.ext (Finsupp.ext fun k => ?_)
    change levelWeight ρ t k = levelWeight ρ' t k
    rw [levelWeight, levelWeight, e]
  rw [piecePoint, piecePoint, ← ew]
  refine realizationModelMk_vertex_congr _ _ 0 _ fun k hk => ?_
  have hlt : sortedLevels ρ t k.succ < sortedLevels ρ t k.castSucc := by
    have hk' : levelWeight ρ t k ≠ 0 := hk
    exact lt_of_le_of_ne (antitone_sortedLevels h (Fin.castSucc_le_succ k)) fun c =>
      hk' (sub_eq_zero.2 c.symm)
  have key (τ : Equiv.Perm (Fin n)) (hτ : t ∈ cubePiece τ) (eτ : sortedLevels τ t = sortedLevels ρ t)
      (i : Fin n) : (τ.symm i : ℕ) < k ↔ sortedLevels ρ t k.succ < (t i : ℝ) := by
    have hi : sortedLevels ρ t (τ.symm i).castSucc.succ = (t i : ℝ) := by
      rw [← eτ, sortedLevels_succ_castSucc, τ.apply_symm_apply]
    constructor
    · intro c
      refine hlt.trans_le (hi ▸ antitone_sortedLevels h ?_)
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
      omega
    · intro c
      by_contra d
      refine absurd c (not_lt.2 (hi ▸ antitone_sortedLevels h ?_))
      rw [Fin.le_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
      omega
  funext i
  have e₁ := key ρ h rfl i
  have e₂ := key ρ' h' e.symm i
  simp only [levelVertex, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [if_congr (e₁.trans e₂.symm) rfl rfl]

theorem exists_mem_cubePiece (t : Fin n → I) : ∃ ρ : Equiv.Perm (Fin n), t ∈ cubePiece ρ :=
  ⟨Tuple.sort (α := Iᵒᵈ) (fun i => OrderDual.toDual (t i)), fun _ _ h =>
    Tuple.monotone_sort (α := Iᵒᵈ) (fun i => OrderDual.toDual (t i)) h⟩

def nerveCubePoint (t : Fin n → I) : RealizationModel (abelianNerve n) :=
  piecePoint (exists_mem_cubePiece t).choose_spec

theorem nerveCubePoint_eq {ρ : Equiv.Perm (Fin n)} {t : Fin n → I} (h : t ∈ cubePiece ρ) :
    nerveCubePoint t = piecePoint h :=
  piecePoint_eq _ _

theorem isClosed_cubePiece (ρ : Equiv.Perm (Fin n)) : IsClosed (cubePiece ρ) := by
  simp only [cubePiece, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply _) (continuous_apply _)

theorem continuous_nerveCubePoint : Continuous (nerveCubePoint (n := n)) := by
  refine (locallyFinite_of_finite (cubePiece (n := n))).continuous
    (eq_univ_of_forall fun t => mem_iUnion.2 (exists_mem_cubePiece t))
    isClosed_cubePiece fun ρ => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hw : Continuous fun t : cubePiece ρ => levelSimplex t.2 := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2
      (continuous_pi fun k => ?_)
    have hl (j : Fin (n + 2)) : Continuous fun t : cubePiece ρ => sortedLevels ρ t.1 j := by
      induction j using Fin.cases with
      | zero => exact continuous_const
      | succ j =>
        simp only [sortedLevels, Fin.cons_succ]
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact continuous_const
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
    exact (hl k.castSucc).sub (hl k.succ)
  exact ((realizationModelSimplex (abelianNerve n) ⦋n⦌
    (vertexSimplex (levelVertex ρ))).continuous.comp hw).congr fun t => (nerveCubePoint_eq t.2).symm

theorem nerveCubePoint_update {t : Fin n → I} {i : Fin n} (hi : t i = 1) :
    nerveCubePoint t = nerveCubePoint (update t i 0) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by
    have := i.isLt
    omega⟩
  obtain ⟨ρ, hρ, h0⟩ : ∃ ρ : Equiv.Perm (Fin (p + 1)), t ∈ cubePiece ρ ∧ ρ 0 = i := by
    obtain ⟨τ, hτ⟩ := exists_mem_cubePiece t
    have h1 : t (τ 0) = 1 := by
      refine le_antisymm unitInterval.le_one' ?_
      have h := hτ 0 (τ.symm i) (Fin.zero_le _)
      rwa [τ.apply_symm_apply, hi] at h
    refine ⟨(Equiv.swap 0 (τ.symm i)).trans τ, fun j k hjk => ?_, ?_⟩
    · have e (l : Fin (p + 1)) : t (τ (Equiv.swap 0 (τ.symm i) l)) = t (τ l) := by
        rcases eq_or_ne l 0 with rfl | hl
        · rw [Equiv.swap_apply_left, τ.apply_symm_apply, hi, h1]
        rcases eq_or_ne l (τ.symm i) with rfl | hl'
        · rw [Equiv.swap_apply_right, τ.apply_symm_apply, hi, h1]
        · rw [Equiv.swap_apply_of_ne_of_ne hl hl']
      change t (τ (Equiv.swap 0 (τ.symm i) k)) ≤ t (τ (Equiv.swap 0 (τ.symm i) j))
      rw [e, e]
      exact hτ j k hjk
    · change τ (Equiv.swap 0 (τ.symm i) 0) = i
      rw [Equiv.swap_apply_left, τ.apply_symm_apply]
  set ρ' : Equiv.Perm (Fin (p + 1)) := (finRotate (p + 1)).trans ρ with hρ'
  have hl : ρ' (Fin.last p) = i := by
    rw [hρ', Equiv.trans_apply, finRotate_last, h0]
  have hc (k : Fin p) : ρ' k.castSucc = ρ k.succ := by
    change ρ (finRotate (p + 1) k.castSucc) = ρ k.succ
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have hne (k : Fin p) : ρ k.succ ≠ i := fun c =>
    Fin.succ_ne_zero k (ρ.injective (c.trans h0.symm))
  have hρ'' : update t i 0 ∈ cubePiece ρ' := by
    intro j k hjk
    induction k using Fin.lastCases with
    | last =>
      rw [hl, update_self]
      exact unitInterval.nonneg'
    | cast k =>
      induction j using Fin.lastCases with
      | last => exact absurd hjk (not_le.2 (Fin.castSucc_lt_last k))
      | cast j =>
        rw [hc, hc, update_of_ne (hne k), update_of_ne (hne j)]
        exact hρ j.succ k.succ (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.1 hjk))
  rw [nerveCubePoint_eq hρ, nerveCubePoint_eq hρ'']
  have key (k : Fin (p + 2)) : sortedLevels ρ' (update t i 0) k.castSucc =
      sortedLevels ρ t k.succ := by
    induction k using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, sortedLevels_zero, ← Fin.castSucc_zero, sortedLevels_succ_castSucc, h0,
        hi]
      rfl
    | succ k =>
      rw [← Fin.succ_castSucc, sortedLevels_succ_castSucc]
      induction k using Fin.lastCases with
      | last =>
        rw [hl, update_self, Fin.succ_last, Fin.succ_last, sortedLevels_last]
        rfl
      | cast k =>
        rw [hc, update_of_ne (hne k), Fin.succ_castSucc, sortedLevels_succ_castSucc]
  have hlast : sortedLevels ρ' (update t i 0) (Fin.last (p + 2)) = 0 := sortedLevels_last _ _
  have h₀ : levelWeight ρ t 0 = 0 := by
    rw [levelWeight, ← key 0, Fin.castSucc_zero, sortedLevels_zero, sortedLevels_zero, sub_self]
  have h₁ : levelWeight ρ' (update t i 0) (Fin.last (p + 1)) = 0 := by
    rw [levelWeight, key, Fin.succ_last, sortedLevels_last, hlast, sub_self]
  have hw (k : Fin (p + 1)) : levelWeight ρ' (update t i 0) k.castSucc = levelWeight ρ t k.succ := by
    rw [levelWeight, levelWeight, key, Fin.succ_castSucc, key]
  let v : StdSimplex ℝ (Fin (p + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm fun k => levelWeight ρ t k.succ
      nonneg := fun k => (levelSimplex hρ).nonneg k.succ
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        have h := sum_levelWeight ρ t
        rw [Fin.sum_univ_succ, h₀, zero_add] at h
        exact h }
  have e₀ : StdSimplex.map (Fin.succ : Fin (p + 1) → Fin (p + 2)) v = levelSimplex hρ := by
    refine StdSimplex.ext (Finsupp.ext fun k => ?_)
    induction k using Fin.cases with
    | zero =>
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).trans h₀.symm
    | succ k => exact Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _) _ _
  have e₁ : StdSimplex.map (Fin.castSucc : Fin (p + 1) → Fin (p + 2)) v = levelSimplex hρ'' := by
    refine StdSimplex.ext (Finsupp.ext fun k => ?_)
    induction k using Fin.lastCases with
    | last =>
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).trans h₁.symm
    | cast k =>
      exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _) _ _).trans (hw k).symm
  have s₀ : piecePoint hρ = realizationModelMk (abelianNerve (p + 1)) ⦋p⦌
      (vertexSimplex (levelVertex ρ ∘ Fin.succ)) v := by
    rw [piecePoint, ← e₀]
    exact (realizationModelMk_step (SimplexCategory.δ 0) (vertexSimplex (levelVertex ρ)) v).symm
  have s₁ : piecePoint hρ'' = realizationModelMk (abelianNerve (p + 1)) ⦋p⦌
      (vertexSimplex (levelVertex ρ' ∘ Fin.castSucc)) v := by
    rw [piecePoint, ← e₁]
    have h := (realizationModelMk_step (SimplexCategory.δ (Fin.last (p + 1)))
      (vertexSimplex (levelVertex ρ')) v).symm
    have e : ((SimplexCategory.δ (Fin.last (p + 1))).toOrderHom : Fin (p + 1) → Fin (p + 2)) =
        Fin.castSucc := funext fun k => Fin.succAbove_last_apply k
    rw [vertexSimplex_map, e] at h
    exact h
  rw [s₀, s₁, vertexSimplex_congr (a := levelVertex ρ ∘ Fin.succ)
    (b := levelVertex ρ' ∘ Fin.castSucc) (Pi.single i 1)]
  intro k
  funext j
  have hsymm (j : Fin (p + 1)) : ρ'.symm j = (finRotate (p + 1)).symm (ρ.symm j) := rfl
  simp only [Function.comp_apply, levelVertex, Pi.add_apply, Fin.val_succ, Fin.val_castSucc]
  rcases eq_or_ne j i with rfl | hj
  · have a : ρ.symm j = 0 := by rw [← h0, ρ.symm_apply_apply]
    have b : ρ'.symm j = Fin.last p := by rw [← hl, ρ'.symm_apply_apply]
    rw [a, b, Pi.single_eq_same, ite_eq_left (by simp), ite_eq_right (by
      rw [Fin.val_last]
      exact not_lt.2 (Nat.le_of_lt_succ k.isLt)), zero_add]
  · have a : ρ.symm j ≠ 0 := fun c => hj (by rw [← h0, ← c, ρ.apply_symm_apply])
    obtain ⟨l, hl'⟩ := Fin.exists_succ_eq.2 a
    have b : ρ'.symm j = l.castSucc := by
      rw [ρ'.symm_apply_eq, hc, hl', ρ.apply_symm_apply]
    rw [b, ← hl', Pi.single_eq_of_ne hj, add_zero, Fin.val_succ, Fin.val_castSucc]
    exact if_congr Nat.succ_lt_succ_iff rfl rfl

def clearOnes (t : Fin n → I) : Fin n → I := fun i => if t i = 1 then 0 else t i

theorem nerveCubePoint_clearOnes (t : Fin n → I) : nerveCubePoint (clearOnes t) = nerveCubePoint t := by
  have h (s : Finset (Fin n)) :
      nerveCubePoint (fun i => if i ∈ s ∧ t i = 1 then 0 else t i) = nerveCubePoint t := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      by_cases hta : t a = 1
      · have e : (fun i => if i ∈ insert a s ∧ t i = 1 then (0 : I) else t i) =
            update (fun i => if i ∈ s ∧ t i = 1 then 0 else t i) a 0 := by
          funext i
          rcases eq_or_ne i a with rfl | hi
          · rw [update_self, ite_eq_left ⟨Finset.mem_insert_self _ _, hta⟩]
          · simp only [update_of_ne hi, Finset.mem_insert, hi, false_or]
        rw [e, ← nerveCubePoint_update (by rw [ite_eq_right fun c => ha c.1, hta]), ih]
      · have e : (fun i => if i ∈ insert a s ∧ t i = 1 then (0 : I) else t i) =
            fun i => if i ∈ s ∧ t i = 1 then 0 else t i := by
          funext i
          rcases eq_or_ne i a with rfl | hi
          · simp only [hta, and_false]
          · simp only [Finset.mem_insert, hi, false_or]
        rw [e, ih]
  have e : (fun i => if i ∈ Finset.univ ∧ t i = 1 then (0 : I) else t i) = clearOnes t := by
    simp
    rfl
  rw [← e]
  exact h _

def nerveCubeTorus (t : Fin n → I) : Torus n := torusMk fun i => (t i : ℝ)

theorem continuous_nerveCubeTorus : Continuous (nerveCubeTorus (n := n)) :=
  (continuous_torusMk n).comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

theorem surjective_nerveCubeTorus : Surjective (nerveCubeTorus (n := n)) := fun x => by
  have h (i : Fin n) : ∃ s : I, ((s : ℝ) : AddCircle (1 : ℝ)) = x i := by
    obtain ⟨s, hs, e⟩ : x i ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (0 + 1) :=
      (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ mem_univ _
    rw [zero_add] at hs
    exact ⟨⟨s, hs⟩, e⟩
  choose s hs using h
  exact ⟨s, funext hs⟩

theorem clearOnes_eq_of_nerveCubeTorus_eq {t t' : Fin n → I} (h : nerveCubeTorus t = nerveCubeTorus t') :
    clearOnes t = clearOnes t' := by
  have mem (s : Fin n → I) (i : Fin n) : (clearOnes s i : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    refine ⟨(clearOnes s i).2.1, lt_of_le_of_ne (clearOnes s i).2.2 fun c => ?_⟩
    have c' : clearOnes s i = 1 := Subtype.ext c
    unfold clearOnes at c'
    split_ifs at c' with hs
    · exact zero_ne_one c'
    · exact hs c'
  have coe (s : Fin n → I) (i : Fin n) :
      ((clearOnes s i : ℝ) : AddCircle (1 : ℝ)) = ((s i : ℝ) : AddCircle (1 : ℝ)) := by
    unfold clearOnes
    split_ifs with hs
    · rw [hs]
      exact (AddCircle.coe_period (1 : ℝ)).symm
    · rfl
  funext i
  refine Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem t i) (mem t' i)).1 ?_)
  rw [coe, coe]
  exact congrFun h i

theorem nerveCubePoint_factors (t t' : Fin n → I) (h : nerveCubeTorus t = nerveCubeTorus t') :
    nerveCubePoint t = nerveCubePoint t' := by
  rw [← nerveCubePoint_clearOnes t, ← nerveCubePoint_clearOnes t', clearOnes_eq_of_nerveCubeTorus_eq h]

def torusNerveMap (n : ℕ) : C(Torus n, RealizationModel (abelianNerve n)) :=
  (IsQuotientMap.lift (f := ⟨nerveCubeTorus, continuous_nerveCubeTorus⟩)
    (continuous_nerveCubeTorus.isClosedMap.isQuotientMap continuous_nerveCubeTorus surjective_nerveCubeTorus)
    ⟨nerveCubePoint, continuous_nerveCubePoint⟩ fun t t' h => nerveCubePoint_factors t t' h)

theorem torusNerveMap_nerveCubeTorus (t : Fin n → I) : torusNerveMap n (nerveCubeTorus t) = nerveCubePoint t :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨nerveCubeTorus, continuous_nerveCubeTorus⟩)
    (continuous_nerveCubeTorus.isClosedMap.isQuotientMap continuous_nerveCubeTorus surjective_nerveCubeTorus)
    ⟨nerveCubePoint, continuous_nerveCubePoint⟩ fun t t' h => nerveCubePoint_factors t t' h) t

theorem nerveTorusMap_torusNerveMap (x : Torus n) : nerveTorusMap n (torusNerveMap n x) = x := by
  obtain ⟨t, rfl⟩ := surjective_nerveCubeTorus x
  rw [torusNerveMap_nerveCubeTorus]
  obtain ⟨ρ, hρ⟩ := exists_mem_cubePiece t
  rw [nerveCubePoint_eq hρ]
  funext i
  change ((∑ k, levelWeight ρ t k * (nerveVertex (vertexSimplex (levelVertex ρ)) k i : ℝ) : ℝ) :
    AddCircle (1 : ℝ)) = ((t i : ℝ) : AddCircle (1 : ℝ))
  congr 1
  have h₀ : levelVertex ρ (0 : Fin (n + 1)) = 0 := by
    funext j
    simp [levelVertex]
  have e : ∑ k, levelWeight ρ t k * (nerveVertex (vertexSimplex (levelVertex ρ)) k i : ℝ) =
      ∑ k ∈ Finset.Ici (ρ.symm i).succ, levelWeight ρ t k := by
    have e' : Finset.Ici (ρ.symm i).succ =
        Finset.univ.filter fun k : Fin (n + 1) => (ρ.symm i : ℕ) < k := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Fin.val_succ, Nat.succ_le_iff]
    rw [e', Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nerveVertex_vertexSimplex, h₀, sub_zero, levelVertex]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero]
  rw [e, sum_levelWeight_Ioi, ← Fin.succ_castSucc, sortedLevels_succ_castSucc, ρ.apply_symm_apply]

theorem exists_torus_classifyingSpace (n : ℕ) :
    ∃ (g : TopCat.of (Torus n) ⟶ classifyingSpace (FreeAbelian n))
      (r : classifyingSpace (FreeAbelian n) ⟶ TopCat.of (Torus n)), g ≫ r = 𝟙 _ := by
  refine ⟨TopCat.ofHom (torusNerveMap n) ≫ realizationFromModel (abelianNerve n),
    realizationToModel (abelianNerve n) ≫ TopCat.ofHom (nerveTorusMap n), ?_⟩
  refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
  change nerveTorusMap n (realizationToModel (abelianNerve n)
    (realizationFromModel (abelianNerve n) (torusNerveMap n x))) = x
  have h : realizationToModel (abelianNerve n)
      (realizationFromModel (abelianNerve n) (torusNerveMap n x)) = torusNerveMap n x :=
    ConcreteCategory.congr_hom (realizationToModel_fromModel (abelianNerve n)) (torusNerveMap n x)
  rw [h]
  exact nerveTorusMap_torusNerveMap x

end Novikov.WallSurgery.Tori

