module

public import Novikov.SerreClass.Postnikov
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

noncomputable section

open Set Filter Topology CategoryTheory
open scoped Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

def killFamily (n : ℕ) (W : Type u) [TopologicalSpace W] : CellFamily W where
  Index := Σ d : ℕ, C(Cube.boundary (Fin (n + 2 + d)), W)
  dim α := n + 2 + α.1
  map α := α.2

def killStage (n : ℕ) (Z : TopCat.{u}) : ℕ → TopCat.{u}
  | 0 => Z
  | j + 1 => TopCat.of (Attach (killFamily n (killStage n Z j)))

inductive Killed (n : ℕ) (Z : TopCat.{u}) : Type u
  | start (z : Z) : Killed n Z
  | cell (j : ℕ) (α : (killFamily n (killStage n Z j)).Index)
      (t : interiorCells ((killFamily n (killStage n Z j)).dim α)) : Killed n Z

variable {n : ℕ} {Z : TopCat.{u}}

def Killed.incl : (j : ℕ) → killStage n Z j → Killed n Z
  | 0, z => .start z
  | j + 1, y =>
    match (y : Attach (killFamily n (killStage n Z j))) with
    | .base w => Killed.incl j w
    | .inner α t => .cell j α t

theorem Killed.incl_ne_cell (j : ℕ) (y : killStage n Z j) {k : ℕ} (hk : j ≤ k)
    (α : (killFamily n (killStage n Z k)).Index)
    (t : interiorCells ((killFamily n (killStage n Z k)).dim α)) :
    Killed.incl j y ≠ .cell k α t := by
  induction j with
  | zero => exact fun h => by cases h
  | succ j ih =>
    change Attach (killFamily n (killStage n Z j)) at y
    cases y with
    | base w => exact ih w (by omega)
    | inner β s =>
      intro h
      change Killed.cell j β s = Killed.cell k α t at h
      have : j = k := (Killed.cell.inj h).1
      omega

theorem Killed.incl_injective (j : ℕ) : Function.Injective (Killed.incl (n := n) (Z := Z) j) := by
  induction j with
  | zero => exact fun a b h => Killed.start.inj h
  | succ j ih =>
    intro a b h
    change Attach (killFamily n (killStage n Z j)) at a
    change Attach (killFamily n (killStage n Z j)) at b
    cases a with
    | base v =>
      cases b with
      | base w => exact congrArg Attach.base (ih h)
      | inner β s => exact absurd h (Killed.incl_ne_cell j v le_rfl β s)
    | inner α t =>
      cases b with
      | base w => exact absurd h.symm (Killed.incl_ne_cell j w le_rfl α t)
      | inner β s =>
        change Killed.cell j α t = Killed.cell j β s at h
        cases h
        rfl

instance : TopologicalSpace (Killed n Z) :=
  ⨆ j, TopologicalSpace.coinduced (Killed.incl j) inferInstance

theorem Killed.isOpen_iff {U : Set (Killed n Z)} : IsOpen U ↔ ∀ j, IsOpen (Killed.incl j ⁻¹' U) :=
  isOpen_iSup_iff

theorem Killed.isClosed_iff {U : Set (Killed n Z)} :
    IsClosed U ↔ ∀ j, IsClosed (Killed.incl j ⁻¹' U) := by
  simp only [← isOpen_compl_iff, Killed.isOpen_iff, preimage_compl]

theorem Killed.continuous_incl (j : ℕ) : Continuous (Killed.incl (n := n) (Z := Z) j) :=
  continuous_def.mpr fun _ h => Killed.isOpen_iff.mp h j

theorem Killed.isClosed_preimage_image (j : ℕ) {C : Set (killStage n Z j)} (hC : IsClosed C)
    (k : ℕ) : IsClosed (Killed.incl k ⁻¹' (Killed.incl j '' C)) := by
  have up : ∀ k, j ≤ k → IsClosed (Killed.incl k ⁻¹' (Killed.incl j '' C)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rwa [(Killed.incl_injective j).preimage_image]
    | succ k hk ih =>
      have e : Killed.incl (k + 1) ⁻¹' (Killed.incl j '' C) =
          (Attach.base : killStage n Z k → Attach (killFamily n (killStage n Z k))) ''
            (Killed.incl k ⁻¹' (Killed.incl j '' C)) := by
        ext y
        change Attach (killFamily n (killStage n Z k)) at y
        cases y with
        | base w =>
          constructor
          · exact fun h => ⟨w, h, rfl⟩
          · rintro ⟨w', h, e⟩
            obtain rfl := Attach.base.inj e
            exact h
        | inner α t =>
          constructor
          · rintro ⟨c, -, h⟩
            exact absurd h (Killed.incl_ne_cell j c hk α t)
          · rintro ⟨w, -, e⟩
            cases e
      rw [e]
      exact (Attach.isClosedEmbedding_base _).isClosedMap _ ih
  have down : ∀ d k, j ≤ k + d → IsClosed (Killed.incl k ⁻¹' (Killed.incl j '' C)) := by
    intro d
    induction d with
    | zero => exact fun k hk => up k hk
    | succ d ih =>
      intro k hk
      have h := ih (k + 1) (by omega)
      exact h.preimage (Attach.continuous_base (killFamily n (killStage n Z k)))
  exact down j k (by omega)

theorem Killed.isClosedEmbedding_incl (j : ℕ) :
    IsClosedEmbedding (Killed.incl (n := n) (Z := Z) j) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (Killed.continuous_incl j)
    (Killed.incl_injective j) fun _ hC =>
      Killed.isClosed_iff.mpr fun k => Killed.isClosed_preimage_image j hC k

theorem Killed.exists_up {j k : ℕ} (h : j ≤ k) (y : killStage n Z j) :
    ∃ y' : killStage n Z k, Killed.incl k y' = Killed.incl j y := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨y, rfl⟩
  | succ k _ ih =>
    obtain ⟨y', hy'⟩ := ih
    exact ⟨Attach.base y', hy'⟩

theorem Killed.range_mono {j k : ℕ} (h : j ≤ k) :
    range (Killed.incl (n := n) (Z := Z) j) ⊆ range (Killed.incl k) := by
  rintro _ ⟨y, rfl⟩
  exact Killed.exists_up h y

def Killed.level : Killed n Z → ℕ
  | .start _ => 0
  | .cell j _ _ => j + 1

theorem Killed.mem_range_level (x : Killed n Z) : x ∈ range (Killed.incl x.level) := by
  cases x with
  | start z => exact ⟨z, rfl⟩
  | cell j α t => exact ⟨Attach.inner α t, rfl⟩

theorem Killed.isClosed_singleton_cell (j : ℕ) (α : (killFamily n (killStage n Z j)).Index)
    (t : interiorCells ((killFamily n (killStage n Z j)).dim α)) :
    IsClosed ({Killed.cell j α t} : Set (Killed n Z)) := by
  let y : killStage n Z (j + 1) := Attach.inner α t
  have c : IsClosed ({y} : Set (killStage n Z (j + 1))) := by
    have h : IsClosed (Attach.cell (killFamily n (killStage n Z j)) α '' {t.1}) :=
      Attach.isClosed_cell_image _ α isClosed_singleton (singleton_subset_iff.mpr t.2)
    rw [image_singleton, Attach.cell_interior] at h
    exact h
  have h := (Killed.isClosedEmbedding_incl (n := n) (Z := Z) (j + 1)).isClosedMap _ c
  rw [image_singleton] at h
  exact h

theorem Killed.exists_compact_stage {K : Set (Killed n Z)} (hK : IsCompact K) :
    ∃ j, K ⊆ range (Killed.incl (n := n) (Z := Z) j) := by
  by_contra h
  have big : ∀ j : ℕ, ∃ x ∈ K, j < x.level := by
    intro j
    by_contra hc
    refine h ⟨j, fun x hx => ?_⟩
    have le : x.level ≤ j := not_lt.mp fun l => hc ⟨x, hx, l⟩
    exact Killed.range_mono le (Killed.mem_range_level x)
  choose next nK nl using big
  let seq : ℕ → Killed n Z := fun m => Nat.rec (next 0) (fun _ x => next x.level) m
  have mono : StrictMono fun m => (seq m).level :=
    strictMono_nat_of_lt_succ fun m => nl (seq m).level
  have seqK : ∀ m, seq m ∈ K := by
    intro m
    cases m with
    | zero => exact nK 0
    | succ m => exact nK _
  have inj : Function.Injective seq := fun a b e => mono.injective (congrArg Killed.level e)
  have pos : ∀ m, 0 < (seq m).level := by
    intro m
    cases m with
    | zero => exact nl 0
    | succ m => exact lt_of_le_of_lt (Nat.zero_le _) (nl (seq m).level)
  have closed : ∀ S : Set (Killed n Z), S ⊆ range seq → IsClosed S := by
    intro S hS
    refine Killed.isClosed_iff.mpr fun k => ?_
    have fin : (S ∩ range (Killed.incl k)).Finite := by
      have : (seq '' {m | (seq m).level ≤ k}).Finite := by
        refine Set.Finite.image _ ((Set.finite_Iic k).subset fun m hm => ?_)
        exact le_trans (mono.id_le m) (hm : (seq m).level ≤ k)
      refine this.subset ?_
      rintro x ⟨xS, y, rfl⟩
      obtain ⟨m, hm⟩ := hS xS
      refine ⟨m, ?_, hm⟩
      change (seq m).level ≤ k
      rw [hm]
      clear hm xS
      have le : ∀ (j : ℕ) (y : killStage n Z j), (Killed.incl j y).level ≤ j := by
        intro j
        induction j with
        | zero => exact fun _ => le_rfl
        | succ j ih =>
          intro y
          change Attach (killFamily n (killStage n Z j)) at y
          cases y with
          | base w => exact Nat.le_succ_of_le (ih w)
          | inner α t => exact le_rfl
      exact le k y
    have e : Killed.incl k ⁻¹' S = Killed.incl k ⁻¹' (S ∩ range (Killed.incl k)) := by
      rw [preimage_inter, preimage_range, inter_univ]
    rw [e]
    have c : IsClosed (S ∩ range (Killed.incl (n := n) (Z := Z) k)) := by
      have : S ∩ range (Killed.incl k) = ⋃ x ∈ S ∩ range (Killed.incl k), {x} :=
        (biUnion_of_singleton _).symm
      rw [this]
      refine fin.isClosed_biUnion fun x hx => ?_
      obtain ⟨m, hm⟩ := hS hx.1
      have p := pos m
      rw [hm] at p
      cases x with
      | start z => exact absurd p (lt_irrefl 0)
      | cell j α t => exact Killed.isClosed_singleton_cell j α t
    exact c.preimage (Killed.continuous_incl k)
  have cl : IsClosed (range seq) := closed _ Subset.rfl
  have comp : IsCompact (range seq) := hK.of_isClosed_subset cl (by
    rintro _ ⟨m, rfl⟩
    exact seqK m)
  have disc : DiscreteTopology (range seq) :=
    discreteTopology_iff_forall_isClosed.mpr fun S => by
      have h := closed (Subtype.val '' S) (by
        rintro _ ⟨x, -, rfl⟩
        exact x.2)
      have := h.preimage (continuous_subtype_val (p := fun x => x ∈ range seq))
      rwa [preimage_image_eq _ Subtype.val_injective] at this
  have : CompactSpace (range seq) := isCompact_iff_compactSpace.mp comp
  have : Finite (range seq) := finite_of_compact_of_discrete
  exact (Set.infinite_range_of_injective inj) (Set.toFinite _)

def Killed.inclusion (n : ℕ) (Z : TopCat.{u}) : C(Z, Killed n Z) :=
  ⟨Killed.incl 0, Killed.continuous_incl 0⟩

theorem Killed.exists_lift {A : Type*} [TopologicalSpace A] (g : C(A, Killed n Z)) (j : ℕ)
    (h : ∀ a, g a ∈ range (Killed.incl j)) :
    ∃ g' : C(A, killStage n Z j), ∀ a, Killed.incl j (g' a) = g a := by
  choose g' hg using h
  refine ⟨⟨g', ?_⟩, hg⟩
  refine (Killed.isClosedEmbedding_incl j).isEmbedding.isInducing.continuous_iff.mpr ?_
  have : Killed.incl j ∘ g' = g := funext hg
  rw [this]
  exact g.continuous

theorem Killed.exists_deform {m : ℕ} (hm : m ≤ n + 1) (g : C(Fin m → I, Killed n Z)) :
    ∃ g' : C(Fin m → I, Z), g.HomotopicRel ((Killed.inclusion n Z).comp g')
      (g ⁻¹' range (Killed.inclusion n Z)) := by
  have key : ∀ (j : ℕ) (g : C(Fin m → I, Killed n Z)), (∀ x, g x ∈ range (Killed.incl j)) →
      ∃ g' : C(Fin m → I, Z), g.HomotopicRel ((Killed.inclusion n Z).comp g')
        (g ⁻¹' range (Killed.inclusion n Z)) := by
    intro j
    induction j with
    | zero =>
      intro g h
      obtain ⟨g', hg⟩ := Killed.exists_lift g 0 h
      refine ⟨g', ?_⟩
      have e : (Killed.inclusion n Z).comp g' = g := ContinuousMap.ext hg
      rw [e]
      exact ContinuousMap.HomotopicRel.refl g
    | succ j ih =>
      intro g h
      obtain ⟨g1, hg⟩ := Killed.exists_lift g (j + 1) h
      change C(Fin m → I, Attach (killFamily n (killStage n Z j))) at g1
      have dims : ∀ α : (killFamily n (killStage n Z j)).Index,
          m < (killFamily n (killStage n Z j)).dim α := fun α => by
        change m < n + 2 + α.1
        omega
      obtain ⟨g2, h12, base⟩ := exists_base_homotopy (killFamily n (killStage n Z j)) dims g1
      let inc : C(Attach (killFamily n (killStage n Z j)), Killed n Z) :=
        ⟨Killed.incl (j + 1), Killed.continuous_incl (j + 1)⟩
      have inc_g1 : inc.comp g1 = g := ContinuousMap.ext hg
      have in_j : ∀ x, inc.comp g2 x ∈ range (Killed.incl j) := by
        intro x
        obtain ⟨w, hw⟩ := base x
        exact ⟨w, congrArg inc hw⟩
      have base_of : ∀ x, g x ∈ range (Killed.inclusion n Z) →
          g1 x ∈ range (Attach.base :
            killStage n Z j → Attach (killFamily n (killStage n Z j))) := by
        intro x hx
        obtain ⟨w, hw⟩ := Killed.range_mono (n := n) (Z := Z) (Nat.zero_le j) hx
        refine ⟨w, Killed.incl_injective (j + 1) ?_⟩
        change Killed.incl j w = Killed.incl (j + 1) (g1 x)
        exact hw.trans (hg x).symm
      have same : ∀ x, g x ∈ range (Killed.inclusion n Z) → inc.comp g2 x = g x := by
        intro x hx
        obtain ⟨H⟩ := h12
        have : g2 x = g1 x := (H.apply_one x).symm.trans (H.eq_fst 1 (base_of x hx))
        change inc (g2 x) = g x
        rw [this]
        exact hg x
      have first : g.HomotopicRel (inc.comp g2) (g ⁻¹' range (Killed.inclusion n Z)) := by
        obtain ⟨H⟩ := h12
        refine ⟨{ toFun := fun w => inc (H.toHomotopy w)
                  continuous_toFun := inc.continuous.comp H.toHomotopy.continuous
                  map_zero_left := fun x => ?_
                  map_one_left := fun x => ?_
                  prop' := fun s x hx => ?_ }⟩
        · change inc (H.toHomotopy (0, x)) = g x
          rw [H.toHomotopy.apply_zero]
          exact hg x
        · change inc (H.toHomotopy (1, x)) = inc (g2 x)
          rw [H.toHomotopy.apply_one]
        · change inc (H.toHomotopy (s, x)) = g x
          exact (congrArg inc (H.eq_fst s (base_of x hx))).trans (hg x)
      obtain ⟨g', second⟩ := ih (inc.comp g2) in_j
      have sub : g ⁻¹' range (Killed.inclusion n Z) ⊆
          (inc.comp g2) ⁻¹' range (Killed.inclusion n Z) := by
        intro x hx
        change inc.comp g2 x ∈ range (Killed.inclusion n Z)
        rw [same x hx]
        exact hx
      refine ⟨g', ?_⟩
      obtain ⟨H1⟩ := first
      obtain ⟨H2⟩ := second
      refine ⟨H1.trans { toHomotopy := H2.toHomotopy, prop' := fun s x hx => ?_ }⟩
      exact H2.eq_fst s (sub hx)
  obtain ⟨j, hj⟩ := Killed.exists_compact_stage (isCompact_range g.continuous)
  exact key j g fun x => hj (mem_range_self x)

theorem Killed.subsingleton_homotopyGroup (z : Z) (d : ℕ) :
    Subsingleton (π_ (n + 1 + d) (Killed n Z) (Killed.inclusion n Z z)) := by
  have one : ∀ a : π_ (n + 1 + d) (Killed n Z) (Killed.inclusion n Z z),
      a = ⟦GenLoop.const⟧ := by
    intro a
    induction a using Quotient.inductionOn with
    | h f =>
      refine Quotient.sound ?_
      obtain ⟨j, hj⟩ := Killed.exists_compact_stage (isCompact_range f.1.continuous)
      obtain ⟨f', hf⟩ := Killed.exists_lift f.1 j fun x => hj (mem_range_self x)
      have corner : (0 : Fin (n + 1 + d) → I) ∈ Cube.boundary (Fin (n + 1 + d)) :=
        ⟨⟨0, by omega⟩, Or.inl rfl⟩
      let zj : killStage n Z j := f' 0
      have zj_eq : Killed.incl j zj = Killed.inclusion n Z z := (hf 0).trans (f.2 0 corner)
      have bd : ∀ y ∈ Cube.boundary (Fin (n + 1 + d)), f' y = zj := by
        intro y hy
        refine Killed.incl_injective j ?_
        rw [hf y, zj_eq]
        exact f.2 y hy
      have dim : n + 2 + d = n + 1 + d + 1 := by omega
      let tl : (Fin (n + 2 + d) → I) → (Fin (n + 1 + d) → I) := fun t k =>
        t ⟨k.val + 1, by omega⟩
      have tlc : Continuous tl := continuous_pi fun _ => continuous_apply _
      let top : Fin (n + 2 + d) := ⟨0, by omega⟩
      let g : (Fin (n + 2 + d) → I) → killStage n Z j := fun t =>
        if t top = 1 then f' (tl t) else zj
      have gz : ∀ t, (t top = 0 ∨ tl t ∈ Cube.boundary (Fin (n + 1 + d))) → g t = zj := by
        intro t ht
        simp only [g]
        split_ifs with h1
        · rcases ht with h | h
          · exact absurd (h.symm.trans h1) zero_ne_one
          · exact bd _ h
        · rfl
      have gc : ContinuousOn g (Cube.boundary (Fin (n + 2 + d))) := by
        have k1 : ContinuousOn g {t | t top = 1} :=
          (f'.continuous.comp tlc).continuousOn.congr fun t ht => ite_eq_left ht
        have k2 : ContinuousOn g ({t | t top = 0} ∪ tl ⁻¹' Cube.boundary (Fin (n + 1 + d))) :=
          (continuousOn_const (c := zj)).congr fun t ht => gz t ht
        refine (k1.union_of_isClosed k2 (isClosed_eq (continuous_apply _) continuous_const)
          ((isClosed_eq (continuous_apply _) continuous_const).union
            ((isClosed_cubeBoundary _).preimage tlc))).mono ?_
        rintro t ⟨i, hi⟩
        by_cases h0 : i = top
        · subst h0
          rcases hi with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · have i0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
          refine Or.inr (Or.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩)
          have e : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (n + 2 + d)) = i :=
            Fin.ext (by simp; omega)
          change t _ = 0 ∨ t _ = 1
          rw [e]
          exact hi
      let φ : C(Cube.boundary (Fin (n + 2 + d)), killStage n Z j) :=
        ⟨fun t => g t.1, gc.domRestrict⟩
      let α : (killFamily n (killStage n Z j)).Index := ⟨d, φ⟩
      let cons : I × (Fin (n + 1 + d) → I) → (Fin (n + 2 + d) → I) := fun w k =>
        if h : k.val = 0 then unitInterval.symm w.1 else w.2 ⟨k.val - 1, by have := k.isLt; omega⟩
      have consc : Continuous cons := by
        refine continuous_pi fun k => ?_
        by_cases h : k.val = 0
        · have e : (fun w => cons w k) = fun w => unitInterval.symm w.1 :=
            funext fun w => dite_eq_left h
          rw [e]
          exact unitInterval.continuous_symm.comp continuous_fst
        · have e : (fun w => cons w k) = fun w => w.2 ⟨k.val - 1, by have := k.isLt; omega⟩ :=
            funext fun w => dite_eq_right h
          rw [e]
          exact (continuous_apply _).comp continuous_snd
      have cons0 : ∀ w, cons w top = unitInterval.symm w.1 := fun w => dite_eq_left rfl
      have consT : ∀ w, tl (cons w) = w.2 := by
        intro w
        funext k
        change cons w ⟨k.val + 1, _⟩ = w.2 k
        simp only [cons]
        rw [dite_eq_right (Nat.succ_ne_zero _)]
        exact congrArg w.2 (Fin.ext (by simp))
      have consB : ∀ w : I × (Fin (n + 1 + d) → I),
          (w.1 = 0 ∨ w.1 = 1 ∨ w.2 ∈ Cube.boundary (Fin (n + 1 + d))) →
          cons w ∈ Cube.boundary (Fin (n + 2 + d)) := by
        rintro w (h | h | ⟨i, hi⟩)
        · refine ⟨top, Or.inr ?_⟩
          rw [cons0, h, unitInterval.symm_zero]
        · refine ⟨top, Or.inl ?_⟩
          rw [cons0, h, unitInterval.symm_one]
        · refine ⟨⟨i.val + 1, by have := i.isLt; omega⟩, ?_⟩
          have e : cons w ⟨i.val + 1, by have := i.isLt; omega⟩ = w.2 i :=
            congrFun (consT w) i
          rw [e]
          exact hi
      let F := killFamily n (killStage n Z j)
      have value : ∀ w (h : cons w ∈ Cube.boundary (Fin (n + 2 + d))),
          Killed.incl (j + 1) (Attach.cell F α (cons w)) = Killed.incl j (g (cons w)) := by
        intro w h
        exact congrArg (Killed.incl (j + 1)) (Attach.cell_boundary F α ⟨cons w, h⟩)
      let H : C(I × (Fin (n + 1 + d) → I), Killed n Z) :=
        ⟨fun w => Killed.incl (j + 1) (Attach.cell F α (cons w)),
          (Killed.continuous_incl (j + 1)).comp ((Attach.continuous_cell F α).comp consc)⟩
      refine ⟨{ toContinuousMap := H, map_zero_left := fun y => ?_
                map_one_left := fun y => ?_, prop' := fun s y hy => ?_ }⟩
      · change H (0, y) = f.1 y
        refine (value (0, y) (consB _ (Or.inl rfl))).trans ?_
        have e : g (cons (0, y)) = f' y := by
          have h1 : cons (0, y) top = 1 := by rw [cons0, unitInterval.symm_zero]
          simp only [g]
          rw [ite_eq_left h1, consT]
        rw [e]
        exact hf y
      · change H (1, y) = Killed.inclusion n Z z
        refine (value (1, y) (consB _ (Or.inr (Or.inl rfl)))).trans ?_
        rw [gz _ (Or.inl (by rw [cons0, unitInterval.symm_one]))]
        exact zj_eq
      · change H (s, y) = f.1 y
        refine (value (s, y) (consB _ (Or.inr (Or.inr hy)))).trans ?_
        rw [gz _ (Or.inr (by rw [consT]; exact hy)), zj_eq]
        exact (f.2 y hy).symm
  exact ⟨fun a b => (one a).trans (one b).symm⟩

theorem Killed.bijective_homotopyGroupMap (z : Z) (k : ℕ) (hk : k + 1 ≤ n) :
    Function.Bijective (homotopyGroupMap (Killed.inclusion n Z) z k) := by
  have inj := Killed.incl_injective (n := n) (Z := Z) 0
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        refine Quotient.sound ?_
        obtain ⟨H⟩ := (Quotient.exact h : GenLoop.Homotopic
          (genLoopMap (Killed.inclusion n Z) z a) (genLoopMap (Killed.inclusion n Z) z b))
        let split : C(Fin (k + 2) → I, I × (Fin (k + 1) → I)) :=
          ⟨fun t => (t 0, Fin.tail t), (continuous_apply 0).prodMk
            (continuous_pi fun i => continuous_apply i.succ)⟩
        let g : C(Fin (k + 2) → I, Killed n Z) := H.toContinuousMap.comp split
        obtain ⟨g', ⟨G⟩⟩ := Killed.exists_deform (n := n) (Z := Z) (by omega : k + 2 ≤ n + 1) g
        let cons : C(I × (Fin (k + 1) → I), Fin (k + 2) → I) :=
          ⟨fun w => Fin.cons w.1 w.2, by
            refine continuous_pi fun i => ?_
            induction i using Fin.cases with
            | zero => exact continuous_fst
            | succ i => exact (continuous_apply i).comp continuous_snd⟩
        have splitcons : ∀ w, split (cons w) = w := fun w =>
          Prod.ext rfl (funext fun _ => rfl)
        have keep : ∀ w v, H.toHomotopy w = Killed.inclusion n Z v → g' (cons w) = v := by
          intro w v hv
          refine inj ?_
          have mem : cons w ∈ g ⁻¹' range (Killed.inclusion n Z) := by
            refine ⟨v, ?_⟩
            change _ = H.toHomotopy (split (cons w))
            rw [splitcons, hv]
          have e := (G.toHomotopy.apply_one (cons w)).symm.trans (G.eq_fst 1 mem)
          change Killed.inclusion n Z (g' (cons w)) = H.toHomotopy (split (cons w)) at e
          rw [splitcons, hv] at e
          exact e
        refine ⟨{ toContinuousMap := g'.comp cons, map_zero_left := fun y => ?_
                  map_one_left := fun y => ?_, prop' := fun s y hy => ?_ }⟩
        · exact keep (0, y) (a.1 y) (H.toHomotopy.apply_zero y)
        · exact keep (1, y) (b.1 y) (H.toHomotopy.apply_one y)
        · refine keep (s, y) (a.1 y) ?_
          exact H.eq_fst s hy
  · intro c
    induction c using Quotient.inductionOn with
    | h f =>
      obtain ⟨g', ⟨G⟩⟩ := Killed.exists_deform (n := n) (Z := Z) (by omega : k + 1 ≤ n + 1) f.1
      have mem : ∀ y ∈ Cube.boundary (Fin (k + 1)), y ∈ f.1 ⁻¹' range (Killed.inclusion n Z) :=
        fun y hy => ⟨z, (f.2 y hy).symm⟩
      have bd : ∀ y ∈ Cube.boundary (Fin (k + 1)), g' y = z := by
        intro y hy
        refine inj ?_
        have e := (G.apply_one y).symm.trans (G.eq_fst 1 (mem y hy))
        exact e.trans (f.2 y hy)
      let g : GenLoop (Fin (k + 1)) Z z := ⟨g', bd⟩
      refine ⟨⟦g⟧, ?_⟩
      change (⟦genLoopMap (Killed.inclusion n Z) z g⟧ :
        HomotopyGroup (Fin (k + 1)) (Killed n Z) (Killed.inclusion n Z z)) = ⟦f⟧
      refine Quotient.sound (GenLoop.Homotopic.symm ?_)
      exact ⟨{ toHomotopy := G.toHomotopy, prop' := fun s x hx => G.eq_fst s (mem x hx) }⟩

theorem Killed.pathConnectedSpace [PathConnectedSpace Z] : PathConnectedSpace (Killed n Z) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have join : ∀ x : Killed n Z, Joined x (Killed.inclusion n Z z) := by
    intro x
    obtain ⟨g', ⟨G⟩⟩ := Killed.exists_deform (n := n) (Z := Z) (Nat.zero_le (n + 1))
      (ContinuousMap.const (Fin 0 → I) x)
    let p : Path x (Killed.inclusion n Z (g' 0)) :=
      { toFun := fun t => G (t, 0)
        continuous_toFun := G.continuous.comp (continuous_id.prodMk continuous_const)
        source' := G.apply_zero 0
        target' := G.apply_one 0 }
    exact Joined.trans ⟨p⟩ ((PathConnectedSpace.joined (g' 0) z).map
      (Killed.inclusion n Z).continuous)
  exact ⟨⟨Killed.inclusion n Z z⟩, fun a b => (join a).trans (join b).symm⟩

end Novikov.Serre
