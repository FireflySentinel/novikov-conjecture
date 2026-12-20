module

public import Novikov.KanPrismExtension

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def cellSet (P : Type) [PartialOrder P] : SemiSimplexCategoryᵒᵖ ⥤ Type where
  obj n := Fin (n.unop.len+1) ↪o P
  map f := TypeCat.ofHom fun c => (SemiSimplexCategory.homEquiv f.unop).trans c
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun c => ?_)
    change (SemiSimplexCategory.homEquiv (𝟙 n.unop)).trans c = c
    rw [SemiSimplexCategory.homEquiv_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun c => ?_)
    change (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop)).trans c =
      (SemiSimplexCategory.homEquiv g.unop).trans ((SemiSimplexCategory.homEquiv f.unop).trans c)
    rw [SemiSimplexCategory.homEquiv_comp]
    rfl

theorem sface_cellSet {P : Type} [PartialOrder P] {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1))
    (c : Fin (n+1) ↪o P) : sface (cellSet P) f c = f.trans c := by
  change (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm f)).trans c = _
  rw [Equiv.apply_symm_apply]

abbrev CellChain (P : Type) [PartialOrder P] (n : ℕ) : Type := (Fin (n+1) ↪o P) →₀ ℚ

def cellBd (P : Type) [PartialOrder P] (n : ℕ) : CellChain P (n+1) →ₗ[ℚ] CellChain P n :=
  chainBd (cellSet P) n

theorem cellBd_single {P : Type} [PartialOrder P] (n : ℕ) (c : Fin (n+2) ↪o P) :
    cellBd P n (Finsupp.single c 1) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • Finsupp.single ((cofaceEmb i).trans c) (1:ℚ) := by
  refine (chainBd_single (cellSet P) n c).trans (Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun a => (-1:ℤ)^i.val • Finsupp.single a (1:ℚ)) (sface_cellSet (cofaceEmb i) c)

def cellPush {P Q : Type} [PartialOrder P] [PartialOrder Q] (g : Q ↪o P) (n : ℕ) :
    CellChain Q n →ₗ[ℚ] CellChain P n :=
  Finsupp.lmapDomain ℚ ℚ (fun c => c.trans g)

theorem cellBd_push {P Q : Type} [PartialOrder P] [PartialOrder Q] (g : Q ↪o P) (n : ℕ)
    (z : CellChain Q (n+1)) : cellBd P n (cellPush g (n+1) z) = cellPush g n (cellBd Q n z) :=
  chainBd_mapDomain (X:=cellSet Q) (Y:=cellSet P) (fun _ c => c.trans g) (fun _ _ f c =>
    (congrArg (fun a => RelEmbedding.trans a g) (sface_cellSet f c)).trans
      (sface_cellSet f (RelEmbedding.trans c g)).symm) n z

theorem cellPush_push {P Q R : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (g : Q ↪o P) (h : R ↪o Q) (n : ℕ) (z : CellChain R n) :
    cellPush g n (cellPush h n z) = cellPush (h.trans g) n z := by
  unfold cellPush
  rw [Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  rfl

section Cone

variable {P : Type} [PartialOrder P] [OrderBot P]

def bottomCell : Fin 1 ↪o P :=
  OrderEmbedding.ofStrictMono (fun _ => ⊥) (fun a b h => by
    rw [Subsingleton.elim a b] at h
    exact (lt_irrefl _ h).elim)

def consCell {n : ℕ} (c : Fin (n+1) ↪o P) (h : ⊥ < c 0) : Fin (n+2) ↪o P :=
  OrderEmbedding.ofStrictMono (Fin.cons ⊥ c) (by
    intro a b hab
    induction b using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hab).elim
    | succ b =>
      induction a using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,Fin.cons_succ]
        exact h.trans_le (c.monotone (Fin.zero_le _))
      | succ a =>
        rw [Fin.cons_succ,Fin.cons_succ]
        exact c.strictMono (Fin.succ_lt_succ_iff.mp hab))

theorem consCell_zero {n : ℕ} (c : Fin (n+1) ↪o P) (h : ⊥ < c 0) : consCell c h 0 = ⊥ := rfl

theorem consCell_succ {n : ℕ} (c : Fin (n+1) ↪o P) (h : ⊥ < c 0) (i : Fin (n+1)) :
    consCell c h i.succ = c i := by
  change Fin.cons (α:=fun _ => P) ⊥ c i.succ = c i
  rw [Fin.cons_succ]

theorem coface_zero_consCell {n : ℕ} (c : Fin (n+1) ↪o P) (h : ⊥ < c 0) :
    (cofaceEmb 0).trans (consCell c h) = c := by
  ext i
  change consCell c h ((0 : Fin (n+2)).succAbove i) = c i
  rw [Fin.zero_succAbove,consCell_succ]

theorem coface_bottom {n : ℕ} (c : Fin (n+2) ↪o P) (h : ⊥ < c 0) (k : Fin (n+2)) :
    ⊥ < (cofaceEmb k).trans c 0 :=
  h.trans_le (c.monotone (Fin.zero_le _))

theorem coface_succ_consCell {n : ℕ} (c : Fin (n+2) ↪o P) (h : ⊥ < c 0) (k : Fin (n+2)) :
    (cofaceEmb k.succ).trans (consCell c h) =
      consCell ((cofaceEmb k).trans c) (coface_bottom c h k) := by
  ext i
  change consCell c h (k.succ.succAbove i) =
    consCell ((cofaceEmb k).trans c) (coface_bottom c h k) i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.succ_succAbove_zero,consCell_zero,consCell_zero]
  | succ i =>
    rw [Fin.succ_succAbove_succ,consCell_succ,consCell_succ]
    rfl

def cellCone (n : ℕ) : CellChain P n →ₗ[ℚ] CellChain P (n+1) :=
  Finsupp.linearCombination ℚ (fun c =>
    if h : ⊥ < c 0 then Finsupp.single (consCell c h) 1 else 0)

theorem cellCone_single {n : ℕ} (c : Fin (n+1) ↪o P) :
    cellCone n (Finsupp.single c 1) =
      if h : ⊥ < c 0 then Finsupp.single (consCell c h) 1 else 0 := by
  rw [cellCone,Finsupp.linearCombination_single,one_smul]

def cellAug : CellChain P 0 →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1:ℚ))

omit [OrderBot P] in
theorem cellAug_single (c : Fin 1 ↪o P) : cellAug (Finsupp.single c 1) = 1 := by
  rw [cellAug,Finsupp.linearCombination_single,one_smul]

theorem cellCone_boundary_zero (z : CellChain P 0) :
    cellBd P 0 (cellCone 0 z) = z - cellAug z • Finsupp.single (bottomCell (P:=P)) 1 := by
  have h : (cellBd P 0).comp (cellCone 0) =
      LinearMap.id - (cellAug (P:=P)).smulRight (Finsupp.single (bottomCell (P:=P)) 1) := by
    refine Finsupp.lhom_ext' (fun c => LinearMap.ext_ring ?_)
    change cellBd P 0 (cellCone 0 (Finsupp.single c 1)) =
      Finsupp.single c 1 - cellAug (Finsupp.single c 1) • Finsupp.single bottomCell 1
    rw [cellAug_single,one_smul,cellCone_single]
    by_cases h : ⊥ < c 0
    · rw [dite_eq_left h,cellBd_single,Fin.sum_univ_two,coface_zero_consCell]
      have e : (cofaceEmb (1 : Fin 2)).trans (consCell c h) = bottomCell := by
        ext i
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        change consCell c h ((1 : Fin 2).succAbove 0) = ⊥
        rw [Fin.succAbove_of_castSucc_lt _ _ (by decide),Fin.castSucc_zero,consCell_zero]
      rw [e]
      simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul]
      rw [← sub_eq_add_neg]
    · have e : c = bottomCell := by
        ext i
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        change c 0 = ⊥
        exact (eq_bot_or_bot_lt (c 0)).resolve_right h
      rw [dite_eq_right h,map_zero,← e,sub_self]
  exact LinearMap.congr_fun h z

theorem cellCone_boundary (n : ℕ) (z : CellChain P (n+1)) :
    cellBd P (n+1) (cellCone (n+1) z) = z - cellCone n (cellBd P n z) := by
  have h : (cellBd P (n+1)).comp (cellCone (n+1)) =
      LinearMap.id - (cellCone n).comp (cellBd P n) := by
    refine Finsupp.lhom_ext' (fun c => LinearMap.ext_ring ?_)
    change cellBd P (n+1) (cellCone (n+1) (Finsupp.single c 1)) =
      Finsupp.single c 1 - cellCone n (cellBd P n (Finsupp.single c 1))
    rw [cellCone_single,cellBd_single,map_sum]
    simp only [map_zsmul]
    by_cases h : ⊥ < c 0
    · rw [dite_eq_left h,cellBd_single,Fin.sum_univ_succ,coface_zero_consCell,Fin.val_zero,
        pow_zero,one_smul,sub_eq_add_neg,← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [coface_succ_consCell,cellCone_single,dite_eq_left (coface_bottom c h k),Fin.val_succ,
        pow_succ,mul_neg_one,neg_smul]
    · have h0 : c 0 = ⊥ := (eq_bot_or_bot_lt (c 0)).resolve_right h
      have h1 : ⊥ < (cofaceEmb (0 : Fin (n+2))).trans c 0 := by
        change ⊥ < c ((0 : Fin (n+2)).succAbove 0)
        rw [Fin.zero_succAbove,← h0]
        exact c.strictMono (Fin.succ_pos _)
      have e : consCell ((cofaceEmb (0 : Fin (n+2))).trans c) h1 = c := by
        ext i
        induction i using Fin.cases with
        | zero => rw [consCell_zero,h0]
        | succ i =>
          rw [consCell_succ]
          change c ((0 : Fin (n+2)).succAbove i) = c i.succ
          rw [Fin.zero_succAbove]
      rw [dite_eq_right h,map_zero,Fin.sum_univ_succ,cellCone_single,dite_eq_left h1,e,Fin.val_zero,
        pow_zero,one_smul,Finset.sum_eq_zero,add_zero,sub_self]
      intro k _
      rw [cellCone_single,dite_eq_right,smul_zero]
      change ¬⊥ < c (k.succ.succAbove 0)
      rw [Fin.succ_succAbove_zero,h0]
      exact lt_irrefl _
  exact LinearMap.congr_fun h z

end Cone

def prodEmb {A B C D : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
    (α : A ↪o B) (β : C ↪o D) : A × C ↪o B × D where
  toFun p := (α p.1,β p.2)
  inj' a b h := Prod.ext (α.injective (congrArg Prod.fst h)) (β.injective (congrArg Prod.snd h))
  map_rel_iff' := by
    intro a b
    exact and_congr α.le_iff_le β.le_iff_le

abbrev leftFace {s t : ℕ} (i : Fin (s+2)) : PrismPoset s t ↪o PrismPoset (s+1) t :=
  prodEmb (cofaceEmb i) (RelEmbedding.refl _)

abbrev rightFace {s t : ℕ} (j : Fin (t+2)) : PrismPoset s t ↪o PrismPoset s (t+1) :=
  prodEmb (RelEmbedding.refl _) (cofaceEmb j)

def leftSum {n t : ℕ} (e : ∀ s : ℕ, CellChain (PrismPoset s t) n) (s : ℕ) :
    CellChain (PrismPoset s t) n :=
  match s with
  | 0 => 0
  | s+1 => ∑ i : Fin (s+2), (-1:ℚ)^i.val • cellPush (leftFace i) n (e s)

def rightSum {n s : ℕ} (e : ∀ t : ℕ, CellChain (PrismPoset s t) n) (t : ℕ) :
    CellChain (PrismPoset s t) n :=
  match t with
  | 0 => 0
  | t+1 => ∑ j : Fin (t+2), (-1:ℚ)^j.val • cellPush (rightFace j) n (e t)

def shuffleChain (n s t : ℕ) : CellChain (PrismPoset s t) n :=
  match n, s, t with
  | 0, _, _ => Finsupp.single bottomCell 1
  | n+1, s, t => cellCone n (leftSum (fun s' => shuffleChain n s' t) s +
      (-1:ℚ)^s • rightSum (fun t' => shuffleChain n s t') t)

theorem double_coface_sum {M : Type*} [AddCommGroup M] [Module ℚ M] (m : ℕ)
    (F : (Fin (m+1) ↪o Fin (m+3)) → M) :
    ∑ i : Fin (m+3), ∑ k : Fin (m+2),
      ((-1:ℚ)^i.val * (-1:ℚ)^k.val) • F ((cofaceEmb k).trans (cofaceEmb i)) = 0 := by
  have h := chainBd_chainBd (cellSet (Fin (m+3))) m
    (Finsupp.single (RelEmbedding.refl (· ≤ · : Fin (m+3) → Fin (m+3) → Prop)) 1)
  change cellBd (Fin (m+3)) m (cellBd (Fin (m+3)) (m+1)
    (Finsupp.single (RelEmbedding.refl _) 1)) = 0 at h
  rw [cellBd_single,map_sum] at h
  simp only [map_zsmul,cellBd_single] at h
  have h' := congrArg (Finsupp.linearCombination ℚ F) h
  simp only [map_sum,map_zsmul,Finsupp.linearCombination_single,one_smul,map_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h'
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ,smul_smul,Int.cast_pow,
    Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

theorem left_left {n t : ℕ} (s : ℕ) (e : ∀ s : ℕ, CellChain (PrismPoset s t) n) :
    ∑ i : Fin (s+2), (-1:ℚ)^i.val • cellPush (leftFace i) n (leftSum e s) = 0 := by
  cases s with
  | zero => exact Finset.sum_eq_zero (fun i _ => by rw [leftSum,map_zero,smul_zero])
  | succ s =>
    have h := double_coface_sum s (fun c => cellPush (prodEmb c (RelEmbedding.refl _)) n (e s))
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rw [leftSum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul,smul_smul,cellPush_push]
    rfl

theorem right_right {n s : ℕ} (t : ℕ) (e : ∀ t : ℕ, CellChain (PrismPoset s t) n) :
    ∑ j : Fin (t+2), (-1:ℚ)^j.val • cellPush (rightFace j) n (rightSum e t) = 0 := by
  cases t with
  | zero => exact Finset.sum_eq_zero (fun j _ => by rw [rightSum,map_zero,smul_zero])
  | succ t =>
    have h := double_coface_sum t (fun c => cellPush (prodEmb (RelEmbedding.refl _) c) n (e t))
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h
    rw [rightSum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul,smul_smul,cellPush_push]
    rfl

theorem cellBd_leftSum {n t : ℕ} (s : ℕ) (e : ∀ s : ℕ, CellChain (PrismPoset s t) (n+1)) :
    cellBd _ n (leftSum e s) = leftSum (fun s' => cellBd _ n (e s')) s := by
  cases s with
  | zero => exact map_zero _
  | succ s =>
    rw [leftSum,leftSum,map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul,cellBd_push]

theorem cellBd_rightSum {n s : ℕ} (t : ℕ) (e : ∀ t : ℕ, CellChain (PrismPoset s t) (n+1)) :
    cellBd _ n (rightSum e t) = rightSum (fun t' => cellBd _ n (e t')) t := by
  cases t with
  | zero => exact map_zero _
  | succ t =>
    rw [rightSum,rightSum,map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul,cellBd_push]

theorem cellAug_push {P Q : Type} [PartialOrder P] [PartialOrder Q] [OrderBot P] [OrderBot Q]
    (g : Q ↪o P) (z : CellChain Q 0) : cellAug (cellPush g 0 z) = cellAug z := by
  unfold cellAug cellPush
  rw [Finsupp.lmapDomain_apply,Finsupp.linearCombination_mapDomain]
  rfl

theorem cellAug_shuffle (s t : ℕ) : cellAug (shuffleChain 0 s t) = 1 :=
  cellAug_single _

theorem alternating_two : ∑ i : Fin 2, (-1:ℚ)^i.val = 0 := by
  rw [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,add_neg_cancel]

theorem shuffle_cycle (n s t : ℕ) :
    cellBd _ n (leftSum (fun s' => shuffleChain (n+1) s' t) s +
      (-1:ℚ)^s • rightSum (fun t' => shuffleChain (n+1) s t') t) = 0 →
    cellBd _ (n+1) (shuffleChain (n+2) s t) =
      leftSum (fun s' => shuffleChain (n+1) s' t) s +
        (-1:ℚ)^s • rightSum (fun t' => shuffleChain (n+1) s t') t := by
  intro hz
  rw [shuffleChain,cellCone_boundary,hz,map_zero,sub_zero]

theorem shuffle_boundary (n s t : ℕ) (h : s+t = n+1) :
    cellBd _ n (shuffleChain (n+1) s t) =
      leftSum (fun s' => shuffleChain n s' t) s +
        (-1:ℚ)^s • rightSum (fun t' => shuffleChain n s t') t := by
  induction n generalizing s t with
  | zero =>
    rw [shuffleChain,cellCone_boundary_zero]
    have hz : cellAug (leftSum (fun s' => shuffleChain 0 s' t) s +
        (-1:ℚ)^s • rightSum (fun t' => shuffleChain 0 s t') t) = 0 := by
      rcases s with _ | s
      · obtain rfl : t = 1 := by omega
        change cellAug (0 + (-1:ℚ)^0 • rightSum (fun t' => shuffleChain 0 0 t') 1) = 0
        rw [pow_zero,one_smul]
        refine (congrArg cellAug (zero_add (rightSum (fun t' => shuffleChain 0 0 t') 1))).trans ?_
        rw [rightSum,map_sum]
        refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) alternating_two
        rw [map_smul,cellAug_push,cellAug_shuffle,smul_eq_mul,mul_one]
      · obtain rfl : s = 0 := by omega
        obtain rfl : t = 0 := by omega
        change cellAug (leftSum (fun s' => shuffleChain 0 s' 0) 1 + (-1:ℚ)^1 • 0) = 0
        rw [smul_zero]
        refine (congrArg cellAug (add_zero (leftSum (fun s' => shuffleChain 0 s' 0) 1))).trans ?_
        rw [leftSum,map_sum]
        refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) alternating_two
        rw [map_smul,cellAug_push,cellAug_shuffle,smul_eq_mul,mul_one]
    rw [hz,zero_smul,sub_zero]
  | succ n ih =>
    apply shuffle_cycle n s t
    rw [map_add,map_smul,cellBd_leftSum,cellBd_rightSum]
    rcases s with _ | s
    · have ht : t = n+2 := by omega
      subst t
      change 0 + (-1:ℚ)^0 • rightSum (fun t' => cellBd _ n (shuffleChain (n+1) 0 t')) (n+2) = 0
      rw [pow_zero,one_smul]
      refine (zero_add _).trans ?_
      rw [rightSum]
      refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_))
        (right_right (s:=0) (n:=n) (n+1) (fun t' => shuffleChain n 0 t'))
      rw [ih 0 (n+1) (by omega),pow_zero,one_smul]
      exact congrArg (fun x => (-1:ℚ)^j.val • cellPush (rightFace j) n x) (zero_add _)
    rcases t with _ | t
    · obtain rfl : s = n+1 := by omega
      change leftSum (fun s' => cellBd _ n (shuffleChain (n+1) s' 0)) (n+2) +
        (-1:ℚ)^(n+2) • 0 = 0
      rw [smul_zero]
      refine (add_zero _).trans ?_
      rw [leftSum]
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
        (left_left (t:=0) (n:=n) (n+1) (fun s' => shuffleChain n s' 0))
      rw [ih (n+1) 0 (by omega)]
      exact congrArg (fun x => (-1:ℚ)^i.val • cellPush (leftFace i) n x)
        ((congrArg (fun y => leftSum (fun s' => shuffleChain n s' 0) (n+1) + y)
          (smul_zero _)).trans (add_zero _))
    have hn : s+t = n := by omega
    let X : CellChain (PrismPoset (s+1) (t+1)) n :=
      ∑ i : Fin (s+2), ∑ j : Fin (t+2), ((-1:ℚ)^i.val * (-1:ℚ)^j.val) •
        cellPush (prodEmb (cofaceEmb i) (cofaceEmb j)) n (shuffleChain n s t)
    have hl : leftSum (fun s' => cellBd _ n (shuffleChain (n+1) s' (t+1))) (s+1) =
        (-1:ℚ)^s • X := by
      have e : ∀ i : Fin (s+2), (-1:ℚ)^i.val • cellPush (leftFace i) n
            (cellBd _ n (shuffleChain (n+1) s (t+1))) =
          (-1:ℚ)^i.val • cellPush (leftFace i) n
              (leftSum (fun s' => shuffleChain n s' (t+1)) s) +
            (-1:ℚ)^s • ∑ j : Fin (t+2), ((-1:ℚ)^i.val * (-1:ℚ)^j.val) •
              cellPush (prodEmb (cofaceEmb i) (cofaceEmb j)) n (shuffleChain n s t) := by
        intro i
        rw [ih s (t+1) (by omega),map_add,map_smul,smul_add,
          smul_comm ((-1:ℚ)^i.val) ((-1:ℚ)^s)]
        congr 2
        rw [rightSum,map_sum,Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul,smul_smul,cellPush_push]
        rfl
      rw [leftSum,Finset.sum_congr rfl (fun i _ => e i),Finset.sum_add_distrib,
        left_left (t:=t+1) (n:=n) s (fun s' => shuffleChain n s' (t+1)),zero_add,
        ← Finset.smul_sum]
    have hr : rightSum (fun t' => cellBd _ n (shuffleChain (n+1) (s+1) t')) (t+1) = X := by
      have e : ∀ j : Fin (t+2), (-1:ℚ)^j.val • cellPush (rightFace j) n
            (cellBd _ n (shuffleChain (n+1) (s+1) t)) =
          (∑ i : Fin (s+2), ((-1:ℚ)^i.val * (-1:ℚ)^j.val) •
              cellPush (prodEmb (cofaceEmb i) (cofaceEmb j)) n (shuffleChain n s t)) +
            (-1:ℚ)^(s+1) • ((-1:ℚ)^j.val • cellPush (rightFace j) n
              (rightSum (fun t' => shuffleChain n (s+1) t') t)) := by
        intro j
        rw [ih (s+1) t (by omega),map_add,map_smul,smul_add,
          smul_comm ((-1:ℚ)^j.val) ((-1:ℚ)^(s+1))]
        congr 1
        rw [leftSum,map_sum,Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul,smul_smul,cellPush_push,mul_comm]
        rfl
      rw [rightSum,Finset.sum_congr rfl (fun j _ => e j),Finset.sum_add_distrib,
        ← Finset.smul_sum,
        right_right (s:=s+1) (n:=n) t (fun t' => shuffleChain n (s+1) t'),smul_zero,add_zero,
        Finset.sum_comm]
    rw [hl,hr,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]

variable (X : SemiSimplexCategoryᵒᵖ ⥤ Type u)

abbrev CellSystem (P : Type) [PartialOrder P] : Type u :=
  {v : ∀ n : ℕ, (Fin (n+1) ↪o P) → X.obj (op ⦋n⦌ₛ) // IsNatural X (fun _ => True) v}

variable {X}

def CellSystem.pull {P Q : Type} [PartialOrder P] [PartialOrder Q] (g : Q ↪o P)
    (v : CellSystem X P) : CellSystem X Q :=
  ⟨fun n c => v.val n (c.trans g),fun n m c f _ => v.property n m (c.trans g) f trivial⟩

abbrev PrismChain (X : SemiSimplexCategoryᵒᵖ ⥤ Type u) (s t : ℕ) : Type u :=
  CellSystem X (PrismPoset s t) →₀ ℚ

def prismLeftBd (s t : ℕ) : PrismChain X (s+1) t →ₗ[ℚ] PrismChain X s t :=
  ∑ i : Fin (s+2), (-1:ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (CellSystem.pull (leftFace i))

def prismRightBd (s t : ℕ) : PrismChain X s (t+1) →ₗ[ℚ] PrismChain X s t :=
  ∑ j : Fin (t+2), (-1:ℚ)^j.val • Finsupp.lmapDomain ℚ ℚ (CellSystem.pull (rightFace j))

def shuffleMap (n s t : ℕ) : PrismChain X s t →ₗ[ℚ] (X.obj (op ⦋n⦌ₛ) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.lmapDomain ℚ ℚ (v.val n) (shuffleChain n s t))

theorem shuffleMap_single (n s t : ℕ) (v : CellSystem X (PrismPoset s t)) :
    shuffleMap n s t (Finsupp.single v 1) =
      Finsupp.lmapDomain ℚ ℚ (v.val n) (shuffleChain n s t) := by
  rw [shuffleMap,Finsupp.linearCombination_single,one_smul]

theorem shuffleMap_bd_single (n s t : ℕ) (v : CellSystem X (PrismPoset s t)) :
    chainBd X n (shuffleMap (n+1) s t (Finsupp.single v 1)) =
      Finsupp.lmapDomain ℚ ℚ (v.val n) (cellBd _ n (shuffleChain (n+1) s t)) := by
  rw [shuffleMap_single]
  have h : (chainBd X n).comp (Finsupp.lmapDomain ℚ ℚ (v.val (n+1))) =
      (Finsupp.lmapDomain ℚ ℚ (v.val n)).comp (cellBd _ n) := by
    refine Finsupp.lhom_ext' (fun c => LinearMap.ext_ring ?_)
    change chainBd X n (Finsupp.lmapDomain ℚ ℚ (v.val (n+1)) (Finsupp.single c 1)) =
      Finsupp.lmapDomain ℚ ℚ (v.val n) (cellBd _ n (Finsupp.single c 1))
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,chainBd_single,cellBd_single,map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      v.property (n+1) n c (cofaceEmb i) trivial]
  exact LinearMap.congr_fun h _

theorem lmapDomain_push {P Q : Type} [PartialOrder P] [PartialOrder Q] (g : Q ↪o P)
    (v : CellSystem X P) (n : ℕ) (z : CellChain Q n) :
    Finsupp.lmapDomain ℚ ℚ (v.val n) (cellPush g n z) =
      Finsupp.lmapDomain ℚ ℚ ((CellSystem.pull g v).val n) z := by
  rw [cellPush,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  rfl

theorem shuffleMap_left (n s t : ℕ) (v : CellSystem X (PrismPoset (s+1) t)) :
    Finsupp.lmapDomain ℚ ℚ (v.val n) (leftSum (fun s' => shuffleChain n s' t) (s+1)) =
      shuffleMap n s t (prismLeftBd s t (Finsupp.single v 1)) := by
  rw [leftSum,prismLeftBd,LinearMap.sum_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,LinearMap.smul_apply,map_smul,lmapDomain_push,Finsupp.lmapDomain_apply ℚ ℚ
    (CellSystem.pull (leftFace i)),Finsupp.mapDomain_single,shuffleMap_single]

theorem shuffleMap_right (n s t : ℕ) (v : CellSystem X (PrismPoset s (t+1))) :
    Finsupp.lmapDomain ℚ ℚ (v.val n) (rightSum (fun t' => shuffleChain n s t') (t+1)) =
      shuffleMap n s t (prismRightBd s t (Finsupp.single v 1)) := by
  rw [rightSum,prismRightBd,LinearMap.sum_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul,LinearMap.smul_apply,map_smul,lmapDomain_push,Finsupp.lmapDomain_apply ℚ ℚ
    (CellSystem.pull (rightFace j)),Finsupp.mapDomain_single,shuffleMap_single]

theorem shuffleMap_boundary (n s t : ℕ) (h : s+1+(t+1) = n+1) (z : PrismChain X (s+1) (t+1)) :
    chainBd X n (shuffleMap (n+1) (s+1) (t+1) z) =
      shuffleMap n s (t+1) (prismLeftBd s (t+1) z) +
        (-1:ℚ)^(s+1) • shuffleMap n (s+1) t (prismRightBd (s+1) t z) := by
  have e : (chainBd X n).comp (shuffleMap (n+1) (s+1) (t+1)) =
      (shuffleMap n s (t+1)).comp (prismLeftBd s (t+1)) +
        (-1:ℚ)^(s+1) • (shuffleMap n (s+1) t).comp (prismRightBd (s+1) t) := by
    refine Finsupp.lhom_ext' (fun v => LinearMap.ext_ring ?_)
    change chainBd X n (shuffleMap (n+1) (s+1) (t+1) (Finsupp.single v 1)) =
      shuffleMap n s (t+1) (prismLeftBd s (t+1) (Finsupp.single v 1)) +
        (-1:ℚ)^(s+1) • shuffleMap n (s+1) t (prismRightBd (s+1) t (Finsupp.single v 1))
    rw [shuffleMap_bd_single,shuffle_boundary n _ _ h,map_add,map_smul,shuffleMap_left,
      shuffleMap_right]
  exact LinearMap.congr_fun e z

end Novikov
