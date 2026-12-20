module

public import Novikov.OperatorAlgebra

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Finset

variable {M : Type*} [AddCommMonoid M] {m n k : ℕ}

def layerFold (W : (i : ℕ) → IntegratedWord i → M) (a : RawSeries) (i : ℕ) : M :=
  ∑ j : Fin (a i).length, W i ((a i).get j)

theorem layerFold_eq (W : (i : ℕ) → IntegratedWord i → M) (a : RawSeries) (i : ℕ) :
    layerFold W a i = ((a i).map (W i)).sum := by
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  rfl

omit [AddCommMonoid M] in
theorem foldWord_cast (W : (i : ℕ) → IntegratedWord i → M) (e : m=n) (q : IntegratedWord m) :
    W n (q.cast e) = W m q := by subst n; rfl

theorem layerFold_mul (W : (i : ℕ) → IntegratedWord i → M) (a b : RawSeries) (i : ℕ) :
    layerFold W (mulRaw a b) i =
      ∑ z ∈ antidiagonal i, ∑ j : Fin (a z.1).length, ∑ k : Fin (b z.2).length,
        W _ (concatWord ((a z.1).get j) ((b z.2).get k)) := by
  rw [layerFold_eq]
  let L := antidiagonal i
  let f (z : ℕ × ℕ) := ∑ j : Fin (a z.1).length, ∑ k : Fin (b z.2).length,
    W _ (concatWord ((a z.1).get j) ((b z.2).get k))
  unfold mulRaw
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  change (_ : List M).sum = ∑ z ∈ L, f z
  rw [← L.toList_toFinset, List.sum_toFinset _ L.nodup_toList,← List.attach_map_val (f:=f)]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  unfold f
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,List.map_map]
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  exact Finset.sum_congr rfl fun k _ => foldWord_cast W _ _

theorem rawPerm_of_fold {a b : RawSeries}
    (h : ∀ W : (i : ℕ) → IntegratedWord i → ℕ, ∀ i, layerFold W a i = layerFold W b i) : RawPerm a b := by
  classical
  intro i
  apply List.perm_iff_count.mpr
  intro w
  let W (j : ℕ) (q : IntegratedWord j) := if (⟨j,q⟩ : Σ j, IntegratedWord j) = ⟨i,w⟩ then 1 else 0
  have hw (l : List (IntegratedWord i)) : (l.map (W i)).sum = l.count w := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.count_cons]
      by_cases he : q = w
      · simp [W,he,add_comm]
      · simp [W,he]
  simpa only [layerFold_eq,hw] using h W i

theorem concatWord_assoc (a : IntegratedWord m) (b : IntegratedWord n) (c : IntegratedWord k) :
    ((concatWord (concatWord a b) c).cast (Nat.add_assoc m n k)) = concatWord a (concatWord b c) := by
  apply IntegratedWord.eq_of_word_multiplier
  · rw [IntegratedWord.cast_word]
    simp only [concatWord,List.append_assoc]
  funext u
  rw [IntegratedWord.cast_multiplier]
  simp only [concatWord,mul_assoc]
  congr 2
  all_goals
    try apply congrArg c.multiplier
    funext i
    apply congrArg u
    apply Fin.ext
    simp [Fin.val_natAdd,add_assoc]

theorem diagonal_assoc (F : ℕ → ℕ → ℕ → M) (i : ℕ) :
    (∑ z ∈ antidiagonal i, ∑ y ∈ antidiagonal z.1, F y.1 y.2 z.2) =
      ∑ z ∈ antidiagonal i, ∑ y ∈ antidiagonal z.2, F z.1 y.1 y.2 := by
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc])

theorem rawPerm_mul_assoc (a b c : RawSeries) :
    RawPerm (mulRaw (mulRaw a b) c) (mulRaw a (mulRaw b c)) := by
  apply rawPerm_of_fold
  intro W i
  let F (m n k : ℕ) := ∑ x : Fin (a m).length, ∑ y : Fin (b n).length, ∑ z : Fin (c k).length,
    W _ (concatWord ((a m).get x) (concatWord ((b n).get y) ((c k).get z)))
  rw [layerFold_mul,layerFold_mul]
  refine Eq.trans ?_ ((diagonal_assoc F i).trans ?_)
  · apply Finset.sum_congr rfl
    intro p _
    let H (m : ℕ) (q : IntegratedWord m) := ∑ z : Fin (c p.2).length, W _ (concatWord q ((c p.2).get z))
    refine (layerFold_mul H a b p.1).trans ?_
    apply Finset.sum_congr rfl
    intro t _
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [← concatWord_assoc,foldWord_cast]
  · apply Finset.sum_congr rfl
    intro p _
    unfold F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    let H (m : ℕ) (q : IntegratedWord m) := W _ (concatWord ((a p.1).get x) q)
    exact (layerFold_mul H b c p.2).symm

theorem concatWord_star (a : IntegratedWord m) (b : IntegratedWord n) :
    (starWord (concatWord a b)).cast (Nat.add_comm m n) = concatWord (starWord b) (starWord a) := by
  apply IntegratedWord.eq_of_word_multiplier
  · rw [IntegratedWord.cast_word]
    simp only [starWord,concatWord,adjointWord,List.reverse_append,List.map_append]
  funext u
  rw [IntegratedWord.cast_multiplier]
  simp only [starWord,concatWord]
  rw [mul_comm]
  congr 2 <;> funext i <;> apply congrArg u <;> apply Fin.ext <;>
    simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev] <;> omega

theorem layerFold_map (W : (i : ℕ) → IntegratedWord i → M)
    (g : (i : ℕ) → IntegratedWord i → IntegratedWord i) (a : RawSeries) (i : ℕ) :
    layerFold W (fun m => (a m).map (g m)) i = layerFold (fun m q => W m (g m q)) a i := by
  simp only [layerFold_eq,List.map_map,Function.comp_def]

theorem layerFold_mul_map (W : (i : ℕ) → IntegratedWord i → M)
    (g h : (i : ℕ) → IntegratedWord i → IntegratedWord i) (a b : RawSeries) (i : ℕ) :
    layerFold W (mulRaw (fun m => (a m).map (g m)) (fun m => (b m).map (h m))) i =
      ∑ z ∈ antidiagonal i, ∑ j : Fin (a z.1).length, ∑ k : Fin (b z.2).length,
        W _ (concatWord (g _ ((a z.1).get j)) (h _ ((b z.2).get k))) := by
  rw [layerFold_mul]
  apply Finset.sum_congr rfl
  intro z _
  let F (m : ℕ) (q : IntegratedWord m) :=
    layerFold (fun _ w => W _ (concatWord q w)) (fun k => (b k).map (h k)) z.2
  refine (layerFold_map F g a z.1).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact layerFold_map (fun _ w => W _ (concatWord (g _ ((a z.1).get j)) w)) h b z.2

theorem rawPerm_star_mul (a b : RawSeries) :
    RawPerm (starRaw (mulRaw a b)) (mulRaw (starRaw b) (starRaw a)) := by
  apply rawPerm_of_fold
  intro W i
  unfold starRaw
  rw [layerFold_map W (fun _ => starWord),layerFold_mul,layerFold_mul_map W (fun _ => starWord) (fun _ => starWord)]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  rintro ⟨m,n⟩ _
  rw [Finset.sum_comm]
  simp only [Prod.swap_prod_mk]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← concatWord_star,foldWord_cast W]

theorem rawPerm_smul_mul (r : ℝ) (a b : RawSeries) :
    RawPerm (smulRaw r (mulRaw a b)) (mulRaw (smulRaw r a) b) := by
  apply rawPerm_of_fold
  intro W i
  unfold smulRaw
  let f (m : ℕ) (q : IntegratedWord m) := {q with multiplier := fun u => r * q.multiplier u}
  rw [layerFold_map W f,layerFold_mul]
  have he := layerFold_mul_map W f (fun _ => id) a b i
  simp only [List.map_id,id_eq,f,concatWord,mul_assoc] at he ⊢
  exact he.symm

theorem rawPerm_mul_smul (r : ℝ) (a b : RawSeries) :
    RawPerm (smulRaw r (mulRaw a b)) (mulRaw a (smulRaw r b)) := by
  apply rawPerm_of_fold
  intro W i
  unfold smulRaw
  let f (m : ℕ) (q : IntegratedWord m) := {q with multiplier := fun u => r * q.multiplier u}
  rw [layerFold_map W f,layerFold_mul]
  have he := layerFold_mul_map W (fun _ => id) f a b i
  simp only [List.map_id,id_eq,f,concatWord,mul_left_comm r] at he ⊢
  exact he.symm

def emptyIntegratedWord : IntegratedWord 0 := ⟨[],rfl,fun _ => 1⟩

theorem concatWord_left_one (a : IntegratedWord n) :
    (concatWord emptyIntegratedWord a).cast (zero_add n) = a := by
  apply IntegratedWord.eq_of_word_multiplier
  · rw [IntegratedWord.cast_word]
    rfl
  funext u
  rw [IntegratedWord.cast_multiplier]
  change 1 * a.multiplier (backTimes (fun i => u (Fin.cast (zero_add n) i))) = a.multiplier u
  rw [one_mul]
  congr 1
  funext j
  exact congrArg u (Fin.ext (by simp))

theorem concatWord_right_one (a : IntegratedWord n) :
    concatWord a emptyIntegratedWord = a := by
  apply IntegratedWord.eq_of_word_multiplier
  · simp only [concatWord,emptyIntegratedWord,List.append_nil]
  funext u
  change a.multiplier (frontTimes (n:=0) u) * 1 = a.multiplier u
  rw [mul_one]
  rfl

theorem rawPerm_one_mul (a : RawSeries) : RawPerm (mulRaw oneRaw a) a := by
  apply rawPerm_of_fold
  intro W i
  rw [layerFold_mul,Finset.sum_eq_single (0,i)]
  · change (∑ j : Fin 1, ∑ k : Fin (a i).length,
      W _ (concatWord ([emptyIntegratedWord].get j) ((a i).get k))) = _
    rw [Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro k _
    exact (foldWord_cast W (zero_add i) (concatWord emptyIntegratedWord ((a i).get k))).symm.trans
      (congrArg (W i) (concatWord_left_one _))
  · rintro ⟨m,n⟩ hm hne
    have h : m ≠ 0 := by
      intro e
      subst m
      simp_all
    simp [oneRaw,h]
  · simp

theorem rawPerm_mul_one (a : RawSeries) : RawPerm (mulRaw a oneRaw) a := by
  apply rawPerm_of_fold
  intro W i
  rw [layerFold_mul,Finset.sum_eq_single (i,0)]
  · change (∑ j : Fin (a i).length, ∑ k : Fin 1,
      W _ (concatWord ((a i).get j) ([emptyIntegratedWord].get k))) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_unique]
    exact congrArg (W i) (concatWord_right_one _)
  · rintro ⟨m,n⟩ hm hne
    have h : n ≠ 0 := by
      intro e
      subst n
      simp_all
    simp [oneRaw,h]
  · simp

end Novikov.IntegratedWords
