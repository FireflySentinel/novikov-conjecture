module

public import Novikov.KanStableStep
public import Novikov.AbelianBarHomology
public import Novikov.MultiCocycleExactness
public import Novikov.SimplicialKunnethNaturality

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial TensorProduct

namespace Novikov.StableEM

open MultiCocycle

universe u

variable (s : ℕ) (G : Type u) [AddCommGroup G]

abbrev emSet (p : ℕ) : SSet.{u} where
  obj n := Fin p → Z (s+1) G n
  map f := TypeCat.ofHom fun x j => zmap (s+1) G f (x j)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun x => funext fun j => ?_)
    exact ConcreteCategory.congr_hom ((cocycles (s+1) (base G)).map_id n) (x j)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun x => funext fun j => ?_)
    exact ConcreteCategory.congr_hom ((cocycles (s+1) (base G)).map_comp f g) (x j)

theorem bd_eq (p n : ℕ) (x : (Fin p → Z (s+1) G (op ⦋n+1⦌)) →₀ ℚ) :
    freeSimplicialBoundary (emSet s G p) n x =
      ∑ i : Fin (n+2), (-1:ℚ)^i.val • tupleMap (zmap (s+1) G (SimplexCategory.δ i).op) p x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero,smul_zero,Finset.sum_const_zero]
  | add a b ha hb => simp only [map_add,ha,hb,smul_add,Finset.sum_add_distrib]
  | single g a =>
    rw [freeSimplicialBoundary_single]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [tupleMap_single]
    rfl

theorem barBd_bd (p n : ℕ) (x : (Fin (p+1) → Z (s+1) G (op ⦋n+1⦌)) →₀ ℚ) :
    barBd (Z (s+1) G (op ⦋n⦌)) p (freeSimplicialBoundary (emSet s G (p+1)) n x) =
      freeSimplicialBoundary (emSet s G p) n (barBd (Z (s+1) G (op ⦋n+1⦌)) p x) := by
  rw [bd_eq,bd_eq,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,barBd_tupleMap]

theorem red_bd (p n : ℕ) (x : (Fin p → Z (s+1) G (op ⦋n+1⦌)) →₀ ℚ) :
    red (Z (s+1) G (op ⦋n⦌)) p (freeSimplicialBoundary (emSet s G p) n x) =
      freeSimplicialBoundary (emSet s G p) n (red (Z (s+1) G (op ⦋n+1⦌)) p x) := by
  rw [bd_eq,bd_eq,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,red_tupleMap]

theorem altSum_bd (p n : ℕ) (x : (Fin p → Z (s+1) G (op ⦋n+1⦌)) →₀ ℚ) :
    altSum (Z (s+1) G (op ⦋n⦌)) p (freeSimplicialBoundary (emSet s G p) n x) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • emap (s+1) G p (SimplexCategory.δ i).op
        (altSum (Z (s+1) G (op ⦋n+1⦌)) p x) := by
  rw [bd_eq,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,altSum_tupleMap,← Int.cast_smul_eq_zsmul ℚ ((-1:ℤ)^i.val),Int.cast_pow,
    Int.cast_neg,Int.cast_one]
  rfl

theorem step_lemma (q m : ℕ) (hm : m+1 ≠ (q+1)*(s+1))
    (x : (Fin (q+1) → Z (s+1) G (op ⦋m+1⦌)) →₀ ℚ)
    (hred : red (Z (s+1) G (op ⦋m+1⦌)) (q+1) x = x)
    (hbar : barBd (Z (s+1) G (op ⦋m+1⦌)) q x = 0)
    (b : (Fin (q+2) → Z (s+1) G (op ⦋m⦌)) →₀ ℚ)
    (hb : freeSimplicialBoundary (emSet s G (q+1)) m x = barBd (Z (s+1) G (op ⦋m⦌)) (q+1) b) :
    ∃ (y : (Fin (q+1) → Z (s+1) G (op ⦋m+2⦌)) →₀ ℚ)
      (c : (Fin (q+2) → Z (s+1) G (op ⦋m+1⦌)) →₀ ℚ),
      red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y = y ∧ barBd (Z (s+1) G (op ⦋m+2⦌)) q y = 0 ∧
      red (Z (s+1) G (op ⦋m+1⦌)) (q+2) c = c ∧
      x - freeSimplicialBoundary (emSet s G (q+1)) (m+1) y =
        barBd (Z (s+1) G (op ⦋m+1⦌)) (q+1) c := by
  have hx : ∑ i : Fin (m+2), (-1:ℤ)^i.val • emap (s+1) G (q+1) (SimplexCategory.δ i).op
      (altSum (Z (s+1) G (op ⦋m+1⦌)) (q+1) x) = 0 := by
    rw [← altSum_bd,hb,altSum_barBd]
  obtain ⟨w,hw⟩ := tensor_exact s G (q+1) m hm _ hx
  obtain ⟨y,hy1,hy2⟩ := exists_cycle_altProj (V := Z (s+1) G (op ⦋m+2⦌)) q w
  have hry : barBd (Z (s+1) G (op ⦋m+2⦌)) q (red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y) = 0 := by
    rw [barBd_red,hy1,map_zero]
  have hdy : red (Z (s+1) G (op ⦋m+1⦌)) (q+1) (freeSimplicialBoundary (emSet s G (q+1)) (m+1)
        (red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y)) =
      freeSimplicialBoundary (emSet s G (q+1)) (m+1)
        (red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y) := by
    rw [red_bd,red_red]
  have h1 : barBd (Z (s+1) G (op ⦋m+1⦌)) q (x - freeSimplicialBoundary (emSet s G (q+1)) (m+1)
      (red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y)) = 0 := by
    rw [map_sub,hbar,barBd_bd,hry,map_zero,sub_zero]
  have h2 : altSum (Z (s+1) G (op ⦋m+1⦌)) (q+1)
      (x - freeSimplicialBoundary (emSet s G (q+1)) (m+1)
        (red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y)) = 0 := by
    have e : ∀ i : Fin (m+3), emap (s+1) G (q+1) (SimplexCategory.δ i).op
          (altSum (Z (s+1) G (op ⦋m+2⦌)) (q+1) (red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y)) =
        altProj (Z (s+1) G (op ⦋m+1⦌)) (q+1)
          (emap (s+1) G (q+1) (SimplexCategory.δ i).op w) := by
      intro i
      rw [altSum_red,hy2]
      exact (altProj_map (zmap (s+1) G (SimplexCategory.δ i).op) (q+1) w).symm
    have e' : ∑ i : Fin (m+3), (-1:ℤ)^i.val • altProj (Z (s+1) G (op ⦋m+1⦌)) (q+1)
          (emap (s+1) G (q+1) (SimplexCategory.δ i).op w) =
        altProj (Z (s+1) G (op ⦋m+1⦌)) (q+1) (∑ i : Fin (m+3), (-1:ℤ)^i.val •
          emap (s+1) G (q+1) (SimplexCategory.δ i).op w) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_zsmul]
    rw [map_sub,altSum_bd]
    simp only [e]
    rw [e',hw,altProj_altSum,sub_self]
  obtain ⟨c,hc⟩ := barBd_exact q _ h1 h2
  refine ⟨red (Z (s+1) G (op ⦋m+2⦌)) (q+1) y,red (Z (s+1) G (op ⦋m+1⦌)) (q+2) c,
    red_red y,hry,red_red c,?_⟩
  rw [barBd_red,hc,map_sub,hred,hdy]

def keepMap (p : ℕ) (S : Finset (Fin p)) : emSet s G p ⟶ emSet s G p where
  app n := TypeCat.ofHom fun x => keep (V := Z (s+1) G n) S x
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ (fun x => funext fun j => ?_)
    change (if j ∈ S then zmap (s+1) G f (x j) else 0) =
      zmap (s+1) G f (if j ∈ S then x j else 0)
    split_ifs
    · rfl
    · exact (map_zero _).symm

theorem freeSimplicialMap_eq_mapDomain {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ)
    (x : freeSimplicialChain S n) :
    freeSimplicialMap f n x = Finsupp.mapDomain (fun a => f.app (op ⦋n⦌) a) x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,Finsupp.mapDomain_zero]
  | add a b ha hb => rw [map_add,Finsupp.mapDomain_add,ha,hb]
  | single a r => rw [freeSimplicialMap_single,Finsupp.mapDomain_single]

theorem freeSimplicialMap_keepMap (p n : ℕ) (S : Finset (Fin p))
    (x : (Fin p → Z (s+1) G (op ⦋n⦌)) →₀ ℚ) :
    freeSimplicialMap (keepMap s G p S) n x =
      Finsupp.lmapDomain ℚ ℚ (keep (V := Z (s+1) G (op ⦋n⦌)) S) x :=
  freeSimplicialMap_eq_mapDomain _ _ _

def redChain (p : ℕ) : freeSimplicialComplex (emSet s G p) ⟶ freeSimplicialComplex (emSet s G p) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (red (Z (s+1) G (op ⦋n⦌)) p)) (by
    intro n
    simp only [freeSimplicialComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change freeSimplicialBoundary (emSet s G p) n (red (Z (s+1) G (op ⦋n+1⦌)) p c) =
      red (Z (s+1) G (op ⦋n⦌)) p (freeSimplicialBoundary (emSet s G p) n c)
    exact (red_bd s G p n c).symm)

def splitMap (p : ℕ) : simplicialProduct (emSet s G 1) (emSet s G p) ⟶ emSet s G (p+1) where
  app n := TypeCat.ofHom fun x => Fin.cons (α := fun _ => Z (s+1) G n) (x.1 0) x.2
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ (fun x => funext fun j => ?_)
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl

def joinMap (p : ℕ) : emSet s G (p+1) ⟶ simplicialProduct (emSet s G 1) (emSet s G p) where
  app n := TypeCat.ofHom fun x => (fun _ => x 0,fun k => x k.succ)
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    rfl

theorem join_split (p : ℕ) : joinMap s G p ≫ splitMap s G p = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ (fun x => funext fun l => ?_))
  change Fin.cons (α := fun _ => Z (s+1) G k) (x 0) (fun t => x t.succ) l = x l
  exact congrFun (Fin.cons_self_tail x) l

theorem split_vanish (q n : ℕ) (f : emSet s G 1 ⟶ emSet s G 1)
    (g : emSet s G (q+1) ⟶ emSet s G (q+1)) (T : Finset (Fin (q+2))) (hT : T ≠ Finset.univ)
    (h : ∀ (k : SimplexCategoryᵒᵖ) (x : (simplicialProduct (emSet s G 1) (emSet s G (q+1))).obj k),
      (splitMap s G (q+1)).app k (f.app k x.1,g.app k x.2) =
        keep (V := Z (s+1) G k) T ((splitMap s G (q+1)).app k x))
    (w : (freeSimplicialComplex
      (simplicialProduct (emSet s G 1) (emSet s G (q+1)))).homology n) :
    HomologicalComplex.homologyMap
        (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n
      (HomologicalComplex.homologyMap
        (freeSimplicialComplexMap (simplicialProductMap f g)) n w) = 0 := by
  have key : ∀ x : freeSimplicialChain (simplicialProduct (emSet s G 1) (emSet s G (q+1))) n,
      red (Z (s+1) G (op ⦋n⦌)) (q+2) (freeSimplicialMap (splitMap s G (q+1)) n
        (freeSimplicialMap (simplicialProductMap f g) n x)) = 0 := by
    intro x
    rw [freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain,← Finsupp.mapDomain_comp]
    have e : ((fun a => (splitMap s G (q+1)).app (op ⦋n⦌) a) ∘
          fun a => (simplicialProductMap f g).app (op ⦋n⦌) a) =
        keep (V := Z (s+1) G (op ⦋n⦌)) T ∘ fun a => (splitMap s G (q+1)).app (op ⦋n⦌) a :=
      funext fun x => h _ x
    rw [e,Finsupp.mapDomain_comp]
    exact red_keep T hT _
  obtain ⟨c,rfl⟩ := chainClass_surjective _ n w
  rw [chainClass_natural,chainClass_natural]
  refine (chainClass_zero_iff_boundary _ _ _).mpr ⟨0,?_⟩
  rw [map_zero]
  symm
  exact key c.1

theorem cycleMap_id {S : SSet.{u}} (i : ℕ) (a : simplicialCycles S i) :
    simplicialCycleMap (𝟙 S) i a = a := by
  have key : ∀ x : freeSimplicialChain S i, freeSimplicialMap (𝟙 S) i x = x := fun x => by
    rw [freeSimplicialMap_eq_mapDomain]
    exact Finsupp.mapDomain_id
  exact Subtype.ext (key a.1)

theorem red_homology_zero (q n : ℕ) (hn : n < (q+1)*(s+1)) :
    HomologicalComplex.homologyMap (redChain s G (q+1)) n = 0 := by
  induction q generalizing n with
  | zero =>
    rw [Nat.zero_add,Nat.one_mul] at hn
    refine ModuleCat.hom_ext (LinearMap.ext fun h => ?_)
    obtain ⟨c,rfl⟩ := chainClass_surjective _ n h
    change HomologicalComplex.homologyMap (redChain s G (0+1)) n (chainClass _ n c) = 0
    rw [chainClass_natural]
    refine (chainClass_zero_iff_boundary _ _ _).mpr ⟨0,?_⟩
    rw [map_zero]
    symm
    change red (Z (s+1) G (op ⦋n⦌)) (0+1) c.1 = 0
    have : Subsingleton (Z (s+1) G (op ⦋n⦌)) := subsingleton_cocycles (s+1) (base G) n hn
    exact red_of_subsingleton _
  | succ q ih =>
    have key : ∀ w : (freeSimplicialComplex
          (simplicialProduct (emSet s G 1) (emSet s G (q+1)))).homology n,
        HomologicalComplex.homologyMap
          (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n w = 0 := by
      intro w
      refine simplicialPureCrossClass_induction n (fun w => HomologicalComplex.homologyMap
        (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n w = 0)
        (map_zero (HomologicalComplex.homologyMap
          (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n).hom)
        (fun a b ha hb => ?_) (fun i j hij a b => ?_) w
      · refine (map_add (HomologicalComplex.homologyMap
          (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n).hom a b).trans ?_
        exact (congrArg₂ (·+·) ha hb).trans (add_zero 0)
      · rcases Nat.lt_or_ge i (s+1) with hi | hi
        · have : Subsingleton (Z (s+1) G (op ⦋i⦌)) := subsingleton_cocycles (s+1) (base G) i hi
          have key1 : ∀ x : freeSimplicialChain (emSet s G 1) i,
              freeSimplicialMap (keepMap s G 1 ∅) i x = x := fun x => by
            rw [freeSimplicialMap_eq_mapDomain]
            have e : (fun y => (keepMap s G 1 ∅).app (op ⦋i⦌) y) = id :=
              funext fun y => Subsingleton.elim (α := Fin 1 → Z (s+1) G (op ⦋i⦌)) _ _
            rw [e]
            exact Finsupp.mapDomain_id
          have ea : simplicialCycleMap (keepMap s G 1 ∅) i a = a := Subtype.ext (key1 a.1)
          have e : simplicialPureCrossClass n i j hij a b =
              HomologicalComplex.homologyMap (freeSimplicialComplexMap
                (simplicialProductMap (keepMap s G 1 ∅) (𝟙 (emSet s G (q+1))))) n
                (simplicialPureCrossClass n i j hij a b) := by
            rw [simplicialPureCrossClass_natural,ea,cycleMap_id]
          rw [e]
          refine split_vanish s G q n _ _ (Finset.univ.erase 0) (fun h => ?_) (fun k x => ?_) _
          · have : (0 : Fin (q+2)) ∈ Finset.univ.erase 0 := by
              rw [h]
              exact Finset.mem_univ _
            exact Finset.notMem_erase _ _ this
          · funext l
            refine Fin.cases ?_ (fun t => ?_) l
            · change (if (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) then x.1 0 else 0) =
                if (0 : Fin (q+2)) ∈ Finset.univ.erase 0 then x.1 0 else 0
              rw [ite_eq_right (Finset.notMem_empty _),ite_eq_right (Finset.notMem_erase _ _)]
            · change x.2 t = if t.succ ∈ Finset.univ.erase 0 then x.2 t else 0
              rw [ite_eq_left (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero t,Finset.mem_univ _⟩)]
        · have hj : j < (q+1)*(s+1) := by
            have e : (q+1+1)*(s+1) = (q+1)*(s+1)+(s+1) := Nat.succ_mul _ _
            omega
          have h0 : HomologicalComplex.homologyMap (redChain s G (q+1)) j (chainClass _ j b) = 0 := by
            rw [ih j hj]
            rfl
          rw [chainClass_natural] at h0
          have hb : chainClass _ j b =
              ∑ S ∈ (Finset.univ : Finset (Fin (q+1))).powerset.erase Finset.univ,
                (-(-1:ℚ)^(Finset.univ \ S).card) •
                  chainClass _ j (simplicialCycleMap (keepMap s G (q+1) S) j b) := by
            refine (sub_zero _).symm.trans ?_
            rw [← h0,← map_sub]
            have esm : ∀ S : Finset (Fin (q+1)), (-(-1:ℚ)^(Finset.univ \ S).card) •
                  chainClass _ j (simplicialCycleMap (keepMap s G (q+1) S) j b) =
                chainClass _ j ((-(-1:ℚ)^(Finset.univ \ S).card) •
                  simplicialCycleMap (keepMap s G (q+1) S) j b) := fun S => (map_smul _ _ _).symm
            simp only [esm]
            rw [← map_sum]
            refine congrArg (chainClass _ j) (Subtype.ext ?_)
            rw [AddSubgroupClass.coe_sub,Submodule.coe_sum]
            simp only [Submodule.coe_smul]
            have key3 : ∀ x : freeSimplicialChain (emSet s G (q+1)) j,
                x - red (Z (s+1) G (op ⦋j⦌)) (q+1) x =
                  ∑ S ∈ (Finset.univ : Finset (Fin (q+1))).powerset.erase Finset.univ,
                    (-(-1:ℚ)^(Finset.univ \ S).card) •
                      freeSimplicialMap (keepMap s G (q+1) S) j x := fun x => by
              simp only [freeSimplicialMap_keepMap]
              exact sub_red (V := Z (s+1) G (op ⦋j⦌)) x
            exact key3 b.1
          have hp : simplicialPureCrossClass n i j hij a b =
              ∑ S ∈ (Finset.univ : Finset (Fin (q+1))).powerset.erase Finset.univ,
                (-(-1:ℚ)^(Finset.univ \ S).card) • simplicialPureCrossClass n i j hij a
                  (simplicialCycleMap (keepMap s G (q+1) S) j b) := by
            apply (simplicialKunnethEquiv (emSet s G 1) (emSet s G (q+1)) n).injective
            rw [map_sum]
            simp only [map_smul,simplicialKunneth_pure]
            rw [hb,TensorProduct.tmul_sum,map_sum]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [TensorProduct.tmul_smul,map_smul]
          rw [hp]
          refine (map_sum (HomologicalComplex.homologyMap
            (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n).hom
              _ _).trans (Finset.sum_eq_zero fun S hS => ?_)
          refine (map_smul (HomologicalComplex.homologyMap
            (freeSimplicialComplexMap (splitMap s G (q+1)) ≫ redChain s G (q+2)) n).hom
              _ _).trans (smul_eq_zero_of_right _ ?_)
          have e : simplicialPureCrossClass n i j hij a
                (simplicialCycleMap (keepMap s G (q+1) S) j b) =
              HomologicalComplex.homologyMap (freeSimplicialComplexMap
                (simplicialProductMap (𝟙 (emSet s G 1)) (keepMap s G (q+1) S))) n
                (simplicialPureCrossClass n i j hij a b) := by
            rw [simplicialPureCrossClass_natural,cycleMap_id]
          rw [e]
          obtain ⟨t,ht⟩ : ∃ t, t ∉ S := by
            by_contra hc
            push Not at hc
            exact Finset.ne_of_mem_erase hS (Finset.eq_univ_of_forall hc)
          refine split_vanish s G q n _ _ (insert 0 (S.image Fin.succ)) (fun h => ?_)
            (fun k x => ?_) _
          · have : t.succ ∈ insert 0 (S.image Fin.succ) := by
              rw [h]
              exact Finset.mem_univ _
            simp only [Finset.mem_insert,Fin.succ_ne_zero,false_or,Fin.succ_inj,Finset.mem_image,
              exists_eq_right] at this
            exact ht this
          · funext l
            refine Fin.cases ?_ (fun v => ?_) l
            · change x.1 0 = if (0 : Fin (q+2)) ∈ insert 0 (S.image Fin.succ) then x.1 0 else 0
              rw [ite_eq_left (Finset.mem_insert_self _ _)]
            · change (if v ∈ S then x.2 v else 0) =
                if v.succ ∈ insert 0 (S.image Fin.succ) then x.2 v else 0
              simp only [Finset.mem_insert,Fin.succ_ne_zero,false_or,Fin.succ_inj,Finset.mem_image,
                exists_eq_right]
    have key2 : ∀ x : freeSimplicialChain (emSet s G (q+2)) n, freeSimplicialMap (splitMap s G (q+1)) n
        (freeSimplicialMap (joinMap s G (q+1)) n x) = x := fun x => by
      rw [← freeSimplicialMap_comp,join_split,freeSimplicialMap_eq_mapDomain]
      exact Finsupp.mapDomain_id
    refine ModuleCat.hom_ext (LinearMap.ext fun h => ?_)
    obtain ⟨c,rfl⟩ := chainClass_surjective _ n h
    change HomologicalComplex.homologyMap (redChain s G (q+2)) n (chainClass _ n c) = 0
    have hk := key (chainClass _ n (simplicialCycleMap (joinMap s G (q+1)) n c))
    rw [chainClass_natural] at hk
    rw [chainClass_natural]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) hk
    exact congrArg (red (Z (s+1) G (op ⦋n⦌)) (q+2)) (key2 c.1).symm

theorem emSet_connected (q m : ℕ) (hm : m+1 < (q+1)*(s+1))
    (w : (Fin (q+1) → Z (s+1) G (op ⦋m+1⦌)) →₀ ℚ)
    (hw : freeSimplicialBoundary (emSet s G (q+1)) m w = 0)
    (hr : red (Z (s+1) G (op ⦋m+1⦌)) (q+1) w = w) :
    ∃ c : (Fin (q+1) → Z (s+1) G (op ⦋m+2⦌)) →₀ ℚ,
      freeSimplicialBoundary (emSet s G (q+1)) (m+1) c = w := by
  let w' : (chainDegreeShortComplex (freeSimplicialComplex (emSet s G (q+1))) (m+1)).X₂ := w
  have hz : w' ∈ LinearMap.ker (chainDegreeShortComplex
      (freeSimplicialComplex (emSet s G (q+1))) (m+1)).g.hom := by
    refine LinearMap.mem_ker.mpr ?_
    change (freeSimplicialComplex (emSet s G (q+1))).d (m+1) m w = 0
    rw [freeSimplicialComplex_d]
    exact hw
  have h : HomologicalComplex.homologyMap (redChain s G (q+1)) (m+1)
      (chainClass _ (m+1) ⟨w',hz⟩) = 0 := by
    rw [red_homology_zero s G q (m+1) hm]
    rfl
  rw [chainClass_natural] at h
  obtain ⟨c,hc⟩ := (chainClass_zero_iff_boundary _ _ _).mp h
  refine ⟨c,?_⟩
  change (freeSimplicialComplex (emSet s G (q+1))).d (m+2) (m+1) c =
    red (Z (s+1) G (op ⦋m+1⦌)) (q+1) w at hc
  rw [freeSimplicialComplex_d] at hc
  exact hc.trans hr

theorem bar_exact (hs : 0 < s) (m q : ℕ) (hm : m+1 < (q+2)*(s+1))
    (y : (Fin (q+2) → Z (s+1) G (op ⦋m+1⦌)) →₀ ℚ)
    (hr : red (Z (s+1) G (op ⦋m+1⦌)) (q+2) y = y)
    (hc : freeSimplicialBoundary (emSet s G (q+1)) m
      (barBd (Z (s+1) G (op ⦋m+1⦌)) (q+1) y) = 0) :
    ∃ y' : (Fin (q+2) → Z (s+1) G (op ⦋m+2⦌)) →₀ ℚ,
      red (Z (s+1) G (op ⦋m+2⦌)) (q+2) y' = y' ∧
      freeSimplicialBoundary (emSet s G (q+1)) (m+1) (barBd (Z (s+1) G (op ⦋m+2⦌)) (q+1) y') =
        barBd (Z (s+1) G (op ⦋m+1⦌)) (q+1) y := by
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    by_cases hsm : m+1 < s+1
    · have : Subsingleton (Z (s+1) G (op ⦋m+1⦌)) := subsingleton_cocycles (s+1) (base G) (m+1) hsm
      have hy0 : y = 0 := hr.symm.trans (red_of_subsingleton y)
      refine ⟨0,map_zero _,?_⟩
      rw [hy0]
      simp only [map_zero]
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
      have hxr : red (Z (s+1) G (op ⦋k+1⦌)) (q+2)
            (freeSimplicialBoundary (emSet s G (q+2)) (k+1) y) =
          freeSimplicialBoundary (emSet s G (q+2)) (k+1) y := by
        rw [red_bd,hr]
      have hxb : barBd (Z (s+1) G (op ⦋k+1⦌)) (q+1)
          (freeSimplicialBoundary (emSet s G (q+2)) (k+1) y) = 0 := by
        rw [barBd_bd]
        exact hc
      have hxd : freeSimplicialBoundary (emSet s G (q+2)) k
            (freeSimplicialBoundary (emSet s G (q+2)) (k+1) y) =
          barBd (Z (s+1) G (op ⦋k⦌)) (q+2) 0 := by
        rw [map_zero]
        exact freeSimplicialBoundary_sq_zero (emSet s G (q+2)) k y
      have e2 : (q+1+1)*(s+1) = (q+2)*(s+1) := rfl
      have e3 : (q+1+2)*(s+1) = (q+2)*(s+1)+(s+1) := Nat.succ_mul _ _
      obtain ⟨h,c1,hhr,hhb,hc1r,he⟩ :=
        step_lemma s G (q+1) k (by omega) _ hxr hxb 0 hxd
      have hc1c : freeSimplicialBoundary (emSet s G (q+2)) k
          (barBd (Z (s+1) G (op ⦋k+1⦌)) (q+2) c1) = 0 := by
        rw [← he,map_sub,freeSimplicialBoundary_sq_zero,freeSimplicialBoundary_sq_zero,sub_zero]
      obtain ⟨c2,hc2r,hc2⟩ := ih k (by omega) (q+1) (by omega) c1 hc1r hc1c
      have hwc : freeSimplicialBoundary (emSet s G (q+2)) (k+1)
          (y - h - barBd (Z (s+1) G (op ⦋k+2⦌)) (q+2) c2) = 0 := by
        rw [map_sub,map_sub,hc2,← he]
        exact sub_self _
      have hwr : red (Z (s+1) G (op ⦋k+2⦌)) (q+2)
            (y - h - barBd (Z (s+1) G (op ⦋k+2⦌)) (q+2) c2) =
          y - h - barBd (Z (s+1) G (op ⦋k+2⦌)) (q+2) c2 := by
        rw [map_sub,map_sub,hr,hhr,← barBd_red,hc2r]
      obtain ⟨c3,hc3⟩ := emSet_connected s G (q+1) (k+1) (by omega) _ hwc hwr
      have hz : barBd (Z (s+1) G (op ⦋k+2⦌)) (q+1)
            (y - h - barBd (Z (s+1) G (op ⦋k+2⦌)) (q+2) c2) =
          barBd (Z (s+1) G (op ⦋k+2⦌)) (q+1) y := by
        rw [map_sub,map_sub,hhb,barBd_barBd,sub_zero,sub_zero]
      refine ⟨red (Z (s+1) G (op ⦋k+3⦌)) (q+2) c3,red_red c3,?_⟩
      rw [← barBd_bd,← red_bd,hc3,hwr,hz]

theorem cycles_exact (hs : 0 < s) (n : ℕ) (hrn : s+1 ≤ n) (hn : n+1 < 2*(s+1))
    (z : (Fin 1 → Z (s+1) G (op ⦋n+1⦌)) →₀ ℚ)
    (hz : freeSimplicialBoundary (emSet s G 1) n z = 0) :
    ∃ w : (Fin 1 → Z (s+1) G (op ⦋n+2⦌)) →₀ ℚ,
      freeSimplicialBoundary (emSet s G 1) (n+1) w = z := by
  have hxc : freeSimplicialBoundary (emSet s G 1) n (red (Z (s+1) G (op ⦋n+1⦌)) 1 z) = 0 := by
    rw [← red_bd,hz,map_zero]
  have hxd : freeSimplicialBoundary (emSet s G 1) n (red (Z (s+1) G (op ⦋n+1⦌)) 1 z) =
      barBd (Z (s+1) G (op ⦋n⦌)) 1 0 := by
    rw [map_zero]
    exact hxc
  obtain ⟨h,c,_,_,hcr,he⟩ :=
    step_lemma s G 0 n (by omega) _ (red_red z) (barBd_zero _) 0 hxd
  have hcc : freeSimplicialBoundary (emSet s G 1) n (barBd (Z (s+1) G (op ⦋n+1⦌)) 1 c) = 0 := by
    rw [← he,map_sub,hxc,freeSimplicialBoundary_sq_zero,sub_zero]
  obtain ⟨c2,_,hc2⟩ := bar_exact s G hs n 0 (by omega) c hcr hcc
  have hx : freeSimplicialBoundary (emSet s G 1) (n+1)
      (h + barBd (Z (s+1) G (op ⦋n+2⦌)) 1 c2) = red (Z (s+1) G (op ⦋n+1⦌)) 1 z := by
    rw [map_add,hc2,← he]
    exact add_sub_cancel _ _
  have he0 : z - red (Z (s+1) G (op ⦋n+1⦌)) 1 z =
      Finsupp.single (0 : Fin 1 → Z (s+1) G (op ⦋n+1⦌)) (z.sum fun _ a => a) := by
    have e : (Finset.univ : Finset (Fin 1)).powerset.erase Finset.univ = {∅} := by decide
    have e' : (keep (V := Z (s+1) G (op ⦋n+1⦌)) (∅ : Finset (Fin 1)) :
        (Fin 1 → Z (s+1) G (op ⦋n+1⦌)) → Fin 1 → Z (s+1) G (op ⦋n+1⦌)) = fun _ => 0 :=
      funext fun g => funext fun j => by
        change (if j ∈ (∅ : Finset (Fin 1)) then g j else 0) = 0
        rw [ite_eq_right (Finset.notMem_empty j)]
    have e'' : (Finset.univ \ (∅ : Finset (Fin 1))).card = 1 := by decide
    rw [sub_red,e,Finset.sum_singleton,e'',pow_one,neg_neg,one_smul,e',Finsupp.lmapDomain_apply]
    exact (Finsupp.single_sum z (fun _ a => a) _).symm
  have hd : ∀ (m : ℕ) (a : ℚ), freeSimplicialBoundary (emSet s G 1) m
        (Finsupp.single (0 : Fin 1 → Z (s+1) G (op ⦋m+1⦌)) a) =
      (if Even m then (0:ℚ) else 1) •
        Finsupp.single (0 : Fin 1 → Z (s+1) G (op ⦋m⦌)) a := by
    intro m a
    have e : ∀ i : Fin (m+2), tupleMap (zmap (s+1) G (SimplexCategory.δ i).op) 1
          (Finsupp.single (0 : Fin 1 → Z (s+1) G (op ⦋m+1⦌)) a) =
        Finsupp.single (0 : Fin 1 → Z (s+1) G (op ⦋m⦌)) a := by
      intro i
      rw [tupleMap_single]
      exact congrArg (fun g => Finsupp.single g a) (funext fun _ => map_zero _)
    have e' : (if Even (m+2) then (0:ℚ) else 1) = if Even m then 0 else 1 := by
      simp only [Nat.even_add,even_two,iff_true]
    rw [bd_eq]
    simp only [e]
    rw [← Finset.sum_smul,Fin.sum_univ_eq_sum_range (fun i => (-1:ℚ)^i),neg_one_geom_sum,e']
  obtain ⟨t,ht⟩ : ∃ t : (Fin 1 → Z (s+1) G (op ⦋n+2⦌)) →₀ ℚ,
      freeSimplicialBoundary (emSet s G 1) (n+1) t = z - red (Z (s+1) G (op ⦋n+1⦌)) 1 z := by
    rcases Nat.even_or_odd n with hev | hodd
    · refine ⟨Finsupp.single 0 (z.sum fun _ a => a),?_⟩
      rw [hd,ite_eq_right (Nat.not_even_iff_odd.mpr hev.add_one),one_smul,he0]
    · refine ⟨0,?_⟩
      have h0 : freeSimplicialBoundary (emSet s G 1) n
          (z - red (Z (s+1) G (op ⦋n+1⦌)) 1 z) = 0 := by
        rw [map_sub,hz,hxc,sub_zero]
      rw [he0,hd,ite_eq_right (Nat.not_even_iff_odd.mpr hodd),one_smul,
        Finsupp.single_eq_zero] at h0
      rw [map_zero,he0,h0,Finsupp.single_zero]
  refine ⟨h + barBd (Z (s+1) G (op ⦋n+2⦌)) 1 c2 + t,?_⟩
  rw [map_add,hx,ht]
  exact add_sub_cancel _ _

def cocycleEquiv (m : ℕ) :
    Z (s+1) G (op ⦋m⦌) ≃ (cocycleFunctor G (s+1)).obj (op ⦋m⦌ₛ) where
  toFun a := ⟨a.1,fun c => congrFun a.2 c⟩
  invFun v := ⟨v.1,funext v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sface_cocycleEquiv (m : ℕ) (i : Fin (m+2)) (a : Z (s+1) G (op ⦋m+1⦌)) :
    sface (cocycleFunctor G (s+1)) (cofaceEmb i) (cocycleEquiv s G (m+1) a) =
      cocycleEquiv s G m (zmap (s+1) G (SimplexCategory.δ i).op a) := by
  refine Subtype.ext (funext fun e => ?_)
  rw [sface_cocycle]
  have h : StrictMono (fun t => (SimplexCategory.δ i).toOrderHom (e t)) :=
    (cofaceEmb i).strictMono.comp e.strictMono
  change a.1 (e.trans (cofaceEmb i)) =
    dite (StrictMono (fun t => (SimplexCategory.δ i).toOrderHom (e t)))
      (fun h => a.1 (OrderEmbedding.ofStrictMono _ h)) (fun _ => (0 : G))
  simp only [h,↓reduceDIte]
  refine congrArg a.1 (DFunLike.ext _ _ fun t => ?_)
  rw [OrderEmbedding.coe_ofStrictMono]
  rfl

theorem chainBd_cocycle (m : ℕ) (x : (Fin 1 → Z (s+1) G (op ⦋m+1⦌)) →₀ ℚ) :
    chainBd (cocycleFunctor G (s+1)) m
        (Finsupp.mapDomain (fun g => cocycleEquiv s G (m+1) (g 0)) x) =
      Finsupp.mapDomain (fun g => cocycleEquiv s G m (g 0))
        (freeSimplicialBoundary (emSet s G 1) m x) := by
  rw [bd_eq]
  induction x using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero,map_zero,smul_zero,Finset.sum_const_zero]
  | add a b ha hb =>
    simp only [Finsupp.mapDomain_add,map_add,ha,hb,smul_add,Finset.sum_add_distrib]
  | single g r =>
    have e : (Finsupp.single (cocycleEquiv s G (m+1) (g 0)) r) =
        r • Finsupp.single (cocycleEquiv s G (m+1) (g 0)) (1:ℚ) := by
      rw [Finsupp.smul_single_one]
    rw [Finsupp.mapDomain_single,e,map_smul,chainBd_single,Finset.smul_sum,
      Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finsupp.mapDomain_smul,tupleMap_single,Finsupp.mapDomain_single,sface_cocycleEquiv,
      smul_comm,Finsupp.smul_single_one,← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,
      Int.cast_one]

end Novikov.StableEM

namespace Novikov

universe u

theorem stableExactness : StableExactness.{u} := by
  intro G _ r n hr hrn hn z hz
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  let e : ∀ m, (cocycleFunctor G (s+1)).obj (op ⦋m⦌ₛ) → Fin 1 → MultiCocycle.Z (s+1) G (op ⦋m⦌) :=
    fun m v _ => (StableEM.cocycleEquiv s G m).symm v
  have hce : ∀ (m : ℕ) (x : (cocycleFunctor G (s+1)).obj (op ⦋m⦌ₛ) →₀ ℚ),
      Finsupp.mapDomain (fun g => StableEM.cocycleEquiv s G m (g 0))
        (Finsupp.mapDomain (e m) x) = x := by
    intro m x
    have h : (fun g => StableEM.cocycleEquiv s G m (g 0)) ∘ e m = id :=
      funext fun v => (StableEM.cocycleEquiv s G m).apply_symm_apply v
    rw [← Finsupp.mapDomain_comp,h,Finsupp.mapDomain_id]
  have hinj : Function.Injective (Finsupp.mapDomain (M := ℚ)
      (fun g : Fin 1 → MultiCocycle.Z (s+1) G (op ⦋n⦌) => StableEM.cocycleEquiv s G n (g 0))) :=
    Finsupp.mapDomain_injective fun a b h => funext fun j => by
      rw [Subsingleton.elim j 0]
      exact (StableEM.cocycleEquiv s G n).injective h
  have hz0 : freeSimplicialBoundary (StableEM.emSet s G 1) n (Finsupp.mapDomain (e (n+1)) z) = 0 := by
    refine hinj ?_
    rw [← StableEM.chainBd_cocycle,hce,hz,Finsupp.mapDomain_zero]
  obtain ⟨w,hw⟩ := StableEM.cycles_exact s G (by omega) n hrn hn _ hz0
  refine ⟨Finsupp.mapDomain (fun g => StableEM.cocycleEquiv s G (n+2) (g 0)) w,?_⟩
  rw [StableEM.chainBd_cocycle,hw,hce]

end Novikov
