module

public import Novikov.GrassmannSpanning
public import Novikov.SimplicialKunnethNaturality
public import Novikov.TorusFraming
public import Novikov.ProjectivePontryaginNumbers

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Set Function Polynomial TensorProduct
open Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov.Serre

section Pair

variable (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [Monoid A] [Monoid B]
  [ContinuousMul A] [ContinuousMul B]

def classifyingPair :
    simplicialProduct (monoidClassifying A) (monoidClassifying B) ⟶ monoidClassifying (A × B) where
  app n := TypeCat.ofHom fun p => show PontryaginDef.classifyingSimplex (A × B) n.unop from
    { obj := fun _ => SingleObj.star _
      map := fun u => show C(SimplexWeight n.unop, A × B) from
        ContinuousMap.prodMk (show C(SimplexWeight n.unop, A) from (asClassifyingSimplex p.1).map u)
          (show C(SimplexWeight n.unop, B) from (asClassifyingSimplex p.2).map u)
      map_id := fun i => by
        have a : (show C(SimplexWeight n.unop, A) from (asClassifyingSimplex p.1).map (𝟙 i)) = 1 :=
          (asClassifyingSimplex p.1).map_id i
        have b : (show C(SimplexWeight n.unop, B) from (asClassifyingSimplex p.2).map (𝟙 i)) = 1 :=
          (asClassifyingSimplex p.2).map_id i
        change ContinuousMap.prodMk _ _ = (1 : C(SimplexWeight n.unop, A × B))
        rw [a,b]
        rfl
      map_comp := fun u v => by
        have a : (show C(SimplexWeight n.unop, A) from (asClassifyingSimplex p.1).map (u ≫ v)) =
            (show C(SimplexWeight n.unop, A) from (asClassifyingSimplex p.1).map v) *
              (show C(SimplexWeight n.unop, A) from (asClassifyingSimplex p.1).map u) :=
          (asClassifyingSimplex p.1).map_comp u v
        have b : (show C(SimplexWeight n.unop, B) from (asClassifyingSimplex p.2).map (u ≫ v)) =
            (show C(SimplexWeight n.unop, B) from (asClassifyingSimplex p.2).map v) *
              (show C(SimplexWeight n.unop, B) from (asClassifyingSimplex p.2).map u) :=
          (asClassifyingSimplex p.2).map_comp u v
        change ContinuousMap.prodMk _ _ = ContinuousMap.prodMk _ _ * ContinuousMap.prodMk _ _
        rw [a,b]
        rfl }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    refine singleObj_functor_ext (fun _ _ _ => ?_)
    rfl

variable {A B}

theorem classifyingPair_natural {A' B' : Type} [TopologicalSpace A'] [TopologicalSpace B']
    [Monoid A'] [Monoid B'] [ContinuousMul A'] [ContinuousMul B'] (f : A →ₜ* A') (g : B →ₜ* B') :
    simplicialProductMap (monoidClassifyingMap f) (monoidClassifyingMap g) ≫ classifyingPair A' B' =
      classifyingPair A B ≫ monoidClassifyingMap
        ((f.comp (ContinuousMonoidHom.fst A B)).prod (g.comp (ContinuousMonoidHom.snd A B))) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  refine singleObj_functor_ext (fun _ _ _ => ?_)
  rfl

end Pair

def specialBlock (d e : ℕ) : specialMatrices d × specialMatrices e →ₜ* specialMatrices (d+e) where
  toFun p := ⟨⟨blockSum p.1.val.val p.2.val.val,(mem_orthogonalGroup_iff (Fin (d+e)) ℝ).mpr (by
    change blockSum p.1.val.val p.2.val.val * (blockSum p.1.val.val p.2.val.val)ᵀ = 1
    have a : p.1.val.val * p.1.val.valᵀ = 1 :=
      (mem_orthogonalGroup_iff (Fin d) ℝ).mp p.1.val.property
    have b : p.2.val.val * p.2.val.valᵀ = 1 :=
      (mem_orthogonalGroup_iff (Fin e) ℝ).mp p.2.val.property
    rw [blockSum_transpose,blockSum_mul,a,b,blockSum_one])⟩,
    (mem_specialMatrices _).mpr (by
      change (blockSum p.1.val.val p.2.val.val).det = 1
      rw [det_blockSum,specialMatrices_det,specialMatrices_det,one_mul])⟩
  map_one' := Subtype.ext (Subtype.ext (blockSum_one d e))
  map_mul' x y := Subtype.ext (Subtype.ext
    (blockSum_mul x.1.val.val x.2.val.val y.1.val.val y.2.val.val).symm)
  continuous_toFun := ((continuous_blockSum
    ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst)
    ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).subtype_mk
      _).subtype_mk _

def blockClassifying (d e : ℕ) : simplicialProduct (monoidClassifying (specialMatrices d))
    (monoidClassifying (specialMatrices e)) ⟶ monoidClassifying (specialMatrices (d+e)) :=
  classifyingPair _ _ ≫ monoidClassifyingMap (specialBlock d e)

def pontryaginTotal (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (d : ℕ) :
    (a : ℕ) → simplicialEvenCohomologyRing (monoidClassifying (specialMatrices d)) := fun a =>
  match a with
  | 0 => 1
  | j+1 => DirectSum.of (simplicialEvenCohomology (monoidClassifying (specialMatrices d))) (2*(j+1))
      (universalEvenClass j (c j) d)

theorem isEvenGrade_pontryaginTotal (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (d a : ℕ) :
    IsEvenGrade (monoidClassifying (specialMatrices d)) (2*a) (pontryaginTotal c d a) := by
  cases a with
  | zero => exact isEvenGrade_one _
  | succ j => exact ⟨_,rfl⟩

theorem isEvenGrade_map {S T : SSet.{0}} (f : S ⟶ T) {n : ℕ} {x : simplicialEvenCohomologyRing T}
    (h : IsEvenGrade T n x) : IsEvenGrade S n (simplicialEvenPullback f x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,simplicialEvenPullback_of f n a⟩

theorem isEvenGrade_sum {S : SSet.{0}} {n : ℕ} {ι : Type*} (s : Finset ι)
    (x : ι → simplicialEvenCohomologyRing S) (h : ∀ l ∈ s, IsEvenGrade S n (x l)) :
    IsEvenGrade S n (∑ l ∈ s,x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by rw [Finset.sum_empty,map_zero]⟩
  | insert a s ha ih =>
    obtain ⟨u,hu⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨v,hv⟩ := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    exact ⟨u+v,by rw [Finset.sum_insert ha,hu,hv,map_add]⟩

theorem classPullback_eq_of_homology {S T : SSet.{0}} {f g : S ⟶ T}
    (h : ∀ (n : ℕ) (x : (freeSimplicialComplex S).homology n),
      freeHomologyMap f n x = freeHomologyMap g n x) :
    simplicialEvenPullback f = simplicialEvenPullback g := by
  refine DirectSum.ringHom_ext fun n a => ?_
  rw [simplicialEvenPullback_of,simplicialEvenPullback_of]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology]
  exact congrArg a (h _ x)

theorem universalEvenClass_include (j : ℕ) {c : LinearStableCochain (4*(j+1))}
    (hc : IsLinearStableCocycle c) {a N : ℕ} (h : a ≤ N) :
    simplicialClassPullback (monoidClassifyingMap (specialInclude h)) (2*(2*(j+1)))
      (universalEvenClass j c N) = universalEvenClass j c a := by
  have key : ∀ (m n : ℕ) (e : m = n) (x : simplicialFreeCohomology
        (monoidClassifying (specialMatrices N)) m)
      (y : simplicialFreeCohomology (monoidClassifying (specialMatrices a)) m),
      simplicialClassPullback (monoidClassifyingMap (specialInclude h)) m x = y →
        simplicialClassPullback (monoidClassifyingMap (specialInclude h)) n (e ▸ x) = e ▸ y := by
    intro m n e x y hxy
    subst e
    exact hxy
  exact key _ _ (show 4*(j+1) = 2*(2*(j+1)) by omega) _ _ (universalClass_include hc h)

theorem pontryaginTotal_include (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) {a N : ℕ} (h : a ≤ N) (m : ℕ) :
    simplicialEvenPullback (monoidClassifyingMap (specialInclude h)) (pontryaginTotal c N m) =
      pontryaginTotal c a m := by
  cases m with
  | zero => exact map_one _
  | succ j =>
    change simplicialEvenPullback _ (DirectSum.of _ _ _) = DirectSum.of _ _ _
    rw [simplicialEvenPullback_of,universalEvenClass_include j (hc j) h]

theorem exists_block_conjugator {d α e β : ℕ} (h : 0 < α+β) :
    ∃ b : specialMatrices ((d+α)+(e+β)), ∀ (x : specialMatrices d) (y : specialMatrices e),
      specialBlock (d+α) (e+β) (specialInclude (Nat.le_add_right d α) x,
          specialInclude (Nat.le_add_right e β) y) =
        b * specialInclude (show d+e ≤ (d+α)+(e+β) by omega) (specialBlock d e (x,y)) * b⁻¹ := by
  have size : (d+e)+(α+β) = (d+α)+(e+β) := by omega
  let σ : Fin ((d+α)+(e+β)) ≃ Fin ((d+α)+(e+β)) :=
    (middleSwap d α e β).trans (finCongr size)
  let P : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ := (1 : Matrix _ _ ℝ).submatrix σ id
  have PP : P * Pᵀ = 1 := by
    change (1 : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ).submatrix σ (Equiv.refl _) *
      ((1 : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ).submatrix σ id)ᵀ = 1
    rw [transpose_submatrix,transpose_one]
    change (1 : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ).submatrix σ (Equiv.refl _) *
      (1 : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ).submatrix (Equiv.refl _) σ = 1
    rw [submatrix_mul_equiv,Matrix.one_mul,submatrix_one_equiv]
  have dP : P.det * P.det = 1 := by
    have h := congrArg det PP
    rwa [det_mul,det_transpose,det_one] at h
  let last : Fin ((d+α)+(e+β)) := ⟨(d+α)+(e+β)-1,by omega⟩
  let s : Fin ((d+α)+(e+β)) → ℝ := fun i => if i = last then P.det else 1
  have ss : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal,←diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    simp only [s]
    split_ifs
    · exact dP
    · exact one_mul 1
  have ds : (diagonal s).det = P.det := by
    rw [det_diagonal]
    simp only [s]
    rw [Finset.prod_ite_eq' Finset.univ last fun _ => P.det,ite_eq_left (Finset.mem_univ _)]
  have orth : (P * diagonal s) * (P * diagonal s)ᵀ = 1 := by
    rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc,←Matrix.mul_assoc (diagonal s),ss,
      Matrix.one_mul,PP]
  let b : specialMatrices ((d+α)+(e+β)) :=
    ⟨⟨P * diagonal s,(mem_orthogonalGroup_iff (Fin ((d+α)+(e+β))) ℝ).mpr orth⟩,
      (mem_specialMatrices _).mpr (by
        change (P * diagonal s).det = 1
        rw [det_mul,ds,dP])⟩
  refine ⟨b,fun x y => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine Subtype.ext (Subtype.ext ?_)
  set L := specialBlock (d+α) (e+β) (specialInclude (Nat.le_add_right d α) x,
    specialInclude (Nat.le_add_right e β) y) with hL
  set R := specialInclude (show d+e ≤ (d+α)+(e+β) by omega) (specialBlock d e (x,y)) with hR
  change L.val.val * (P * diagonal s) = (P * diagonal s) * R.val.val
  have incl : ∀ {a m : ℕ} (g : specialMatrices a),
      (specialInclude (Nat.le_add_right a m) g).val.val = blockSum g.val.val 1 := by
    intro a m g
    refine Matrix.ext fun i j => ?_
    rw [specialInclude_val]
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [blockSum_left_left,dite_eq_left (show (Fin.castAdd m i).val < a ∧
          (Fin.castAdd m j).val < a from ⟨i.isLt,j.isLt⟩)]
        rfl
      | right j =>
        rw [blockSum_left_right,dite_eq_right,ite_eq_right]
        · intro c
          have v := congrArg Fin.val c
          simp only [Fin.val_castAdd,Fin.val_natAdd] at v
          have := i.isLt
          omega
        · rintro ⟨-,c⟩
          simp only [Fin.val_natAdd] at c
          omega
    | right i =>
      rw [dite_eq_right (by
        rintro ⟨c,-⟩
        simp only [Fin.val_natAdd] at c
        omega)]
      induction j using Fin.addCases with
      | left j =>
        rw [blockSum_right_left,ite_eq_right]
        intro c
        have v := congrArg Fin.val c
        simp only [Fin.val_castAdd,Fin.val_natAdd] at v
        have := j.isLt
        omega
      | right j =>
        rw [blockSum_right_right,one_apply]
        exact if_congr (by simp only [Fin.ext_iff,Fin.val_natAdd]; omega) rfl rfl
  have Rm : R.val.val = (blockSum (blockSum x.val.val y.val.val)
      (1 : Matrix (Fin (α+β)) (Fin (α+β)) ℝ)).submatrix (finCongr size.symm)
        (finCongr size.symm) := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun₂ (incl (m := α+β) (specialBlock d e (x,y))) (finCongr size.symm i)
      (finCongr size.symm j)
    rw [submatrix_apply]
    refine Eq.trans ?_ h
    rw [hR,specialInclude_val,specialInclude_val]
    exact dite_congr rfl (fun _ => rfl) fun _ => if_congr
      (by rw [Fin.ext_iff,Fin.ext_iff]; rfl) rfl rfl
  have Lm : L.val.val = blockSum (blockSum x.val.val (1 : Matrix (Fin α) (Fin α) ℝ))
      (blockSum y.val.val (1 : Matrix (Fin β) (Fin β) ℝ)) := by
    change blockSum _ _ = _
    rw [incl,incl]
  have key : L.val.val * P = P * R.val.val := by
    have sq : L.val.val = R.val.val.submatrix σ σ := by
      rw [Lm,Rm,blockSum_middleSwap,blockSum_one]
      rfl
    rw [sq]
    change (R.val.val.submatrix σ σ) *
        (1 : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ).submatrix σ (Equiv.refl _) =
      (1 : Matrix (Fin ((d+α)+(e+β))) (Fin ((d+α)+(e+β))) ℝ).submatrix σ (Equiv.refl _) *
        R.val.val.submatrix (Equiv.refl _) (Equiv.refl _)
    rw [submatrix_mul_equiv,submatrix_mul_equiv,Matrix.mul_one,Matrix.one_mul]
  have fixed : R.val.val * diagonal s = diagonal s * R.val.val := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal,diagonal_mul]
    have off : ∀ i j : Fin ((d+α)+(e+β)), i ≠ j → (i = last ∨ j = last) → R.val.val i j = 0 := by
      intro i j ne l
      rw [hR,specialInclude_val,dite_eq_right,ite_eq_right ne]
      rintro ⟨hi,hj⟩
      rcases l with l | l
      · rw [l] at hi
        change (d+α)+(e+β)-1 < d+e at hi
        omega
      · rw [l] at hj
        change (d+α)+(e+β)-1 < d+e at hj
        omega
    by_cases ij : i = j
    · rw [ij,mul_comm]
    by_cases l : i = last ∨ j = last
    · rw [off i j ij l,zero_mul,mul_zero]
    push Not at l
    simp only [s,ite_eq_right l.1,ite_eq_right l.2,mul_one,one_mul]
  calc L.val.val * (P * diagonal s) = P * (R.val.val * diagonal s) := by
        rw [←Matrix.mul_assoc,key,Matrix.mul_assoc]
    _ = (P * diagonal s) * R.val.val := by rw [fixed,Matrix.mul_assoc]

theorem blockClassifying_include {d e D E : ℕ} (hd : d ≤ D) (he : e ≤ E)
    (h : d+e ≤ D+E) :
    simplicialEvenPullback (simplicialProductMap (monoidClassifyingMap (specialInclude hd))
        (monoidClassifyingMap (specialInclude he)) ≫ blockClassifying D E) =
      simplicialEvenPullback (blockClassifying d e ≫ monoidClassifyingMap (specialInclude h)) := by
  obtain ⟨α,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨β,rfl⟩ := Nat.exists_eq_add_of_le he
  refine classPullback_eq_of_homology fun n x => ?_
  have left : simplicialProductMap (monoidClassifyingMap (specialInclude hd))
      (monoidClassifyingMap (specialInclude he)) ≫ blockClassifying (d+α) (e+β) =
      classifyingPair _ _ ≫ monoidClassifyingMap ((specialBlock (d+α) (e+β)).comp
        (((specialInclude hd).comp (ContinuousMonoidHom.fst _ _)).prod
          ((specialInclude he).comp (ContinuousMonoidHom.snd _ _)))) := by
    unfold blockClassifying
    rw [←Category.assoc,classifyingPair_natural,Category.assoc,←monoidClassifyingMap_comp]
  have right : blockClassifying d e ≫ monoidClassifyingMap (specialInclude h) =
      classifyingPair _ _ ≫ monoidClassifyingMap ((specialInclude h).comp (specialBlock d e)) := by
    unfold blockClassifying
    rw [Category.assoc,←monoidClassifyingMap_comp]
  rw [left,right,freeHomologyMap_comp_apply,freeHomologyMap_comp_apply]
  by_cases z : α+β = 0
  · have a0 : α = 0 := by omega
    have b0 : β = 0 := by omega
    subst a0 b0
    have same : (specialBlock (d+0) (e+0)).comp
        (((specialInclude hd).comp (ContinuousMonoidHom.fst _ _)).prod
          ((specialInclude he).comp (ContinuousMonoidHom.snd _ _))) =
        (specialInclude h).comp (specialBlock d e) := by
      refine ContinuousMonoidHom.ext fun p => ?_
      have e1 : specialInclude hd p.1 = p.1 := DFunLike.congr_fun (specialInclude_self d) p.1
      have e2 : specialInclude he p.2 = p.2 := DFunLike.congr_fun (specialInclude_self e) p.2
      have e3 : specialInclude h (specialBlock d e p) = specialBlock d e p :=
        DFunLike.congr_fun (specialInclude_self (d+e)) (specialBlock d e p)
      change specialBlock d e (specialInclude hd p.1,specialInclude he p.2) =
        specialInclude h (specialBlock d e p)
      rw [e1,e2,e3]
    rw [same]
  obtain ⟨b,hb⟩ := exists_block_conjugator (d := d) (α := α) (e := e) (β := β) (by omega)
  exact (specialConjugate_homology b _ _ (fun p => hb p.1 p.2) n _).symm

def torusEvenRoots (r : ℕ) : ℕ → simplicialEvenCohomologyRing (torusClassifyingSimplicialSet r) :=
  fun a => torusRootHom r (squareElementary r a)

theorem pontryaginTotal_torus (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hn : ∀ j, LinearNormalizedPontryagin j (c j))
    (r N : ℕ) (h : 2*r ≤ N) (a : ℕ) :
    simplicialEvenPullback (torusSpecialClassifying r N h) (pontryaginTotal c N a) =
      torusEvenRoots r a := by
  cases a with
  | zero =>
    have e : squareElementary r 0 = 1 := by
      unfold squareElementary
      rw [Finset.powersetCard_zero,Finset.sum_singleton,Finset.prod_empty]
    change simplicialEvenPullback _ 1 = torusRootHom r (squareElementary r 0)
    rw [e,map_one,map_one]
  | succ j => exact universalEvenClass_torus r N j h (hc j) (hn j)

theorem elementary_split {R : Type*} [CommSemiring R] {r s : ℕ} (y : Fin (r+s) → R) (n : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (Fin (r+s))).powersetCard n,∏ l ∈ u,y l =
      ∑ a ∈ Finset.range (n+1),
        (∑ u ∈ (Finset.univ : Finset (Fin r)).powersetCard a,∏ l ∈ u,y (Fin.castAdd s l)) *
          ∑ u ∈ (Finset.univ : Finset (Fin s)).powersetCard (n-a),∏ l ∈ u,y (Fin.natAdd r l) := by
  have coeffs : ∀ (m : ℕ) (z : Fin m → R) (k : ℕ),
      (∏ l,(1 + C (z l) * X)).coeff k =
        ∑ u ∈ (Finset.univ : Finset (Fin m)).powersetCard k,∏ l ∈ u,z l := by
    intro m z k
    rw [Finset.prod_one_add,finsetSum_coeff]
    have term : ∀ u : Finset (Fin m),(∏ l ∈ u,C (z l) * X).coeff k =
        if u.card = k then ∏ l ∈ u,z l else 0 := by
      intro u
      rw [Finset.prod_mul_distrib,Finset.prod_const,←map_prod,coeff_C_mul_X_pow]
      exact if_congr eq_comm rfl rfl
    rw [Finset.sum_congr rfl fun u _ => term u,←Finset.sum_filter,Finset.powersetCard_eq_filter]
  rw [←coeffs,Fin.prod_univ_add,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun a _ => by rw [coeffs,coeffs]

theorem torusEvenRoots_pair (r s n : ℕ) :
    simplicialEvenPullback (torusPair (simplicialProductFst (torusClassifyingSimplicialSet r)
        (torusClassifyingSimplicialSet s)) (simplicialProductSnd _ _)) (torusEvenRoots (r+s) n) =
      ∑ a ∈ Finset.range (n+1),
        simplicialEvenPullback (simplicialProductFst _ _) (torusEvenRoots r a) *
          simplicialEvenPullback (simplicialProductSnd _ _) (torusEvenRoots s (n-a)) := by
  set f := simplicialProductFst (torusClassifyingSimplicialSet r)
    (torusClassifyingSimplicialSet s) with hf
  set g := simplicialProductSnd (torusClassifyingSimplicialSet r)
    (torusClassifyingSimplicialSet s) with hg
  have roots : ∀ (i a : ℕ),torusEvenRoots i a =
      ∑ u ∈ (Finset.univ : Finset (Fin i)).powersetCard a,∏ l ∈ u,torusChernRingRoot i l^2 := by
    intro i a
    unfold torusEvenRoots squareElementary torusRootHom
    simp only [map_sum,map_prod,map_pow,MvPolynomial.eval₂Hom_X']
  have first : ∀ l : Fin r,simplicialEvenPullback (torusPair f g)
      (torusChernRingRoot (r+s) (Fin.castAdd s l)) =
        simplicialEvenPullback f (torusChernRingRoot r l) := by
    intro l
    unfold torusChernRingRoot
    rw [←RingHom.comp_apply,←RingHom.comp_apply,simplicialEvenPullback_comp,
      simplicialEvenPullback_comp,torusPair_castAdd]
  have second : ∀ l : Fin s,simplicialEvenPullback (torusPair f g)
      (torusChernRingRoot (r+s) (Fin.natAdd r l)) =
        simplicialEvenPullback g (torusChernRingRoot s l) := by
    intro l
    unfold torusChernRingRoot
    rw [←RingHom.comp_apply,←RingHom.comp_apply,simplicialEvenPullback_comp,
      simplicialEvenPullback_comp,torusPair_natAdd]
  simp only [roots,map_sum,map_prod,map_pow]
  rw [elementary_split]
  simp only [first,second]

theorem torus_block_matrix {r s N : ℕ} (hr : 2*r ≤ 2*r) (hs : 2*s ≤ 2*s) (h : 2*(r+s) ≤ N)
    (hN : N = 2*r+2*s) (t : Fin r → RealCircle) (t' : Fin s → RealCircle) :
    (specialBlock (2*r) (2*s) (specialInclude hr (specialRealification r (torusUnitaryDiagonal r t)),
      specialInclude hs (specialRealification s (torusUnitaryDiagonal s t')))).val.val =
      (specialInclude h (specialRealification (r+s) (torusUnitaryDiagonal (r+s)
        (Fin.append t t')))).val.val.submatrix (finCongr hN.symm) (finCongr hN.symm) := by
  subst hN
  have e : 2*(r+s) = 2*r+2*s := by ring
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [toLin'_apply,toLin'_apply]
  change blockSum _ _ *ᵥ v = (specialInclude h (specialRealification (r+s)
    (torusUnitaryDiagonal (r+s) (Fin.append t t')))).val.val *ᵥ v
  rw [blockSum_mulVec]
  funext k
  have small : ∀ (m : ℕ) (hm : 2*m ≤ 2*m) (u : Fin m → RealCircle) (w : Fin (2*m) → ℝ),
      (specialInclude hm (specialRealification m (torusUnitaryDiagonal m u))).val.val *ᵥ w =
        torusRotation u w := by
    intro m hm u w
    funext j
    rw [torusSpecial_mulVec,dite_eq_left j.isLt]
    rfl
  rw [small,small,torusSpecial_mulVec,dite_eq_left (show k.val < 2*(r+s) by have := k.isLt; omega),
    torusRotation_append t t' e]
  refine congrArg₂ (fun a b => Fin.append a b k) (congrArg (torusRotation t) ?_)
    (congrArg (torusRotation t') ?_)
  · exact funext fun a => congrArg v (Fin.ext rfl)
  · exact funext fun a => congrArg v (Fin.ext rfl)

theorem torus_block_classifying (r s : ℕ) (h : 2*(r+s) ≤ 2*r+2*s) :
    simplicialProductMap (torusSpecialClassifying r (2*r) le_rfl)
        (torusSpecialClassifying s (2*s) le_rfl) ≫ blockClassifying (2*r) (2*s) =
      torusPair (simplicialProductFst (torusClassifyingSimplicialSet r)
        (torusClassifyingSimplicialSet s)) (simplicialProductSnd _ _) ≫
          torusSpecialClassifying (r+s) (2*r+2*s) h := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  let p1 : AdditiveBarSimplex (Fin r → RealCircle) n.unop := p.1
  let p2 : AdditiveBarSimplex (Fin s → RealCircle) n.unop := p.2
  refine singleObj_functor_ext (fun i j u => ?_)
  refine ContinuousMap.ext fun x => ?_
  have sub : (torusAppend p1 p2).vertices j x - (torusAppend p1 p2).vertices i x =
      Fin.append (p1.vertices j x - p1.vertices i x) (p2.vertices j x - p2.vertices i x) := by
    funext l
    induction l using Fin.addCases with
    | left l =>
      change Fin.append (p1.vertices j x) (p2.vertices j x) (Fin.castAdd s l) -
        Fin.append (p1.vertices i x) (p2.vertices i x) (Fin.castAdd s l) = _
      rw [Fin.append_left,Fin.append_left,Fin.append_left]
      rfl
    | right l =>
      change Fin.append (p1.vertices j x) (p2.vertices j x) (Fin.natAdd r l) -
        Fin.append (p1.vertices i x) (p2.vertices i x) (Fin.natAdd r l) = _
      rw [Fin.append_right,Fin.append_right,Fin.append_right]
      rfl
  change specialBlock (2*r) (2*s)
      (specialInclude le_rfl (specialRealification r (torusUnitaryDiagonal r
        (p1.vertices j x - p1.vertices i x))),
      specialInclude le_rfl (specialRealification s (torusUnitaryDiagonal s
        (p2.vertices j x - p2.vertices i x)))) =
    specialInclude h (specialRealification (r+s) (torusUnitaryDiagonal (r+s)
      ((torusAppend p1 p2).vertices j x - (torusAppend p1 p2).vertices i x)))
  rw [sub]
  refine Subtype.ext (Subtype.ext ?_)
  exact (torus_block_matrix le_rfl le_rfl h rfl _ _).trans (by
    rw [finCongr_refl]
    rfl)

def torusClasses (D p : ℕ) :
    Set ((freeSimplicialComplex (monoidClassifying (specialMatrices D))).homology p) :=
  {x | ∃ (R : ℕ) (h : D ≤ 2*R) (t : (freeSimplicialComplex
      (torusClassifyingSimplicialSet R)).homology p),
    freeHomologyMap (monoidClassifyingMap (specialInclude h)) p x =
      freeHomologyMap (torusSpecialClassifying R (2*R) le_rfl) p t}

theorem span_torusClasses (D p : ℕ) (hp : p < D) :
    Submodule.span ℚ (torusClasses D p) = ⊤ := by
  cases p with
  | zero =>
    refine Submodule.eq_top_iff'.mpr fun x => Submodule.subset_span ?_
    refine ⟨D,by omega,?_⟩
    have one : ∀ (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A],
        Subsingleton ((monoidClassifying A).obj (op ⦋0⦌)) := by
      intro A _ _ _
      refine ⟨fun a b => singleObj_functor_ext (fun i j u => ?_)⟩
      change Fin 1 at i j
      have ij : i = j := Subsingleton.elim i j
      subst ij
      have u1 : u = 𝟙 i := Subsingleton.elim _ _
      subst u1
      exact ((asClassifyingSimplex a).map_id i).trans ((asClassifyingSimplex b).map_id i).symm
    have := one (specialMatrices (2*D))
    obtain ⟨y,hy⟩ := chainClass_surjective (freeSimplicialComplex
      (monoidClassifying (specialMatrices (2*D)))) 0
      (freeHomologyMap (monoidClassifyingMap (specialInclude (show D ≤ 2*D by omega))) 0 x)
    let w0 : (torusClassifyingSimplicialSet D) _⦋0⦌ :=
      (show AdditiveBarSimplex (Fin D → RealCircle) ⦋0⦌ from
        { vertices := fun _ => 0
          zero_vertex := rfl })
    let v0 : (monoidClassifying (specialMatrices (2*D))) _⦋0⦌ :=
      (torusSpecialClassifying D (2*D) le_rfl).app _ w0
    obtain ⟨a,ha⟩ := y
    have only : (show freeSimplicialChain (monoidClassifying (specialMatrices (2*D))) 0 from a) =
        Finsupp.single v0
          ((show freeSimplicialChain (monoidClassifying (specialMatrices (2*D))) 0 from a) v0) := by
      refine Finsupp.ext fun z => ?_
      rw [Subsingleton.elim z v0,Finsupp.single_eq_same]
    set q := (show freeSimplicialChain (monoidClassifying (specialMatrices (2*D))) 0 from a) v0
    let s : simplicialCycles (torusClassifyingSimplicialSet D) 0 :=
      ⟨(Finsupp.single w0 q : freeSimplicialChain (torusClassifyingSimplicialSet D) 0),
        freeSimplicial_vertex_cycle _ _⟩
    refine ⟨chainClass (freeSimplicialComplex (torusClassifyingSimplicialSet D)) 0 s,?_⟩
    refine hy.symm.trans (Eq.trans ?_
      (simplicialCycleMap_class (torusSpecialClassifying D (2*D) le_rfl) 0 s))
    refine congrArg (chainClass (freeSimplicialComplex
      (monoidClassifying (specialMatrices (2*D)))) 0) (Subtype.ext ?_)
    exact only.trans (freeSimplicialMap_single (torusSpecialClassifying D (2*D) le_rfl) 0 w0 q).symm
  | succ m =>
    refine Submodule.dualAnnihilator_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun α hα => ?_)
    have zero : ∀ x ∈ torusClasses D (m+1),α x = 0 := fun x hx =>
      (Submodule.mem_dualAnnihilator α).mp hα x (Submodule.subset_span hx)
    refine special_cohomology_detection D m hp α fun N r hr hN _ β hβ => ?_
    refine LinearMap.ext fun t => ?_
    rw [simplicialClassPullback_apply_homology,LinearMap.zero_apply]
    obtain ⟨x,hx⟩ := (specialInclude_homology_bijective hN (m+1) hp).surjective
      (freeHomologyMap (torusSpecialClassifying r N hr) (m+1) t)
    have bx : β (freeHomologyMap (torusSpecialClassifying r N hr) (m+1) t) = α x := by
      rw [←hx,←hβ,simplicialClassPullback_apply_homology]
      rfl
    refine bx.trans (zero x ?_)
    have rN : r ≤ N := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le rN
    subst hk
    let θ : (Fin r → RealCircle) →+ (Fin (r+k) → RealCircle) :=
      { toFun := fun u => Fin.append u 0
        map_zero' := funext fun l => by
          induction l using Fin.addCases with
          | left l => rw [Fin.append_left]; rfl
          | right l => rw [Fin.append_right]; rfl
        map_add' := fun u v => funext fun l => by
          rw [Pi.add_apply]
          induction l using Fin.addCases with
          | left l => rw [Fin.append_left,Fin.append_left,Fin.append_left,Pi.add_apply]
          | right l =>
            rw [Fin.append_right,Fin.append_right,Fin.append_right,Pi.zero_apply,add_zero] }
    have θc : Continuous θ := by
      refine continuous_pi fun l => ?_
      induction l using Fin.addCases with
      | left l =>
        change Continuous fun u : Fin r → RealCircle => Fin.append u 0 (Fin.castAdd k l)
        simp only [Fin.append_left]
        exact continuous_apply l
      | right l =>
        change Continuous fun u : Fin r → RealCircle => Fin.append u 0 (Fin.natAdd r l)
        simp only [Fin.append_right]
        exact continuous_const
    have big : r+k ≤ 2*(r+k) := by omega
    have two : r+k ≤ 2*(r+k) := big
    let ι : specialMatrices (r+k) →ₜ* specialMatrices (2*(r+k)) := specialInclude two
    have matrix : ∀ u : Fin r → RealCircle,
        specialInclude le_rfl (specialRealification (r+k) (torusUnitaryDiagonal (r+k) (θ u))) =
          (ι.comp ((specialInclude hr).comp (specialRealification r)))
            (torusUnitaryDiagonal r u) := by
      intro u
      change _ = specialInclude two (specialInclude hr
        (specialRealification r (torusUnitaryDiagonal r u)))
      have comp : specialInclude two (specialInclude hr
          (specialRealification r (torusUnitaryDiagonal r u))) =
          specialInclude (hr.trans two) (specialRealification r (torusUnitaryDiagonal r u)) :=
        DFunLike.congr_fun (specialInclude_comp hr two) _
      rw [comp]
      refine Subtype.ext (Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_)))
      rw [toLin'_apply,toLin'_apply]
      funext j
      rw [torusSpecial_mulVec,torusSpecial_mulVec,dite_eq_left j.isLt]
      have e : 2*(r+k) = 2*r+2*k := by ring
      change torusRotation (Fin.append u 0) v j = _
      rw [torusRotation_append u 0 e,torusRotation_zero]
      have split : ∀ i : Fin (2*r+2*k), finCongr e j = i →
          Fin.append (torusRotation u fun a => v (finCongr e.symm (Fin.castAdd (2*k) a)))
            (fun b => v (finCongr e.symm (Fin.natAdd (2*r) b))) i =
          if hj : j.val < 2*r then
            torusRotation u (fun l => v (Fin.castLE (hr.trans two) l)) ⟨j.val,hj⟩
          else v j := by
        intro i hi
        have vj : j.val = i.val := congrArg Fin.val hi
        induction i using Fin.addCases with
        | left i =>
          have lt : j.val < 2*r := by
            rw [vj]
            exact i.isLt
          rw [Fin.append_left,dite_eq_left lt]
          have ei : (⟨j.val,lt⟩ : Fin (2*r)) = i := Fin.ext vj
          rw [ei]
          exact congrArg (fun w => torusRotation u w i) (funext fun a => congrArg v (Fin.ext rfl))
        | right i =>
          have ge : ¬j.val < 2*r := by
            rw [vj,Fin.val_natAdd]
            omega
          rw [Fin.append_right,dite_eq_right ge]
          exact congrArg v (Fin.ext vj.symm)
      exact split _ rfl
    have nat : additiveBarMap θ θc ≫ torusSpecialClassifying (r+k) (2*(r+k)) le_rfl =
        torusSpecialClassifying r (r+k) hr ≫ monoidClassifyingMap ι := by
      refine (torusDiagonalClassifying_natural θ θc
        (ι.comp ((specialInclude hr).comp (specialRealification r))) _ matrix).trans ?_
      exact (congrArg (torusDiagonalClassifying r ≫ ·) (monoidClassifyingMap_comp _ _)).trans
        (Category.assoc _ _ _).symm
    refine ⟨r+k,(show D ≤ 2*(r+k) by omega),
      freeHomologyMap (additiveBarMap θ θc) (m+1) t,?_⟩
    have comp : specialInclude (show D ≤ 2*(r+k) by omega) = ι.comp (specialInclude hN) :=
      (specialInclude_comp hN two).symm
    rw [comp,monoidClassifyingMap_comp,freeHomologyMap_comp_apply,hx,
      ←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,nat]

theorem pontryaginTotal_block (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hn : ∀ j, LinearNormalizedPontryagin j (c j))
    (d e n : ℕ) :
    simplicialEvenPullback (blockClassifying d e) (pontryaginTotal c (d+e) n) =
      ∑ a ∈ Finset.range (n+1),
        simplicialEvenPullback (simplicialProductFst _ _) (pontryaginTotal c d a) *
          simplicialEvenPullback (simplicialProductSnd _ _) (pontryaginTotal c e (n-a)) := by
  let L : ∀ d e : ℕ,simplicialEvenCohomologyRing (simplicialProduct
      (monoidClassifying (specialMatrices d)) (monoidClassifying (specialMatrices e))) :=
    fun d e => simplicialEvenPullback (blockClassifying d e) (pontryaginTotal c (d+e) n)
  let R : ∀ d e : ℕ,simplicialEvenCohomologyRing (simplicialProduct
      (monoidClassifying (specialMatrices d)) (monoidClassifying (specialMatrices e))) :=
    fun d e => ∑ a ∈ Finset.range (n+1),
      simplicialEvenPullback (simplicialProductFst _ _) (pontryaginTotal c d a) *
        simplicialEvenPullback (simplicialProductSnd _ _) (pontryaginTotal c e (n-a))
  change L d e = R d e
  have stableL : ∀ {d e D E : ℕ} (hd : d ≤ D) (he : e ≤ E),
      simplicialEvenPullback (simplicialProductMap (monoidClassifyingMap (specialInclude hd))
        (monoidClassifyingMap (specialInclude he))) (L D E) = L d e := by
    intro d e D E hd he
    have h : d+e ≤ D+E := by omega
    have b := RingHom.congr_fun (blockClassifying_include hd he h) (pontryaginTotal c (D+E) n)
    rw [←simplicialEvenPullback_comp,←simplicialEvenPullback_comp,RingHom.comp_apply,
      RingHom.comp_apply,pontryaginTotal_include c hc h] at b
    exact b
  have stableR : ∀ {d e D E : ℕ} (hd : d ≤ D) (he : e ≤ E),
      simplicialEvenPullback (simplicialProductMap (monoidClassifyingMap (specialInclude hd))
        (monoidClassifyingMap (specialInclude he))) (R D E) = R d e := by
    intro d e D E hd he
    simp only [R,map_sum,map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    set m := simplicialProductMap (monoidClassifyingMap (specialInclude hd))
      (monoidClassifyingMap (specialInclude he)) with hm
    have f : m ≫ simplicialProductFst _ _ =
        simplicialProductFst _ _ ≫ monoidClassifyingMap (specialInclude hd) := rfl
    have s : m ≫ simplicialProductSnd _ _ =
        simplicialProductSnd _ _ ≫ monoidClassifyingMap (specialInclude he) := rfl
    have pf := congrArg simplicialEvenPullback f
    have ps := congrArg simplicialEvenPullback s
    rw [←simplicialEvenPullback_comp,←simplicialEvenPullback_comp] at pf ps
    have x := RingHom.congr_fun pf (pontryaginTotal c D a)
    have y := RingHom.congr_fun ps (pontryaginTotal c E (n-a))
    rw [RingHom.comp_apply,RingHom.comp_apply,pontryaginTotal_include c hc] at x y
    exact congrArg₂ (· * ·) x y
  have large : ∀ D E : ℕ, 4*n < D → 4*n < E → L D E = R D E := by
    intro D E hD hE
    have gl : ∀ d e : ℕ, IsEvenGrade _ (2*n) (L d e) := fun d e =>
      isEvenGrade_map _ (isEvenGrade_pontryaginTotal c (d+e) n)
    have gr : ∀ d e : ℕ, IsEvenGrade _ (2*n) (R d e) := by
      intro d e
      refine isEvenGrade_sum _ _ fun a ha => ?_
      have an : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      have g := IsEvenGrade.mul (isEvenGrade_map (simplicialProductFst _
          (monoidClassifying (specialMatrices e))) (isEvenGrade_pontryaginTotal c d a))
        (isEvenGrade_map (simplicialProductSnd (monoidClassifying (specialMatrices d)) _)
          (isEvenGrade_pontryaginTotal c e (n-a)))
      rwa [show 2*a+2*(n-a) = 2*n by omega] at g
    choose α hα using gl
    choose β hβ using gr
    rw [hα,hβ]
    refine congrArg _ (LinearMap.ext fun z => ?_)
    refine simplicialPureCrossClass_induction (2*(2*n)) (fun z => α D E z = β D E z)
      (by rw [map_zero,map_zero]) (fun a b ha hb => by rw [map_add,map_add,ha,hb])
      (fun p q h a b => ?_) z
    let E' := simplicialKunnethEquiv (monoidClassifying (specialMatrices D))
      (monoidClassifying (specialMatrices E)) (2*(2*n))
    let F := fun i j => ((freeSimplicialComplex (monoidClassifying (specialMatrices D))).homology i)
      ⊗[ℚ] ((freeSimplicialComplex (monoidClassifying (specialMatrices E))).homology j)
    let Φ := (TensorProduct.mk ℚ
        ((freeSimplicialComplex (monoidClassifying (specialMatrices D))).homology p)
        ((freeSimplicialComplex (monoidClassifying (specialMatrices E))).homology q)).compr₂
      ((α D E - β D E).comp (E'.symm.toLinearMap.comp
        (gradedBidegreeInsert F (2*(2*n)) p q h)))
    have value : ∀ (a : simplicialCycles (monoidClassifying (specialMatrices D)) p)
        (b : simplicialCycles (monoidClassifying (specialMatrices E)) q),
        Φ (chainClass _ p a) (chainClass _ q b) =
          α D E (simplicialPureCrossClass (2*(2*n)) p q h a b) -
            β D E (simplicialPureCrossClass (2*(2*n)) p q h a b) := by
      intro a b
      have e : E'.symm (gradedBidegreeInsert F (2*(2*n)) p q h
          (chainClass _ p a ⊗ₜ[ℚ] chainClass _ q b)) =
            simplicialPureCrossClass (2*(2*n)) p q h a b :=
        E'.symm_apply_eq.mpr (simplicialKunneth_pure _ _ _ _ _ _).symm
      change α D E (E'.symm (gradedBidegreeInsert F (2*(2*n)) p q h
          (chainClass _ p a ⊗ₜ[ℚ] chainClass _ q b))) -
        β D E (E'.symm (gradedBidegreeInsert F (2*(2*n)) p q h
          (chainClass _ p a ⊗ₜ[ℚ] chainClass _ q b))) = _
      rw [e]
    have zero : Φ = 0 := by
      refine LinearMap.ext_on (span_torusClasses D p (by omega)) fun x hx => ?_
      refine LinearMap.ext_on (span_torusClasses E q (by omega)) fun y hy => ?_
      rw [LinearMap.zero_apply,LinearMap.zero_apply]
      obtain ⟨R1,h1,t,ht⟩ := hx
      obtain ⟨R2,h2,u,hu⟩ := hy
      obtain ⟨a,rfl⟩ := chainClass_surjective (freeSimplicialComplex
        (monoidClassifying (specialMatrices D))) p x
      obtain ⟨b,rfl⟩ := chainClass_surjective (freeSimplicialComplex
        (monoidClassifying (specialMatrices E))) q y
      obtain ⟨s,rfl⟩ := chainClass_surjective (freeSimplicialComplex
        (torusClassifyingSimplicialSet R1)) p t
      obtain ⟨v,rfl⟩ := chainClass_surjective (freeSimplicialComplex
        (torusClassifyingSimplicialSet R2)) q u
      rw [value,sub_eq_zero]
      let I := simplicialProductMap (monoidClassifyingMap (specialInclude h1))
        (monoidClassifyingMap (specialInclude h2))
      let T := simplicialProductMap (torusSpecialClassifying R1 (2*R1) le_rfl)
        (torusSpecialClassifying R2 (2*R2) le_rfl)
      have cross : freeHomologyMap I (2*(2*n)) (simplicialPureCrossClass (2*(2*n)) p q h a b) =
          freeHomologyMap T (2*(2*n)) (simplicialPureCrossClass (2*(2*n)) p q h s v) := by
        refine (simplicialPureCrossClass_natural _ _ _ p q h a b).trans
          (Eq.trans ?_ (simplicialPureCrossClass_natural _ _ _ p q h s v).symm)
        refine (simplicialKunnethEquiv _ _ _).injective ?_
        rw [simplicialKunneth_pure,simplicialKunneth_pure,simplicialCycleMap_class,
          simplicialCycleMap_class,simplicialCycleMap_class,simplicialCycleMap_class,ht,hu]
      have restrictα : α D E = simplicialClassPullback I (2*(2*n)) (α (2*R1) (2*R2)) := by
        refine DirectSum.of_injective (β := simplicialEvenCohomology
          (simplicialProduct (monoidClassifying (specialMatrices D))
            (monoidClassifying (specialMatrices E)))) (2*n) ?_
        rw [←hα D E,←simplicialEvenPullback_of,←hα]
        exact (stableL h1 h2).symm
      have restrictβ : β D E = simplicialClassPullback I (2*(2*n)) (β (2*R1) (2*R2)) := by
        refine DirectSum.of_injective (β := simplicialEvenCohomology
          (simplicialProduct (monoidClassifying (specialMatrices D))
            (monoidClassifying (specialMatrices E)))) (2*n) ?_
        rw [←hβ D E,←simplicialEvenPullback_of,←hβ]
        exact (stableR h1 h2).symm
      have torus : simplicialEvenPullback T (L (2*R1) (2*R2)) =
          simplicialEvenPullback T (R (2*R1) (2*R2)) := by
        have h12 : 2*(R1+R2) ≤ 2*R1+2*R2 := by omega
        have left : simplicialEvenPullback T (L (2*R1) (2*R2)) =
            simplicialEvenPullback (torusPair (simplicialProductFst _ _)
              (simplicialProductSnd _ _)) (torusEvenRoots (R1+R2) n) := by
          have m := congrArg simplicialEvenPullback (torus_block_classifying R1 R2 h12)
          rw [←simplicialEvenPullback_comp,←simplicialEvenPullback_comp] at m
          have m' := RingHom.congr_fun m (pontryaginTotal c (2*R1+2*R2) n)
          rw [RingHom.comp_apply,RingHom.comp_apply,pontryaginTotal_torus c hc hn] at m'
          exact m'
        rw [left,torusEvenRoots_pair]
        simp only [R,map_sum,map_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have f : T ≫ simplicialProductFst _ _ =
            simplicialProductFst _ _ ≫ torusSpecialClassifying R1 (2*R1) le_rfl := rfl
        have s' : T ≫ simplicialProductSnd _ _ =
            simplicialProductSnd _ _ ≫ torusSpecialClassifying R2 (2*R2) le_rfl := rfl
        have pf := congrArg simplicialEvenPullback f
        have ps := congrArg simplicialEvenPullback s'
        rw [←simplicialEvenPullback_comp,←simplicialEvenPullback_comp] at pf ps
        have x := RingHom.congr_fun pf (pontryaginTotal c (2*R1) a)
        have y := RingHom.congr_fun ps (pontryaginTotal c (2*R2) (n-a))
        rw [RingHom.comp_apply,RingHom.comp_apply,pontryaginTotal_torus c hc hn] at x y
        exact (congrArg₂ (· * ·) x y).symm
      have classes : simplicialClassPullback T (2*(2*n)) (α (2*R1) (2*R2)) =
          simplicialClassPullback T (2*(2*n)) (β (2*R1) (2*R2)) := by
        refine DirectSum.of_injective (β := simplicialEvenCohomology
          (simplicialProduct (torusClassifyingSimplicialSet R1)
            (torusClassifyingSimplicialSet R2))) (2*n) ?_
        rw [←simplicialEvenPullback_of,←simplicialEvenPullback_of,←hα,←hβ]
        exact torus
      have ev := LinearMap.congr_fun classes (simplicialPureCrossClass (2*(2*n)) p q h s v)
      rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at ev
      rw [restrictα,restrictβ,simplicialClassPullback_apply_homology,
        simplicialClassPullback_apply_homology]
      change α (2*R1) (2*R2) (freeHomologyMap I (2*(2*n))
          (simplicialPureCrossClass (2*(2*n)) p q h a b)) =
        β (2*R1) (2*R2) (freeHomologyMap I (2*(2*n))
          (simplicialPureCrossClass (2*(2*n)) p q h a b))
      rw [cross]
      exact ev
    have := value a b
    rw [zero,LinearMap.zero_apply,LinearMap.zero_apply] at this
    exact sub_eq_zero.mp this.symm
  have hd : d ≤ d+4*n+1 := by omega
  have he : e ≤ e+4*n+1 := by omega
  rw [←stableL hd he,←stableR hd he,large _ _ (by omega) (by omega)]

end Novikov.Serre
