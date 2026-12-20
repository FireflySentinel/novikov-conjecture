module

public import Novikov.ClassifyingSupport
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.FinGroupCharZero

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

lemma finiteGroupHomology_succ_isZero {K : Type u} [Field K] [CharZero K] [Finite G]
    (A : Rep.{u} K G) (n : ℕ) : IsZero (groupHomology A (n+1)) := by
  let : NeZero (Nat.card G : K) := ⟨by exact_mod_cast (Finite.card_pos.ne' : Nat.card G ≠ 0)⟩
  exact (Rep.isZero_Tor_succ_of_projective A (Rep.trivial K G K) n).of_iso (groupHomologyIsoTor A (n+1))

def nerveIncrements (n : ℕ) (x : ComposableArrows (SingleObj G) n) : Fin n → G :=
  fun i => ((show G from x.map' i.val (i.val+1)) )⁻¹

def incrementsNerve (n : ℕ) (g : Fin n → G) : ComposableArrows (SingleObj G) n :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star G) (fun i => (g i)⁻¹)

lemma eqToHom_singleObj_one {x y : SingleObj G} (h : x=y) : (show G from eqToHom h) = 1 := by subst y; rfl

lemma nerveIncrements_incrementsNerve (n : ℕ) (g : Fin n → G) : nerveIncrements n (incrementsNerve n g) = g := by
  funext i
  rw [nerveIncrements,incrementsNerve,ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt]
  simp

lemma incrementsNerve_nerveIncrements (n : ℕ) (x : ComposableArrows (SingleObj G) n) : incrementsNerve n (nerveIncrements n x) = x := by
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro j hj
  rw [incrementsNerve,ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ j hj]
  simp only [SingleObj.comp_as_mul,eqToHom_singleObj_one]
  change (((show G from x.map' j (j+1))⁻¹)⁻¹) = (1:G) * (show G from x.map' j (j+1)) * 1
  simp

def nerveIncrementsEquiv (n : ℕ) : ((groupNerve G) _⦋n⦌) ≃ (Fin n → G) where
  toFun := nerveIncrements n
  invFun := incrementsNerve n
  left_inv := incrementsNerve_nerveIncrements n
  right_inv := nerveIncrements_incrementsNerve n

lemma nerveIncrements_ratio (n : ℕ) (x : (groupNerve G) _⦋n⦌) (i : Fin n) :
    nerveIncrements n x i = (nerveRatio x i.castSucc i.succ)⁻¹ := by
  rw [nerveRatio_eq_arrow x i.castSucc_lt_succ.le]
  rfl

lemma nerveRatio_inv_comp {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (i j k : Fin (n.len+1)) :
    (nerveRatio x i k)⁻¹ = (nerveRatio x i j)⁻¹ * (nerveRatio x j k)⁻¹ := by
  simp only [nerveRatio,mul_inv_rev,inv_inv]
  group

lemma nerveIncrements_δ_zero (n : ℕ) (x : (groupNerve G) _⦋n+1⦌) :
    nerveIncrements n ((groupNerve G).δ 0 x) = fun i => nerveIncrements (n+1) x i.succ := by
  funext i
  rw [nerveIncrements_ratio,nerveIncrements_ratio]
  change (nerveRatio ((groupNerve G).map (SimplexCategory.δ (0 : Fin (n+2))).op x) i.castSucc i.succ)⁻¹ = _
  rw [nerveRatio_map]
  simp only [SimplexCategory.coe_δ,Fin.succAbove_zero_apply,Fin.succ_castSucc]

lemma nerveIncrements_δ_succ (n : ℕ) (x : (groupNerve G) _⦋n+1⦌) (j : Fin (n+1)) :
    nerveIncrements n ((groupNerve G).δ j.succ x) = Fin.contractNth j (· * ·) (nerveIncrements (n+1) x) := by
  funext i
  rw [nerveIncrements_ratio]
  change (nerveRatio ((groupNerve G).map (SimplexCategory.δ j.succ).op x) i.castSucc i.succ)⁻¹ = _
  rw [nerveRatio_map]
  change (nerveRatio x (j.succ.succAbove i.castSucc) (j.succ.succAbove i.succ))⁻¹ = _
  rcases lt_trichotomy i.val j.val with hij|hij|hij
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hij,nerveIncrements_ratio]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < j.val+1; omega),Fin.succAbove_of_castSucc_lt _ _ (by change i.val+1 < j.val+1; omega)]
    rw [Fin.succ_castSucc]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ hij,nerveIncrements_ratio,nerveIncrements_ratio]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < j.val+1; omega),Fin.succAbove_of_le_castSucc _ _ (by change j.val+1 ≤ i.val+1; omega)]
    rw [Fin.succ_castSucc]
    exact nerveRatio_inv_comp x _ _ _
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hij,nerveIncrements_ratio]
    rw [Fin.succAbove_of_le_castSucc _ _ (by change j.val+1 ≤ i.val; omega),Fin.succAbove_of_le_castSucc _ _ (by change j.val+1 ≤ i.val+1; omega)]
    rw [Fin.succ_castSucc]

section BarComparison

variable (K : Type u) [CommRing K]

abbrev trivialGroupRepresentation := Rep.trivial K G K

abbrev groupNerveChains := (groupNerve G).chainComplex (ModuleCat.of K K)

abbrev trivialBarChains := groupHomology.inhomogeneousChains (Rep.trivial K G K)

def nerveToBarDegree (n : ℕ) : (groupNerveChains (G := G) K).X n ⟶ (trivialBarChains (G := G) K).X n :=
  Sigma.desc fun x : (groupNerve G) _⦋n⦌ => ModuleCat.ofHom (Finsupp.lsingle (nerveIncrements n x))

def barToNerveDegree (n : ℕ) : (trivialBarChains (G := G) K).X n ⟶ (groupNerveChains (G := G) K).X n :=
  ModuleCat.ofHom (Finsupp.lsum (R := K) K (fun g : Fin n → G =>
    ((groupNerve G).ιChainComplex (incrementsNerve n g) (R := ModuleCat.of K K)).hom))

@[reassoc] lemma nerveToBarDegree_ι (n : ℕ) (x : (groupNerve G) _⦋n⦌) :
    (groupNerve G).ιChainComplex x (R := ModuleCat.of K K) ≫ nerveToBarDegree K n =
      ModuleCat.ofHom (Finsupp.lsingle (nerveIncrements n x)) := Sigma.ι_comp_desc _ _

@[reassoc] lemma barToNerveDegree_lsingle (n : ℕ) (g : Fin n → G) :
    ModuleCat.ofHom (Finsupp.lsingle (R := K) (M := K) g) ≫ barToNerveDegree K n =
      (groupNerve G).ιChainComplex (incrementsNerve n g) (R := ModuleCat.of K K) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact Finsupp.lsum_single (S := K) (fun g : Fin n → G => ((groupNerve G).ιChainComplex (incrementsNerve n g) (R := ModuleCat.of K K)).hom) g a

set_option backward.isDefEq.respectTransparency false in
def nerveBarDegreeIso (n : ℕ) : (groupNerveChains (G := G) K).X n ≅ (trivialBarChains (G := G) K).X n where
  hom := nerveToBarDegree K n
  inv := barToNerveDegree K n
  hom_inv_id := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [←Category.assoc,nerveToBarDegree_ι,barToNerveDegree_lsingle,incrementsNerve_nerveIncrements,Category.comp_id]
  inv_hom_id := by
    apply groupHomology.inhomogeneousChains.ext
    intro g
    rw [←Category.assoc,barToNerveDegree_lsingle,nerveToBarDegree_ι,nerveIncrements_incrementsNerve,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma nerveBarDegree_comm (n : ℕ) :
    nerveToBarDegree (G := G) K (n+1) ≫ (trivialBarChains (G := G) K).d (n+1) n =
      (groupNerveChains (G := G) K).d (n+1) n ≫ nerveToBarDegree K n := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [←Category.assoc,←Category.assoc,nerveToBarDegree_ι,groupHomology.inhomogeneousChains.d_def,
    SSet.ιChainComplex_d,Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,nerveToBarDegree_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change groupHomology.inhomogeneousChains.d (Rep.trivial K G K) n (Finsupp.single (nerveIncrements (n+1) x) a) = _
  rw [groupHomology.inhomogeneousChains.d_single]
  simp [Fin.sum_univ_succ,nerveIncrements_δ_zero,nerveIncrements_δ_succ,←Int.cast_smul_eq_zsmul K]

set_option backward.isDefEq.respectTransparency false in
def groupNerveBarChainIso : groupNerveChains (G := G) K ≅ trivialBarChains (G := G) K :=
  HomologicalComplex.Hom.isoOfComponents (nerveBarDegreeIso K) (by
    intro i j hij
    have hi : j+1=i := hij
    subst i
    change nerveToBarDegree K (j+1) ≫ (trivialBarChains K).d (j+1) j =
      (groupNerveChains K).d (j+1) j ≫ nerveToBarDegree K j
    exact nerveBarDegree_comm K j)

def groupNerveHomologyIso (n : ℕ) :
    (groupNerveChains (G := G) K).homology n ≅ groupHomology (Rep.trivial K G K) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (.down ℕ) n).mapIso (groupNerveBarChainIso K)

theorem groupNerveHomology_succ_isZero {K : Type u} [Field K] [CharZero K] [Finite G] (n : ℕ) :
    IsZero ((groupNerveChains (G := G) K).homology (n+1)) :=
  (finiteGroupHomology_succ_isZero (Rep.trivial K G K) n).of_iso (groupNerveHomologyIso K (n+1))

end BarComparison

end Novikov
