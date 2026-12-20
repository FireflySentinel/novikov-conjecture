module

public import Novikov.BorelSimplexBar
public import Novikov.TupleRealizationJoin

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Analysis
  OAI.Topology.SingularHomology
open scoped Simplicial unitInterval Classical

namespace Novikov

open RationalStableSemiSimplicialData

abbrev singularChains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{1} ℚ) ℕ :=
  semiSimplicialModuleChains (singularDeltaSet X ⋙ stableRationalFree.{1})

section Faces

variable {X : Type} [TopologicalSpace X]

def singularBasis (n : ℕ) (τ : C(Simplex n, X)) : (singularChains X).X n :=
  Finsupp.single (ULift.up.{1} τ) (1:ℚ)

def singularAct {r n : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ) (τ : C(Simplex n, X)) : C(Simplex r, X) :=
  τ.comp (simplexFace F)

theorem singularAct_act {s r n : ℕ} (E : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (F : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ) (τ : C(Simplex n, X)) :
    singularAct E (singularAct F τ) = singularAct (E ≫ F) τ :=
  ContinuousMap.ext fun x => congrArg τ (simplexFace_comp E F x).symm

def skipFace (n i : ℕ) : ⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun x : Fin (n+1) => (⟨if (x:ℕ) < i then x else x+1, by split <;> omega⟩ : Fin (n+2)))
    (fun a b h => by
      change (if (a:ℕ) < i then (a:ℕ) else a+1) < (if (b:ℕ) < i then (b:ℕ) else b+1)
      have : (a:ℕ) < b := h
      split <;> split <;> omega))

def slantFront {m n : ℕ} (h : m ≤ n) : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun x : Fin (m+1) => (⟨x, by omega⟩ : Fin (n+1))) (fun _ _ h => h))

def slantBack {p m n : ℕ} (h : p + m = n) : ⦋p⦌ₛ ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun x : Fin (p+1) => (⟨x+m, by omega⟩ : Fin (n+1)))
    (fun a b hab => by
      change (a:ℕ)+m < b+m
      have : (a:ℕ) < b := hab
      omega))

theorem semiHom_ext {r n : ℕ} {E F : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ}
    (h : ∀ x : Fin (r+1), (SemiSimplexCategory.homEquiv E x : ℕ) =
      (SemiSimplexCategory.homEquiv F x : ℕ)) : E = F :=
  SemiSimplexCategory.homEquiv.injective (RelEmbedding.ext fun x => Fin.ext (h x))

theorem skipFace_val (n i : ℕ) (x : Fin (n+1)) :
    (SemiSimplexCategory.homEquiv (skipFace n i) x : ℕ) = if (x:ℕ) < i then (x:ℕ) else x+1 := rfl

theorem slantFront_val {m n : ℕ} (h : m ≤ n) (x : Fin (m+1)) :
    (SemiSimplexCategory.homEquiv (slantFront h) x : ℕ) = x := rfl

theorem slantBack_val {p m n : ℕ} (h : p + m = n) (x : Fin (p+1)) :
    (SemiSimplexCategory.homEquiv (slantBack h) x : ℕ) = x + m := rfl

theorem semiSimplexFace_eq_skipFace (n : ℕ) (i : Fin (n+2)) :
    semiSimplexFace i = skipFace n i := by
  refine semiHom_ext fun x => ?_
  rw [skipFace_val]
  change (Fin.succAbove i x : ℕ) = _
  unfold Fin.succAbove
  by_cases h : (x:ℕ) < i
  · rw [ite_eq_left (show x.castSucc < i from h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (show ¬ x.castSucc < i from h), ite_eq_right h]
    rfl

theorem singularAct_skipFace {n : ℕ} (i : Fin (n+2)) (τ : C(Simplex (n+1), X)) :
    singularAct (skipFace n i) τ = τ.comp (OAI.Topology.SingularHomology.facet i) := by
  rw [← semiSimplexFace_eq_skipFace]
  rfl

theorem singularChains_d_basis (n : ℕ) (τ : C(Simplex (n+1), X)) :
    (singularChains X).d (n+1) n (singularBasis (n+1) τ) =
      ∑ i ∈ Finset.range (n+2), (-1:ℚ)^i • singularBasis n (singularAct (skipFace n i) τ) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (-1:ℚ)^i • singularBasis n (singularAct (skipFace n i) τ))]
  have h : (singularChains X).d (n+1) n =
      semiSimplicialD (singularDeltaSet X ⋙ stableRationalFree.{1}) n := by
    dsimp only [singularChains, semiSimplicialModuleChains]
    exact ChainComplex.of_d _ _ n
  rw [h]
  change (semiSimplicialD (singularDeltaSet X ⋙ stableRationalFree.{1}) n).hom
    (singularBasis (n+1) τ) = _
  unfold semiSimplicialD
  rw [ModuleCat.hom_sum]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1:ℤ)^(i:ℕ) • Finsupp.mapDomain _ (Finsupp.single (ULift.up τ) (1:ℚ)) = _
  erw [Finsupp.mapDomain_single]
  rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← semiSimplexFace_eq_skipFace]
  rfl

theorem singularChains_hom_ext {n : ℕ} {M : ModuleCat.{1} ℚ} {f g : (singularChains X).X n ⟶ M}
    (h : ∀ τ, f (singularBasis n τ) = g (singularBasis n τ)) : f = g := by
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
  exact h τ.down

def singularChainsEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularChains X).X n ≃ₗ[ℚ] Chains ℚ X n :=
  Finsupp.domLCongr (Equiv.ulift.{1})

theorem singularChainsEquiv_basis (n : ℕ) (τ : C(Simplex n, X)) :
    singularChainsEquiv X n (singularBasis n τ) = (Chains.generator τ : Chains ℚ X n) :=
  Finsupp.domLCongr_single ..

theorem singularChainsEquiv_d (n : ℕ) (x : (singularChains X).X (n+1)) :
    singularChainsEquiv X n ((singularChains X).d (n+1) n x) =
      Chains.boundary ℚ n (singularChainsEquiv X (n+1) x) := by
  have h : (singularChainsEquiv X n).toLinearMap.comp ((singularChains X).d (n+1) n).hom =
      (Chains.boundary ℚ n).comp (singularChainsEquiv X (n+1)).toLinearMap := by
    refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
    change singularChainsEquiv X n ((singularChains X).d (n+1) n (singularBasis (n+1) τ.down)) =
      Chains.boundary ℚ n (singularChainsEquiv X (n+1) (singularBasis (n+1) τ.down))
    rw [singularChains_d_basis, singularChainsEquiv_basis, Chains.boundary_generator, map_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, singularChainsEquiv_basis, singularAct_skipFace]
  exact LinearMap.congr_fun h x

def singularChainsMap {X' : Type} [TopologicalSpace X'] (f : C(X, X')) :
    singularChains X ⟶ singularChains X' :=
  semiSimplicialModuleChainMap (Functor.whiskerRight (singularDeltaMap f) stableRationalFree.{1})

theorem singularChainsMap_basis {X' : Type} [TopologicalSpace X'] (f : C(X, X')) (n : ℕ)
    (τ : C(Simplex n, X)) :
    (singularChainsMap f).f n (singularBasis n τ) = singularBasis n (f.comp τ) :=
  Finsupp.mapDomain_single

end Faces

section Slant

variable {Z : Type} [TopologicalSpace Z] (m : ℕ) (l : C(Simplex m, Z) → ℚ)

def slantN (Y : Type) [TopologicalSpace Y] (n p : ℕ) (h : p + m = n) :
    (singularChains (Z × Y)).X n ⟶ (singularChains Y).X p :=
  ModuleCat.ofHom (Finsupp.linearCombination ℚ (fun τ : ULift.{1} C(Simplex n, Z × Y) =>
    l (singularAct (slantFront (by omega : m ≤ n)) (ContinuousMap.fst.comp τ.down)) •
      singularBasis p (singularAct (slantBack h) (ContinuousMap.snd.comp τ.down))))

variable {Y : Type} [TopologicalSpace Y]

theorem slantN_basis (n p : ℕ) (h : p + m = n) (τ : C(Simplex n, Z × Y)) :
    slantN m l Y n p h (singularBasis n τ) =
      l (singularAct (slantFront (by omega : m ≤ n)) (ContinuousMap.fst.comp τ)) •
        singularBasis p (singularAct (slantBack h) (ContinuousMap.snd.comp τ)) := by
  unfold slantN singularBasis
  erw [Finsupp.linearCombination_single]
  exact one_smul ℚ _

theorem slantN_natural {Y' : Type} [TopologicalSpace Y'] (g : C(Y, Y')) (n p : ℕ) (h : p + m = n) :
    (singularChainsMap ((ContinuousMap.id Z).prodMap g)).f n ≫ slantN m l Y' n p h =
      slantN m l Y n p h ≫ (singularChainsMap g).f p := by
  refine singularChains_hom_ext fun τ => ?_
  change slantN m l Y' n p h ((singularChainsMap ((ContinuousMap.id Z).prodMap g)).f n
      (singularBasis n τ)) =
    (singularChainsMap g).f p (slantN m l Y n p h (singularBasis n τ))
  rw [singularChainsMap_basis, slantN_basis, slantN_basis, map_smul, singularChainsMap_basis]
  rfl

theorem slantN_d
    (hl : ∀ s : C(Simplex (m+1), Z),
      ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * l (singularAct (skipFace m i) s) = 0)
    (n p : ℕ) (h : p + m = n) (x : (singularChains (Z × Y)).X (n+1)) :
    (-1:ℚ)^m • (singularChains Y).d (p+1) p (slantN m l Y (n+1) (p+1) (by omega) x) =
      slantN m l Y n p h ((singularChains (Z × Y)).d (n+1) n x) := by
  have key : ((-1:ℚ)^m • (slantN m l Y (n+1) (p+1) (by omega) ≫ (singularChains Y).d (p+1) p)) =
      (singularChains (Z × Y)).d (n+1) n ≫ slantN m l Y n p h := by
    refine singularChains_hom_ext fun τ => ?_
    change (-1:ℚ)^m • (singularChains Y).d (p+1) p
        (slantN m l Y (n+1) (p+1) (by omega) (singularBasis (n+1) τ)) =
      slantN m l Y n p h ((singularChains (Z × Y)).d (n+1) n (singularBasis (n+1) τ))
    rw [slantN_basis, map_smul, singularChains_d_basis, singularChains_d_basis, map_sum]
    let τ₁ := ContinuousMap.fst.comp τ
    let τ₂ := ContinuousMap.snd.comp τ
    let a := l (singularAct (slantFront (by omega : m ≤ n+1)) τ₁)
    let D (j : ℕ) := singularBasis p (singularAct (skipFace p j)
      (singularAct (slantBack (show (p+1)+m = n+1 by omega)) τ₂))
    have hterm (i : ℕ) : slantN m l Y n p h ((-1:ℚ)^i •
          singularBasis n (singularAct (skipFace n i) τ)) =
        (-1:ℚ)^i • (l (singularAct (slantFront (by omega : m ≤ n) ≫ skipFace n i) τ₁) •
          singularBasis p (singularAct (slantBack h ≫ skipFace n i) τ₂)) := by
      rw [map_smul, slantN_basis, ← singularAct_act, ← singularAct_act]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      show Finset.range (n+2) = Finset.range ((m+1) + (p+1)) from congrArg _ (by omega),
      Finset.sum_range_add _ (m+1) (p+1)]
    have h₁ : ∀ i ∈ Finset.range (m+1),
        (-1:ℚ)^i • (l (singularAct (slantFront (by omega : m ≤ n) ≫ skipFace n i) τ₁) •
          singularBasis p (singularAct (slantBack h ≫ skipFace n i) τ₂)) =
        ((-1:ℚ)^i * l (singularAct (skipFace m i)
          (singularAct (slantFront (show m+1 ≤ n+1 by omega)) τ₁))) • D 0 := by
      intro i hi
      have hi' : i < m+1 := Finset.mem_range.mp hi
      have e₁ : slantFront (by omega : m ≤ n) ≫ skipFace n i =
          skipFace m i ≫ slantFront (show m+1 ≤ n+1 by omega) := by
        refine semiHom_ext fun x => ?_
        rfl
      have e₂ : slantBack h ≫ skipFace n i =
          skipFace p 0 ≫ slantBack (show (p+1)+m = n+1 by omega) := by
        refine semiHom_ext fun x => ?_
        change (if (x:ℕ)+m < i then (x:ℕ)+m else x+m+1) =
          (if (x:ℕ) < 0 then (x:ℕ) else x+1) + m
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
      rw [e₁, e₂, ← singularAct_act, ← singularAct_act, smul_smul]
    have h₂ : ∀ j ∈ Finset.range (p+1),
        (-1:ℚ)^(m+1+j) •
          (l (singularAct (slantFront (by omega : m ≤ n) ≫ skipFace n (m+1+j)) τ₁) •
            singularBasis p (singularAct (slantBack h ≫ skipFace n (m+1+j)) τ₂)) =
        ((-1:ℚ)^m * a) • ((-1:ℚ)^(j+1) • D (j+1)) := by
      intro j _
      have e₁ : slantFront (by omega : m ≤ n) ≫ skipFace n (m+1+j) =
          slantFront (show m ≤ n+1 by omega) := by
        refine semiHom_ext fun x => ?_
        change (if (x:ℕ) < m+1+j then (x:ℕ) else x+1) = x
        rw [ite_eq_left (by omega)]
      have e₂ : slantBack h ≫ skipFace n (m+1+j) =
          skipFace p (j+1) ≫ slantBack (show (p+1)+m = n+1 by omega) := by
        refine semiHom_ext fun x => ?_
        change (if (x:ℕ)+m < m+1+j then (x:ℕ)+m else x+m+1) =
          (if (x:ℕ) < j+1 then (x:ℕ) else x+1) + m
        split <;> split <;> omega
      rw [e₁, e₂, ← singularAct_act _ (slantBack _), smul_smul, smul_smul]
      congr 1
      rw [show m+1+j = m+(j+1) by omega, pow_add]
      ring
    rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, ← Finset.sum_smul, ← Finset.smul_sum]
    have hco : ∑ i ∈ Finset.range (m+1), (-1:ℚ)^i * l (singularAct (skipFace m i)
        (singularAct (slantFront (show m+1 ≤ n+1 by omega)) τ₁)) = (-1:ℚ)^m * a := by
      have hc := hl (singularAct (slantFront (show m+1 ≤ n+1 by omega)) τ₁)
      rw [Finset.sum_range_succ] at hc
      have e : skipFace m (m+1) ≫ slantFront (show m+1 ≤ n+1 by omega) =
          slantFront (show m ≤ n+1 by omega) := by
        refine semiHom_ext fun x => ?_
        change (if (x:ℕ) < m+1 then (x:ℕ) else x+1) = x
        rw [ite_eq_left (by omega)]
      rw [singularAct_act (skipFace m (m+1)), e] at hc
      rw [eq_neg_of_add_eq_zero_left hc, pow_succ]
      change -((-1:ℚ)^m * -1 * a) = (-1:ℚ)^m * a
      ring
    rw [hco, ← smul_add, mul_smul]
    change (-1:ℚ)^m • a • ∑ j ∈ Finset.range (p+2), (-1:ℚ)^j • D j = _
    rw [show p+2 = (p+1)+1 from rfl, Finset.sum_range_succ' (fun j => (-1:ℚ)^j • D j),
      pow_zero, one_smul, add_comm (D 0)]
  exact ConcreteCategory.congr_hom key x

end Slant

section ShiftDown

def shiftDown (m : ℕ) (B : ChainComplex (ModuleCat.{1} ℚ) ℤ) : ChainComplex (ModuleCat.{1} ℚ) ℤ where
  X j := B.X (j - m)
  d i j := (-1:ℚ)^m • B.d (i - m) (j - m)
  shape i j h := by
    rw [B.shape, smul_zero]
    intro h'
    apply h
    change j - (m:ℤ) + 1 = i - m at h'
    change j + 1 = i
    omega
  d_comp_d' i j k _ _ := by
    rw [Linear.smul_comp, Linear.comp_smul, B.d_comp_d, smul_zero, smul_zero]

def shiftDownMap (m : ℕ) {B B' : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : B ⟶ B') :
    shiftDown m B ⟶ shiftDown m B' where
  f j := f.f (j - m)
  comm' i j _ := by
    change f.f (i - m) ≫ ((-1:ℚ)^m • B'.d (i - m) (j - m)) =
      ((-1:ℚ)^m • B.d (i - m) (j - m)) ≫ f.f (j - m)
    rw [Linear.comp_smul, Linear.smul_comp, f.comm]

theorem shiftDownMap_id (m : ℕ) (B : ChainComplex (ModuleCat.{1} ℚ) ℤ) :
    shiftDownMap m (𝟙 B) = 𝟙 _ := rfl

theorem shiftDownMap_comp (m : ℕ) {B B' B'' : ChainComplex (ModuleCat.{1} ℚ) ℤ}
    (f : B ⟶ B') (g : B' ⟶ B'') :
    shiftDownMap m (f ≫ g) = shiftDownMap m f ≫ shiftDownMap m g := rfl

end ShiftDown

section SlantShifted

variable {Z : Type} [TopologicalSpace Z] (m : ℕ) (l : C(Simplex m, Z) → ℚ) (k : ℤ)

abbrev shiftedSingular (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{1} ℚ) ℤ :=
  shiftedSetChains k (singularDeltaSet X)

def shiftedIso (X : Type) [TopologicalSpace X] (n : ℕ) (j : ℤ) (h : (n:ℤ) - k = j) :
    (shiftedSingular k X).X j ≅ (singularChains X).X n :=
  (singularChains X).extendXIso (stableLevelEmbedding k) h

theorem shiftedSingular_d (X : Type) [TopologicalSpace X] (n n' : ℕ) (i j : ℤ)
    (h : (n:ℤ) - k = i) (h' : (n':ℤ) - k = j) :
    (shiftedSingular k X).d i j =
      (shiftedIso k X n i h).hom ≫ (singularChains X).d n n' ≫ (shiftedIso k X n' j h').inv :=
  extend_d_eq _ _ h h'

def slantAt (Y : Type) [TopologicalSpace Y] (j : ℤ) (p : ℕ) (h : (p:ℤ) - k = j - m) :
    (shiftedSingular k (Z × Y)).X j ⟶ (shiftedSingular k Y).X (j - m) :=
  (shiftedIso k (Z × Y) (p+m) j (by push_cast; omega)).hom ≫ slantN m l Y (p+m) p rfl ≫
    (shiftedIso k Y p (j - m) h).inv

theorem slantAt_eq (Y : Type) [TopologicalSpace Y] (j : ℤ) (p p' : ℕ)
    (h : (p:ℤ) - k = j - m) (h' : (p':ℤ) - k = j - m) :
    slantAt m l k Y j p h = slantAt m l k Y j p' h' := by
  obtain rfl : p = p' := by omega
  rfl

def slantF (Y : Type) [TopologicalSpace Y] (j : ℤ) :
    (shiftedSingular k (Z × Y)).X j ⟶ (shiftedSingular k Y).X (j - m) :=
  if h : ∃ p : ℕ, (p:ℤ) - k = j - m then slantAt m l k Y j h.choose h.choose_spec else 0

theorem slantF_eq (Y : Type) [TopologicalSpace Y] (j : ℤ) (p : ℕ) (h : (p:ℤ) - k = j - m) :
    slantF m l k Y j = slantAt m l k Y j p h := by
  have he : ∃ p : ℕ, (p:ℤ) - k = j - m := ⟨p, h⟩
  rw [slantF, dite_eq_left he]
  exact slantAt_eq ..

theorem slantF_zero (Y : Type) [TopologicalSpace Y] (j : ℤ) (h : ¬ ∃ p : ℕ, (p:ℤ) - k = j - m) :
    slantF m l k Y j = 0 := dite_eq_right h

variable (hl : ∀ s : C(Simplex (m+1), Z),
  ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * l (singularAct (skipFace m i) s) = 0)

def slant (Y : Type) [TopologicalSpace Y] :
    shiftedSingular k (Z × Y) ⟶ shiftDown m (shiftedSingular k Y) where
  f j := slantF m l k Y j
  comm' i j hij := by
    change j + 1 = i at hij
    change slantF m l k Y i ≫ ((-1:ℚ)^m • (shiftedSingular k Y).d (i - m) (j - m)) =
      (shiftedSingular k (Z × Y)).d i j ≫ slantF m l k Y j
    by_cases hi : ∃ p : ℕ, (p:ℤ) - k = i - m
    · obtain ⟨p, hp⟩ := hi
      cases p with
      | zero =>
        have hz : ¬ ∃ p : ℕ, (p:ℤ) - k = j - m := by
          rintro ⟨q, hq⟩
          push_cast at hp
          omega
        have hd : (shiftedSingular k Y).d (i - m) (j - m) = 0 :=
          (isZero_extend_X _ (stableLevelEmbedding k) (j - m)
            (fun q hq => hz ⟨q, hq⟩)).eq_of_tgt _ _
        rw [hd, slantF_zero m l k Y j hz, smul_zero, comp_zero, comp_zero]
      | succ p =>
        have hp' : (p:ℤ) - k = j - m := by
          push_cast at hp
          omega
        have hsi : (((p+m)+1 : ℕ) : ℤ) - k = i := by
          push_cast at hp ⊢
          omega
        have hsj : ((p+m : ℕ) : ℤ) - k = j := by
          push_cast
          omega
        have hti : ((p+1 : ℕ) : ℤ) - k = i - m := hp
        have hfi : slantF m l k Y i =
            (shiftedIso k (Z × Y) ((p+m)+1) i hsi).hom ≫ slantN m l Y ((p+m)+1) (p+1) (by omega) ≫
              (shiftedIso k Y (p+1) (i - m) hti).inv := by
          rw [slantF_eq m l k Y i (p+1) hti]
          unfold slantAt
          have hn : (p+1)+m = (p+m)+1 := by omega
          have aux : ∀ (n : ℕ) (hn : (p+1)+m = n) (h₁ : ((p+1+m : ℕ) : ℤ) - k = i)
              (h₂ : (n:ℤ) - k = i),
              (shiftedIso k (Z × Y) (p+1+m) i h₁).hom ≫ slantN m l Y (p+1+m) (p+1) rfl =
                (shiftedIso k (Z × Y) n i h₂).hom ≫ slantN m l Y n (p+1) hn := by
            intro n hn h₁ h₂
            subst hn
            rfl
          exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _)
            (aux _ hn _ hsi)).trans (Category.assoc _ _ _))
        rw [hfi, slantF_eq m l k Y j p hp', shiftedSingular_d k Y (p+1) p _ _ hti hp',
          shiftedSingular_d k (Z × Y) ((p+m)+1) (p+m) i j hsi hsj]
        unfold slantAt
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.comp_smul]
        have key : (-1:ℚ)^m • (slantN m l Y ((p+m)+1) (p+1) (by omega) ≫
              (singularChains Y).d (p+1) p) =
            (singularChains (Z × Y)).d ((p+m)+1) (p+m) ≫ slantN m l Y (p+m) p rfl := by
          apply ModuleCat.hom_ext
          exact LinearMap.ext fun x => slantN_d m l hl (p+m) p rfl x
        have h₂ := congrArg (fun t => (shiftedIso k (Z × Y) ((p+m)+1) i hsi).hom ≫ t ≫
          (shiftedIso k Y p (j - m) hp').inv) key
        simpa only [Linear.smul_comp, Linear.comp_smul, Category.assoc] using h₂
    · rw [slantF_zero m l k Y i hi, zero_comp]
      by_cases hj : ∃ q : ℕ, (q:ℤ) - k = j - m
      · obtain ⟨q, hq⟩ := hj
        exact absurd ⟨q+1, by push_cast; omega⟩ hi
      · rw [slantF_zero m l k Y j hj, comp_zero]

theorem slant_natural {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (g : C(Y, Y')) :
    shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap g)) k ≫
        slant m l k hl Y' =
      slant m l k hl Y ≫ shiftDownMap m (shiftedSetChainMap (singularDeltaMap g) k) := by
  refine HomologicalComplex.Hom.ext (funext fun j => ?_)
  change (shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap g)) k).f j ≫
      slantF m l k Y' j =
    slantF m l k Y j ≫ (shiftedSetChainMap (singularDeltaMap g) k).f (j - m)
  by_cases hj : ∃ p : ℕ, (p:ℤ) - k = j - m
  · obtain ⟨p, hp⟩ := hj
    have hs : ((p+m : ℕ) : ℤ) - k = j := by
      push_cast
      omega
    have e₁ : (shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap g)) k).f j =
        (shiftedIso k (Z × Y) (p+m) j hs).hom ≫
          (singularChainsMap ((ContinuousMap.id Z).prodMap g)).f (p+m) ≫
            (shiftedIso k (Z × Y') (p+m) j hs).inv :=
      extendMap_f _ _ hs
    have e₂ : (shiftedSetChainMap (singularDeltaMap g) k).f (j - m) =
        (shiftedIso k Y p (j - m) hp).hom ≫ (singularChainsMap g).f p ≫
          (shiftedIso k Y' p (j - m) hp).inv :=
      extendMap_f _ _ hp
    rw [slantF_eq m l k Y' j p hp, slantF_eq m l k Y j p hp, e₁, e₂]
    unfold slantAt
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (slantN_natural m l g (p+m) p rfl)]
  · rw [slantF_zero m l k Y' j hj, slantF_zero m l k Y j hj, comp_zero, zero_comp]

end SlantShifted

end Novikov
