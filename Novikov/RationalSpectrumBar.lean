module

public import NovikovDefinitions.RationalSpectrumBar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology HomologicalComplex CategoryTheory.Preadditive
open scoped Classical DirectSum

namespace Novikov

universe u v

section RationalSpectrumTotalAugmentation

variable (K : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))
    {X : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : K.X 0 ⟶ X)

@[simp] theorem rationalTotalAugmentationComponent_zero (q : ℤ) :
    rationalTotalAugmentationComponent K a q 0 q (by simp) = a.f q := by
  simp [rationalTotalAugmentationComponent]

@[simp] theorem rationalTotalAugmentationComponent_succ (n q : ℤ) (p : ℕ)
    (h : ((p+1 : ℕ) : ℤ) + q = n) :
    rationalTotalAugmentationComponent K a n (p+1) q h = 0 := rfl

@[reassoc (attr := simp)]
theorem rationalTotalAugmentationDegree_ι (n : ℤ) (p : ℕ) (q : ℤ)
    (h : (p : ℤ) + q = n) :
    K.ιTotal (ComplexShape.down ℤ) p q n h ≫ rationalTotalAugmentationDegree K a n =
      rationalTotalAugmentationComponent K a n p q h :=
  K.ι_totalDesc _ p q h

end RationalSpectrumTotalAugmentation

section RationalSpectrumChainDiagram

variable {C : Type u} [Category.{u} C]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

@[reassoc] theorem rationalSpectrumBarSimplicialMap_ι {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ)
    (x : SpectrumBarIndex (C:=C) Δ) :
    Sigma.ι (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) x ≫
      rationalSpectrumBarSimplicialMap F f =
    F.map (x.map (spectrumBarFirstArrow f)) ≫
      Sigma.ι (fun x : SpectrumBarIndex (C:=C) Γ => F.obj (x.obj 0))
        (x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor) :=
  Sigma.ι_comp_desc _ _

variable {D : Type u} [Category.{u} D] (E : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (η : F ⟶ J ⋙ E)

@[reassoc] theorem rationalSpectrumBarTransformLevel_ι (Δ : SimplexCategoryᵒᵖ)
    (x : SpectrumBarIndex (C:=C) Δ) :
    Sigma.ι (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) x ≫
      rationalSpectrumBarTransformLevel F E J η Δ =
      η.app (x.obj 0) ≫
        Sigma.ι (fun x : SpectrumBarIndex (C:=D) Δ => E.obj (x.obj 0)) (x ⋙ J) :=
  Sigma.ι_comp_desc _ _

variable {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (c : F ⟶ (Functor.const C).obj X)

@[reassoc (attr := simp)]
theorem rationalSpectrumBarAugmentLevel_ι (Δ : SimplexCategoryᵒᵖ)
    (x : SpectrumBarIndex (C:=C) Δ) :
    Sigma.ι (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) x ≫
      rationalSpectrumBarAugmentLevel F c Δ = c.app (x.obj 0) := Sigma.ι_comp_desc _ _

end RationalSpectrumChainDiagram

structure RationalSpectrumBicomplex where
  X : ℤ → ℕ → ModuleCat.{u} ℚ
  v : ∀ n m p, X n p →ₗ[ℚ] X m p
  h : ∀ n m p, X n (p+1) →ₗ[ℚ] X m p
  v_shape : ∀ n m p, n ≠ m+1 → v n m p = 0
  h_shape : ∀ n m p, n ≠ m+1 → h n m p = 0
  vv : ∀ n m k p (x : X n p), v m k p (v n m p x) = 0
  hh : ∀ n m k p (x : X n (p+2)), h m k p (h n m (p+1) x) = 0
  vh : ∀ n m k p (x : X n (p+1)),
    v m k p (h n m p x) + h m k p (v n m (p+1) x) = 0

namespace RationalSpectrumBicomplex

variable (A : RationalSpectrumBicomplex.{u})

abbrev Total (n : ℤ) := ⨁ p, A.X n p

def horizontalDifferential (n m : ℤ) : A.Total n →ₗ[ℚ] A.Total m :=
  DirectSum.toModule ℚ ℕ _ fun p =>
    match p with
    | 0 => 0
    | p+1 => (DirectSum.lof ℚ ℕ (fun p => ↑(A.X m p)) p).comp (A.h n m p)

def verticalDifferential (n m : ℤ) : A.Total n →ₗ[ℚ] A.Total m :=
  DirectSum.lmap (A.v n m)

def differential (n m : ℤ) : A.Total n →ₗ[ℚ] A.Total m :=
  A.verticalDifferential n m + A.horizontalDifferential n m

theorem horizontalDifferential_component (n m : ℤ) (x : A.Total n) (p : ℕ) :
    (A.horizontalDifferential n m x) p = A.h n m p (x (p+1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    change A.horizontalDifferential n m x p + A.horizontalDifferential n m y p =
      A.h n m p (x (p+1) + y (p+1))
    rw [hx,hy,map_add]
  | of q a =>
    cases q with
    | zero =>
      change ((A.horizontalDifferential n m) (DirectSum.lof ℚ ℕ (fun p => ↑(A.X n p)) 0 a)) p =
        A.h n m p ((DirectSum.lof ℚ ℕ (fun p => ↑(A.X n p)) 0 a) (p+1))
      rw [horizontalDifferential,DirectSum.toModule_lof]
      change 0 = A.h n m p (DirectSum.of (fun q => ↑(A.X n q)) 0 a (p+1))
      rw [DirectSum.of_eq_of_ne (β:=fun q => ↑(A.X n q)) 0 (p+1) a (Nat.succ_ne_zero p),map_zero]
    | succ q =>
      change ((A.horizontalDifferential n m) (DirectSum.lof ℚ ℕ (fun p => ↑(A.X n p)) (q+1) a)) p =
        A.h n m p ((DirectSum.lof ℚ ℕ (fun p => ↑(A.X n p)) (q+1) a) (p+1))
      rw [horizontalDifferential,DirectSum.toModule_lof]
      change (DirectSum.lof ℚ ℕ (fun p => ↑(A.X m p)) q (A.h n m q a)) p =
        A.h n m p ((DirectSum.lof ℚ ℕ (fun p => ↑(A.X n p)) (q+1) a) (p+1))
      by_cases he : q=p
      · subst q
        simp
      · have hn : q+1 ≠ p+1 := fun h => he (Nat.succ.inj h)
        rw [DirectSum.lof_eq_of,DirectSum.of_eq_of_ne q p _ (Ne.symm he),
          DirectSum.lof_eq_of,DirectSum.of_eq_of_ne (β:=fun q => ↑(A.X n q)) (q+1) (p+1) a (Ne.symm hn)]
        simp

theorem differential_component (n m : ℤ) (x : A.Total n) (p : ℕ) :
    (A.differential n m x) p = A.v n m p (x p) + A.h n m p (x (p+1)) := by
  change A.v n m p (x p) + A.horizontalDifferential n m x p = _
  rw [horizontalDifferential_component]

theorem differential_differential (n m k : ℤ) (x : A.Total n) :
    A.differential m k (A.differential n m x) = 0 := by
  ext p
  simp only [differential_component,map_add,DFinsupp.zero_apply]
  rw [A.vv,A.hh,zero_add,add_zero]
  exact A.vh n m k p (x (p+1))

theorem differential_shape (n m : ℤ) (hn : n ≠ m+1) :
    A.differential n m = 0 := by
  apply LinearMap.ext
  intro x
  ext p
  rw [differential_component,A.v_shape n m p hn,A.h_shape n m p hn]
  simp

def totalChainComplex : ChainComplex (ModuleCat.{u} ℚ) ℤ where
  X n := ModuleCat.of ℚ (A.Total n)
  d n m := ModuleCat.ofHom (A.differential n m)
  shape n m h := by
    apply ModuleCat.hom_ext
    exact A.differential_shape n m fun he => h he.symm
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact A.differential_differential n m k x

def verticalCycles (n : ℤ) (p : ℕ) := LinearMap.ker (A.v n (n-1) p)

def verticalBoundaryMap (n : ℤ) (p : ℕ) : A.X (n+1) p →ₗ[ℚ] A.verticalCycles n p :=
  (A.v (n+1) n p).codRestrict (A.verticalCycles n p) fun x => A.vv _ _ _ _ x

def verticalBoundaries (n : ℤ) (p : ℕ) : Submodule ℚ (A.verticalCycles n p) :=
  LinearMap.range (A.verticalBoundaryMap n p)

abbrev VerticalHomology (n : ℤ) (p : ℕ) :=
  A.verticalCycles n p ⧸ A.verticalBoundaries n p

def horizontalOnCycles (n m : ℤ) (p : ℕ) (hn : n = m+1) :
    A.verticalCycles n (p+1) →ₗ[ℚ] A.verticalCycles m p :=
  ((A.h n m p).comp (A.verticalCycles n (p+1)).subtype).codRestrict
    (A.verticalCycles m p) fun x => by
      have hx : A.v n (n-1) (p+1) x.val = 0 := x.property
      have hm : n-1=m := by omega
      rw [hm] at hx
      have h := A.vh n m (m-1) p x.val
      rw [hx,map_zero,add_zero] at h
      exact h

theorem horizontalOnCycles_boundary (m : ℤ) (p : ℕ) (x : A.X (m+1+1) (p+1)) :
    A.horizontalOnCycles (m+1) m p rfl (A.verticalBoundaryMap (m+1) (p+1) x) =
      A.verticalBoundaryMap m p (-(A.h (m+1+1) (m+1) p x)) := by
  apply Subtype.ext
  change A.h (m+1) m p (A.v (m+1+1) (m+1) (p+1) x) =
    A.v (m+1) m p (-(A.h (m+1+1) (m+1) p x))
  rw [map_neg]
  have h := A.vh (m+1+1) (m+1) m p x
  exact (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))

def horizontalOnHomology (n m : ℤ) (p : ℕ) (hn : n=m+1) :
    A.VerticalHomology n (p+1) →ₗ[ℚ] A.VerticalHomology m p :=
  (A.verticalBoundaries n (p+1)).mapQ (A.verticalBoundaries m p)
    (A.horizontalOnCycles n m p hn) (by
      intro x hx
      obtain ⟨y,rfl⟩ := hx
      subst n
      refine ⟨-(A.h (m+1+1) (m+1) p y),?_⟩
      exact (A.horizontalOnCycles_boundary _ _ y).symm)

def IsHorizontalCycle (n : ℤ) (p : ℕ) (z : A.VerticalHomology n p) : Prop :=
  match p with
  | 0 => True
  | p+1 => A.horizontalOnHomology n (n-1) p (by omega) z = 0

def VerticalHomologyExact : Prop :=
  ∀ n p (z : A.VerticalHomology n p), A.IsHorizontalCycle n p z →
    ∃ w : A.VerticalHomology (n+1) (p+1),
      A.horizontalOnHomology (n+1) n p rfl w = z

theorem lift_verticalHomologyExact (hA : A.VerticalHomologyExact) (n : ℤ) (p : ℕ)
    (z : A.verticalCycles n p) (hz : A.IsHorizontalCycle n p ((A.verticalBoundaries n p).mkQ z)) :
    ∃ w : A.X (n+1) (p+1), A.v (n+1) n (p+1) w = 0 ∧
      ∃ t : A.X (n+1) p, A.h (n+1) n p w + A.v (n+1) n p t = z.val := by
  obtain ⟨w,hw⟩ := hA n p ((A.verticalBoundaries n p).mkQ z) hz
  obtain ⟨w',rfl⟩ := (A.verticalBoundaries (n+1) (p+1)).mkQ_surjective w
  have he : (A.verticalBoundaries n p).mkQ (A.horizontalOnCycles (n+1) n p rfl w') =
      (A.verticalBoundaries n p).mkQ z := hw
  have hmem : z - A.horizontalOnCycles (n+1) n p rfl w' ∈ A.verticalBoundaries n p := by
    rw [←Submodule.ker_mkQ (A.verticalBoundaries n p)]
    apply LinearMap.mem_ker.mpr
    rw [map_sub,he,sub_self]
  obtain ⟨t,ht⟩ := hmem
  have hv : A.v (n+1) ((n+1)-1) (p+1) w'.val = 0 := w'.property
  rw [add_sub_cancel_right] at hv
  refine ⟨w'.val,hv,t,?_⟩
  have ht' : A.v (n+1) n p t = z.val - A.h (n+1) n p w'.val := congrArg Subtype.val ht
  rw [ht',add_sub_cancel]

theorem horizontalOnHomology_zero_of_boundary (n m : ℤ) (p : ℕ) (hn : n=m+1)
    (z : A.verticalCycles n (p+1)) (x : A.X n p)
    (he : A.h n m p z.val = A.v n m p x) :
    A.horizontalOnHomology n m p hn ((A.verticalBoundaries n (p+1)).mkQ z) = 0 := by
  subst n
  change (A.verticalBoundaries m p).mkQ (A.horizontalOnCycles (m+1) m p rfl z) = 0
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  exact ⟨x,Subtype.ext he.symm⟩

theorem totalTopVerticalCycle (n : ℤ) (p : ℕ) (x : A.Total n)
    (hx : A.differential n (n-1) x = 0) (hhigh : x (p+1) = 0) :
    A.v n (n-1) p (x p) = 0 := by
  have h := congrArg (fun a : A.Total (n-1) => a p) hx
  rw [A.differential_component,hhigh,map_zero,add_zero] at h
  exact h

theorem totalTopHorizontalCycle (n : ℤ) (p : ℕ) (x : A.Total n)
    (hx : A.differential n (n-1) x = 0) (hv : A.v n (n-1) p (x p) = 0) :
    A.IsHorizontalCycle n p ((A.verticalBoundaries n p).mkQ ⟨x p,hv⟩) := by
  cases p with
  | zero => trivial
  | succ p =>
    change A.horizontalOnHomology n (n-1) p (by omega) ((A.verticalBoundaries n (p+1)).mkQ
      ⟨x (p+1),hv⟩) = 0
    have h := congrArg (fun a : A.Total (n-1) => a p) hx
    rw [A.differential_component] at h
    have h' : A.h n (n-1) p (x (p+1)) = -(A.v n (n-1) p (x p)) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    apply A.horizontalOnHomology_zero_of_boundary _ _ _ (by omega) _ (-x p)
    rw [map_neg]
    exact h'

theorem total_exists_supportBound (n : ℤ) (x : A.Total n) : ∃ N : ℕ, ∀ p ≥ N, x p = 0 := by
  refine ⟨x.support.sup id + 1,?_⟩
  intro p hp
  by_contra hz
  have hm : p ∈ x.support := DFinsupp.mem_support_iff.mpr hz
  have hl : p ≤ x.support.sup id := Finset.le_sup (f:=id) hm
  omega

def twoTermChain (n : ℤ) (N : ℕ) (w : A.X n (N+1)) (t : A.X n N) : A.Total n :=
  DirectSum.of (fun p => ↑(A.X n p)) (N+1) w + DirectSum.of (fun p => ↑(A.X n p)) N t

theorem twoTermChain_low (n : ℤ) (N : ℕ) (w : A.X n (N+1)) (t : A.X n N) :
    A.twoTermChain n N w t N = t := by
  change (DirectSum.of (fun p => ↑(A.X n p)) (N+1) w) N +
    (DirectSum.of (fun p => ↑(A.X n p)) N t) N = t
  rw [DirectSum.of_eq_of_ne _ _ _ (by omega),DirectSum.of_eq_same,zero_add]

theorem twoTermChain_high (n : ℤ) (N : ℕ) (w : A.X n (N+1)) (t : A.X n N) :
    A.twoTermChain n N w t (N+1) = w := by
  change (DirectSum.of (fun p => ↑(A.X n p)) (N+1) w) (N+1) +
    (DirectSum.of (fun p => ↑(A.X n p)) N t) (N+1) = w
  rw [DirectSum.of_eq_same,DirectSum.of_eq_of_ne _ _ _ (by omega),add_zero]

theorem twoTermChain_above (n : ℤ) (N p : ℕ) (w : A.X n (N+1)) (t : A.X n N)
    (hp : N+1 < p) : A.twoTermChain n N w t p = 0 := by
  change (DirectSum.of (fun p => ↑(A.X n p)) (N+1) w) p +
    (DirectSum.of (fun p => ↑(A.X n p)) N t) p = 0
  rw [DirectSum.of_eq_of_ne _ _ _ (by omega),DirectSum.of_eq_of_ne _ _ _ (by omega),zero_add]

theorem twoTermDifferential_at (n : ℤ) (N : ℕ) (w : A.X (n+1) (N+1)) (t : A.X (n+1) N) :
    (A.differential (n+1) n (A.twoTermChain (n+1) N w t)) N =
      A.v (n+1) n N t + A.h (n+1) n N w := by
  rw [A.differential_component,A.twoTermChain_low,A.twoTermChain_high]

theorem twoTermDifferential_above (n : ℤ) (N p : ℕ) (w : A.X (n+1) (N+1))
    (t : A.X (n+1) N) (hw : A.v (n+1) n (N+1) w = 0) (hp : N < p) :
    (A.differential (n+1) n (A.twoTermChain (n+1) N w t)) p = 0 := by
  rw [A.differential_component,A.twoTermChain_above (n+1) N (p+1) w t (by omega),map_zero,add_zero]
  by_cases he : p=N+1
  · subst p
    rw [A.twoTermChain_high,hw]
  · rw [A.twoTermChain_above (n+1) N p w t (by omega),map_zero]

theorem total_acyclic_of_exact_aux (hA : A.VerticalHomologyExact) (n : ℤ) (N : ℕ)
    (x : A.Total n) (hx : A.differential n (n-1) x = 0) (hs : ∀ p ≥ N, x p = 0) :
    ∃ y : A.Total (n+1), A.differential (n+1) n y = x := by
  induction N generalizing x with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero]
    ext p
    exact (hs p (Nat.zero_le p)).symm
  | succ N ih =>
    have hv := A.totalTopVerticalCycle n N x hx (hs (N+1) le_rfl)
    have hh := A.totalTopHorizontalCycle n N x hx hv
    obtain ⟨w,hw,t,ht⟩ := A.lift_verticalHomologyExact hA n N ⟨x N,hv⟩ hh
    let y := A.twoTermChain (n+1) N w t
    let x' := x - A.differential (n+1) n y
    have hx' : A.differential n (n-1) x' = 0 := by
      change A.differential n (n-1) (x - A.differential (n+1) n y) = 0
      rw [map_sub,hx,A.differential_differential,sub_self]
    have hs' : ∀ p ≥ N, x' p = 0 := by
      intro p hp
      change x p - (A.differential (n+1) n y) p = 0
      by_cases he : p=N
      · subst p
        rw [A.twoTermDifferential_at,add_comm,ht,sub_self]
      · rw [hs p (by omega),A.twoTermDifferential_above n N p w t hw (by omega),sub_zero]
    obtain ⟨y',hy'⟩ := ih x' hx' hs'
    refine ⟨y + y',?_⟩
    rw [map_add,hy']
    change A.differential (n+1) n y + (x - A.differential (n+1) n y) = x
    abel

theorem total_acyclic_of_exact (hA : A.VerticalHomologyExact) (n : ℤ)
    (x : A.Total n) (hx : A.differential n (n-1) x = 0) :
    ∃ y : A.Total (n+1), A.differential (n+1) n y = x := by
  obtain ⟨N,hN⟩ := A.total_exists_supportBound n x
  exact A.total_acyclic_of_exact_aux hA n N x hx hN

theorem total_differential_exact (hA : A.VerticalHomologyExact) (n : ℤ) :
    LinearMap.range (A.differential (n+1) n) = LinearMap.ker (A.differential n (n-1)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact A.differential_differential _ _ _ y
  · intro hx
    exact A.total_acyclic_of_exact hA n x hx

end RationalSpectrumBicomplex



section RationalChainFormality

variable (C : ChainComplex (ModuleCat.{u} ℚ) ℤ)

abbrev rationalHomologyComplex : ChainComplex (ModuleCat.{u} ℚ) ℤ where
  X n := C.homology n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def rationalCycleRetraction (n : ℤ) : C.X n ⟶ C.cycles n :=
  ModuleCat.ofHom (LinearMap.leftInverse (C.iCycles n).hom)

theorem rationalCycleRetraction_comp (n : ℤ) :
    C.iCycles n ≫ rationalCycleRetraction C n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  exact LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp inferInstance))

def rationalHomologySectionDegree (n : ℤ) : C.homology n ⟶ C.cycles n := by
  letI : Projective (C.homology n) :=
    ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ (C.homology n))
  exact Projective.factorThru (𝟙 (C.homology n)) (C.homologyπ n)

theorem rationalHomologySectionDegree_comp (n : ℤ) :
    rationalHomologySectionDegree C n ≫ C.homologyπ n = 𝟙 _ := by
  unfold rationalHomologySectionDegree
  exact Projective.factorThru_comp _ _

def rationalHomologySection :
    rationalHomologyComplex C ⟶ C where
  f n := rationalHomologySectionDegree C n ≫ C.iCycles n
  comm' n m _ := by
    change (rationalHomologySectionDegree C n ≫ C.iCycles n) ≫ C.d n m =
      0 ≫ (rationalHomologySectionDegree C m ≫ C.iCycles m)
    simp

def rationalHomologyProjection :
    C ⟶ rationalHomologyComplex C where
  f n := rationalCycleRetraction C n ≫ C.homologyπ n
  comm' n m _ := by
    change (rationalCycleRetraction C n ≫ C.homologyπ n) ≫ 0 =
      C.d n m ≫ (rationalCycleRetraction C m ≫ C.homologyπ m)
    rw [comp_zero,←C.toCycles_i n m,Category.assoc,
      ←Category.assoc (C.iCycles m),rationalCycleRetraction_comp,Category.id_comp,
      C.toCycles_comp_homologyπ]

theorem rationalHomologySection_projection :
    rationalHomologySection C ≫ rationalHomologyProjection C = 𝟙 _ := by
  ext1 n
  change (rationalHomologySectionDegree C n ≫ C.iCycles n) ≫
    (rationalCycleRetraction C n ≫ C.homologyπ n) = 𝟙 _
  rw [Category.assoc,←Category.assoc (C.iCycles n),rationalCycleRetraction_comp,
    Category.id_comp,rationalHomologySectionDegree_comp]

theorem rationalHomologySection_cyclesMap (n : ℤ) :
    cyclesMap (rationalHomologySection C) n =
      (rationalHomologyComplex C).iCycles n ≫ rationalHomologySectionDegree C n := by
  apply (cancel_mono (C.iCycles n)).mp
  rw [cyclesMap_i]
  rfl

theorem rationalHomologySection_homology_relation (n : ℤ) :
    (rationalHomologyComplex C).homologyπ n ≫
      homologyMap (rationalHomologySection C) n = (rationalHomologyComplex C).iCycles n := by
  rw [homologyπ_naturality,rationalHomologySection_cyclesMap,Category.assoc,
    rationalHomologySectionDegree_comp,Category.comp_id]

theorem rationalHomologySection_quasiIso :
    QuasiIso (rationalHomologySection C) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hπ : IsIso ((rationalHomologyComplex C).homologyπ n) :=
    (rationalHomologyComplex C).isIso_homologyπ ((ComplexShape.down ℤ).prev n) n rfl rfl
  have hi : IsIso ((rationalHomologyComplex C).iCycles n) :=
    (rationalHomologyComplex C).isIso_iCycles n ((ComplexShape.down ℤ).next n) rfl rfl
  have h : IsIso ((rationalHomologyComplex C).homologyπ n ≫
      homologyMap (rationalHomologySection C) n) := by
    rw [rationalHomologySection_homology_relation]
    exact hi
  exact IsIso.of_isIso_comp_left ((rationalHomologyComplex C).homologyπ n)
    (homologyMap (rationalHomologySection C) n)

variable {C} {D : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : C ⟶ D)

def rationalHomologyComplexMap :
    rationalHomologyComplex C ⟶ rationalHomologyComplex D where
  f n := homologyMap f n
  comm' _ _ _ := by simp [rationalHomologyComplex]

theorem rationalHomologyComplexMap_as_composite :
    rationalHomologyComplexMap f =
      rationalHomologySection C ≫ f ≫ rationalHomologyProjection D := by
  ext1 n
  change homologyMap f n =
    (rationalHomologySectionDegree C n ≫ C.iCycles n) ≫
      f.f n ≫ rationalCycleRetraction D n ≫ D.homologyπ n
  rw [Category.assoc,←Category.assoc (C.iCycles n),
    ←cyclesMap_i f n,Category.assoc,←Category.assoc (D.iCycles n),
    rationalCycleRetraction_comp,Category.id_comp,←homologyπ_naturality,
    ←Category.assoc,rationalHomologySectionDegree_comp,Category.id_comp]

theorem rationalHomologyLeftInverseDegree (n : ℤ)
    (h : Function.Injective (homologyMap f n)) :
    ∃ l : (D.homology n : Type u) →ₗ[ℚ] (C.homology n : Type u),
      l.comp (homologyMap f n).hom = LinearMap.id :=
  ⟨LinearMap.leftInverse (homologyMap f n).hom,
    LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr h)⟩

def rationalHomologyLeftInverse (h : ∀ n, Function.Injective (homologyMap f n)) :
    rationalHomologyComplex D ⟶ rationalHomologyComplex C where
  f n := ModuleCat.ofHom (rationalHomologyLeftInverseDegree f n (h n)).choose
  comm' n m _ := by
    change (ModuleCat.ofHom (rationalHomologyLeftInverseDegree f n (h n)).choose :
      D.homology n ⟶ C.homology n) ≫ (0 : C.homology n ⟶ C.homology m) =
        (0 : D.homology n ⟶ D.homology m) ≫
          (ModuleCat.ofHom (rationalHomologyLeftInverseDegree f m (h m)).choose :
            D.homology m ⟶ C.homology m)
    exact comp_zero.trans zero_comp.symm

theorem rationalHomologyLeftInverse_comp (h : ∀ n, Function.Injective (homologyMap f n)) :
    rationalHomologyComplexMap f ≫ rationalHomologyLeftInverse f h = 𝟙 _ := by
  ext1 n
  apply ModuleCat.hom_ext
  exact (rationalHomologyLeftInverseDegree f n (h n)).choose_spec

end RationalChainFormality

section RationalChainLocalization

abbrev rationalChainQuasiIso := HomologicalComplex.quasiIso (ModuleCat.{u} ℚ) (ComplexShape.down ℤ)

abbrev RationalChainSpectrum := rationalChainQuasiIso.{u}.Localization

abbrev rationalChainSpectrumFunctor :
    ChainComplex (ModuleCat.{u} ℚ) ℤ ⥤ RationalChainSpectrum.{u} :=
  rationalChainQuasiIso.{u}.Q

theorem rationalChainSpectrumFunctor_map_iso
    {C D : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : C ⟶ D) (h : QuasiIso f) :
    IsIso (rationalChainSpectrumFunctor.map f) :=
  Localization.inverts rationalChainSpectrumFunctor rationalChainQuasiIso.{u} _
    ((HomologicalComplex.mem_quasiIso_iff f).mpr h)

theorem rationalChainSpectrumFunctor_split_injective
    {C D : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : C ⟶ D)
    (h : ∀ n, Function.Injective (homologyMap f n)) :
    ∃ r : rationalChainSpectrumFunctor.obj D ⟶ rationalChainSpectrumFunctor.obj C,
      rationalChainSpectrumFunctor.map f ≫ r = 𝟙 _ := by
  let Q := rationalChainSpectrumFunctor.{u}
  let i := rationalHomologySection C
  let p := rationalHomologyProjection D
  let l := rationalHomologyLeftInverse f h
  have hi : IsIso (Q.map i) :=
    rationalChainSpectrumFunctor_map_iso i (rationalHomologySection_quasiIso C)
  have hchain : i ≫ f ≫ p ≫ l ≫ i = i := by
    calc
      _ = ((i ≫ f ≫ p) ≫ l) ≫ i := by simp [Category.assoc]
      _ = (rationalHomologyComplexMap f ≫ l) ≫ i := by rw [rationalHomologyComplexMap_as_composite]
      _ = i := by rw [rationalHomologyLeftInverse_comp,Category.id_comp]
  refine ⟨Q.map p ≫ Q.map l ≫ Q.map i,?_⟩
  apply (cancel_epi (Q.map i)).mp
  have hc := congrArg Q.map hchain
  simp only [CategoryTheory.Functor.map_comp] at hc
  change Q.map i ≫ Q.map f ≫ Q.map p ≫ Q.map l ≫ Q.map i = Q.map i ≫ 𝟙 _
  simpa only [Category.comp_id] using hc

end RationalChainLocalization

namespace RationalSpectrumBicomplex

structure Map (A B : RationalSpectrumBicomplex.{u}) where
  component : ∀ n p, A.X n p →ₗ[ℚ] B.X n p
  comm_v : ∀ n m p (x : A.X n p), B.v n m p (component n p x) = component m p (A.v n m p x)
  comm_h : ∀ n m p (x : A.X n (p+1)), B.h n m p (component n (p+1) x) =
    component m p (A.h n m p x)

variable {A B : RationalSpectrumBicomplex.{u}} (f : Map A B)

def Map.totalLinear (n : ℤ) : A.Total n →ₗ[ℚ] B.Total n :=
  DirectSum.lmap (f.component n)

@[simp] theorem Map.totalLinear_component (n : ℤ) (x : A.Total n) (p : ℕ) :
    (f.totalLinear n x) p = f.component n p (x p) := rfl

theorem Map.totalLinear_comm (n m : ℤ) (x : A.Total n) :
    B.differential n m (f.totalLinear n x) = f.totalLinear m (A.differential n m x) := by
  ext p
  rw [B.differential_component,Map.totalLinear_component,Map.totalLinear_component,
    Map.totalLinear_component,A.differential_component,map_add,f.comm_v,f.comm_h]

def Map.totalMap : A.totalChainComplex ⟶ B.totalChainComplex where
  f n := ModuleCat.ofHom (f.totalLinear n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact f.totalLinear_comm n m

variable (A)

def IsRowCycle (n : ℤ) (p : ℕ) (a : A.X n p) : Prop :=
  A.v n (n-1) p a = 0 ∧
    match p with
    | 0 => True
    | q+1 => ∃ t : A.X n q, A.h n (n-1) q a = A.v n (n-1) q t

def IsRowBoundary (n : ℤ) (p : ℕ) (a : A.X n p) : Prop :=
  ∃ w : A.X (n+1) (p+1), A.v (n+1) n (p+1) w = 0 ∧
    ∃ t : A.X (n+1) p, A.h (n+1) n p w + A.v (n+1) n p t = a

theorem rowCycle_of_totalCycle (n : ℤ) (p : ℕ) (x : A.Total n)
    (hx : A.differential n (n-1) x = 0) (hp : x (p+1) = 0) :
    A.IsRowCycle n p (x p) := by
  refine ⟨A.totalTopVerticalCycle n p x hx hp,?_⟩
  cases p with
  | zero => trivial
  | succ p =>
    refine ⟨-x p,?_⟩
    have h := congrArg (fun y : A.Total (n-1) => y p) hx
    rw [A.differential_component,DFinsupp.zero_apply] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem rowCycle_lift (n : ℤ) (p : ℕ) (z : A.X n p) (hz : A.IsRowCycle n p z) :
    ∃ x : A.Total n, x p = z ∧ (∀ r > p, x r = 0) ∧
      (∀ r, p ≤ r+1 → (A.differential n (n-1) x) r = 0) := by
  cases p with
  | zero =>
    let x : A.Total n := DirectSum.of (fun p => ↑(A.X n p)) 0 z
    refine ⟨x,DirectSum.of_eq_same (β:=fun p => ↑(A.X n p)) 0 z,?_,?_⟩
    · intro r hr
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    · intro r _
      rw [A.differential_component]
      dsimp only [x]
      rw [DirectSum.of_eq_of_ne (β:=fun p => ↑(A.X n p)) 0 (r+1) z (by omega),map_zero,add_zero]
      by_cases hr : r=0
      · subst r
        rw [DirectSum.of_eq_same]
        exact hz.1
      · rw [DirectSum.of_eq_of_ne (β:=fun p => ↑(A.X n p)) 0 r z hr,map_zero]
  | succ p =>
    obtain ⟨t,ht⟩ := hz.2
    let x := A.twoTermChain n p z (-t)
    refine ⟨x,A.twoTermChain_high n p z (-t),?_,?_⟩
    · intro r hr
      exact A.twoTermChain_above n p r z (-t) hr
    · intro r hr
      by_cases he : r=p
      · subst r
        rw [A.differential_component,A.twoTermChain_low,A.twoTermChain_high,ht,map_neg,neg_add_cancel]
      · rw [A.differential_component,A.twoTermChain_above n p (r+1) z (-t) (by omega),map_zero,add_zero]
        by_cases he' : r=p+1
        · subst r
          rw [A.twoTermChain_high]
          exact hz.1
        · rw [A.twoTermChain_above n p r z (-t) (by omega),map_zero]

variable {A}

def Map.IsRowQuasiIso : Prop :=
  (∀ n p (a : A.X n p), A.IsRowCycle n p a → B.IsRowBoundary n p (f.component n p a) →
    A.IsRowBoundary n p a) ∧
  (∀ n p (b : B.X n p), B.IsRowCycle n p b →
    ∃ a : A.X n p, A.IsRowCycle n p a ∧ B.IsRowBoundary n p (b-f.component n p a))

def Map.IsConeCycle (n : ℤ) (b : B.Total (n+1)) (a : A.Total n) : Prop :=
  B.differential (n+1) n b + f.totalLinear n a = 0 ∧ A.differential n (n-1) a = 0

theorem Map.coneCycle_component (n : ℤ) (b : B.Total (n+1)) (a : A.Total n)
    (h : f.IsConeCycle n b a) (p : ℕ) :
    B.v (n+1) n p (b p) + B.h (n+1) n p (b (p+1)) +
      f.component n p (a p) = 0 := by
  have e := congrArg (fun x : B.Total n => x p) h.1
  change (B.differential (n+1) n b) p + (f.totalLinear n a) p = 0 at e
  rwa [B.differential_component,Map.totalLinear_component] at e

theorem Map.coneCycle_sub_boundary (n : ℤ) (b : B.Total (n+1)) (a : A.Total n)
    (h : f.IsConeCycle n b a) (c : B.Total (n+1+1)) (d : A.Total (n+1)) :
    f.IsConeCycle n (b - (B.differential (n+1+1) (n+1) c + f.totalLinear (n+1) d))
      (a + A.differential (n+1) n d) := by
  constructor
  · rw [map_sub,map_add,B.differential_differential,zero_add,f.totalLinear_comm,map_add]
    have e := h.1
    calc
      _ = B.differential (n+1) n b + f.totalLinear n a := by abel
      _ = 0 := e
  · rw [map_add,h.2,A.differential_differential,add_zero]

theorem Map.coneCycle_lowerA (hf : f.IsRowQuasiIso) (n : ℤ) (p : ℕ)
    (b : B.Total (n+1)) (a : A.Total n) (hc : f.IsConeCycle n b a)
    (hb : ∀ r > p+1, b r = 0) (ha : ∀ r > p, a r = 0) :
    ∃ d : A.Total (n+1),
      (∀ r > p+1, d r = 0) ∧
      (∀ r ≥ p, (a+A.differential (n+1) n d) r = 0) := by
  have hrc := A.rowCycle_of_totalCycle n p a hc.2 (ha _ (by omega))
  have hw : B.v (n+1) n (p+1) (b (p+1)) = 0 := by
    have h := f.coneCycle_component n b a hc (p+1)
    rw [hb (p+2) (by omega),ha (p+1) (by omega),map_zero,map_zero,add_zero,add_zero] at h
    exact h
  have hbd : B.IsRowBoundary n p (f.component n p (a p)) := by
    refine ⟨-b (p+1),by rw [map_neg,hw,neg_zero],-b p,?_⟩
    rw [map_neg,map_neg]
    have hh := f.coneCycle_component n b a hc p
    have hh' : B.v (n+1) n p (b p) + B.h (n+1) n p (b (p+1)) =
        -(f.component n p (a p)) := eq_neg_of_add_eq_zero_left hh
    rw [←neg_add,add_comm,hh',neg_neg]
  obtain ⟨w,hw,t,ht⟩ := hf.1 n p (a p) hrc hbd
  let d := -A.twoTermChain (n+1) p w t
  refine ⟨d,?_,?_⟩
  · intro r hr
    change -A.twoTermChain (n+1) p w t r = 0
    rw [A.twoTermChain_above (n+1) p r w t hr,neg_zero]
  · intro r hr
    change a r + A.differential (n+1) n (-A.twoTermChain (n+1) p w t) r = 0
    rw [map_neg]
    change a r + -(A.differential (n+1) n (A.twoTermChain (n+1) p w t)) r = 0
    by_cases he : r=p
    · subst r
      rw [A.twoTermDifferential_at,add_comm (A.v _ _ _ t),ht,add_neg_cancel]
    · rw [ha r (by omega),A.twoTermDifferential_above n p r w t hw (by omega),neg_zero,add_zero]

theorem Map.coneCycle_lowerB (hf : f.IsRowQuasiIso) (n : ℤ) (p : ℕ)
    (b : B.Total (n+1)) (a : A.Total n) (hc : f.IsConeCycle n b a)
    (hb : ∀ r > p, b r = 0) (ha : ∀ r, p ≤ r+1 → a r = 0) :
    ∃ (c : B.Total (n+1+1)) (d : A.Total (n+1)),
      (∀ r ≥ p, (b-(B.differential (n+1+1) (n+1) c + f.totalLinear (n+1) d)) r = 0) ∧
      (∀ r, p ≤ r+1 → (a+A.differential (n+1) n d) r = 0) := by
  have hbCycle : B.IsRowCycle (n+1) p (b p) := by
    unfold IsRowCycle
    rw [add_sub_cancel_right]
    constructor
    · have hc' := f.coneCycle_component n b a hc p
      rw [hb (p+1) (by omega),ha p (by omega),map_zero,map_zero,add_zero,add_zero] at hc'
      exact hc'
    · cases p with
      | zero => trivial
      | succ p =>
        refine ⟨-b p,?_⟩
        have h := f.coneCycle_component n b a hc p
        rw [ha p le_rfl,map_zero,add_zero] at h
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  obtain ⟨z,hz,w,hw,t,ht⟩ := hf.2 (n+1) p (b p) hbCycle
  obtain ⟨d,hd,hdu,hdd⟩ := A.rowCycle_lift (n+1) p z hz
  rw [add_sub_cancel_right] at hdd
  refine ⟨B.twoTermChain (n+1+1) p w t,d,?_,?_⟩
  · intro r hr
    change b r - ((B.differential (n+1+1) (n+1) (B.twoTermChain (n+1+1) p w t)) r +
      (f.totalLinear (n+1) d) r) = 0
    rw [f.totalLinear_component]
    by_cases he : r=p
    · subst r
      rw [B.twoTermDifferential_at,hd,add_comm (B.v _ _ _ t),ht]
      abel
    · rw [hb r (by omega),B.twoTermDifferential_above (n+1) p r w t hw (by omega),
        hdu r (by omega),map_zero,add_zero,sub_zero]
  · intro r hr
    change a r + (A.differential (n+1) n d) r = 0
    rw [ha r hr,hdd r hr,add_zero]

theorem Map.coneCycle_isBoundary_aux (hf : f.IsRowQuasiIso) (n : ℤ) (N : ℕ)
    (b : B.Total (n+1)) (a : A.Total n) (hc : f.IsConeCycle n b a)
    (hb : ∀ r ≥ N, b r = 0) (ha : ∀ r, N ≤ r+1 → a r = 0) :
    ∃ (c : B.Total (n+1+1)) (d : A.Total (n+1)),
      B.differential (n+1+1) (n+1) c + f.totalLinear (n+1) d = b ∧
      -(A.differential (n+1) n d) = a := by
  induction N generalizing b a with
  | zero =>
    refine ⟨0,0,?_,?_⟩
    · rw [map_zero,map_zero,add_zero]
      ext r
      exact (hb r (Nat.zero_le r)).symm
    · rw [map_zero,neg_zero]
      ext r
      exact (ha r (Nat.zero_le _)).symm
  | succ p ih =>
    have he : ∃ d : A.Total (n+1), (∀ r > p, d r = 0) ∧
        (∀ r, p ≤ r+1 → (a+A.differential (n+1) n d) r = 0) := by
      cases p with
      | zero =>
        refine ⟨0,fun _ _ => rfl,?_⟩
        rw [map_zero,add_zero]
        intro r _
        exact ha r (by omega)
      | succ p =>
        obtain ⟨d,hd,hda⟩ := f.coneCycle_lowerA hf n p b a hc
          (fun r hr => hb r (by omega)) (fun r hr => ha r (by omega))
        refine ⟨d,hd,fun r hr => hda r (by omega)⟩
    obtain ⟨d₀,hd₀,hda₀⟩ := he
    let b' := b - f.totalLinear (n+1) d₀
    let a' := a + A.differential (n+1) n d₀
    have hc' : f.IsConeCycle n b' a' := by
      simpa [b',a'] using f.coneCycle_sub_boundary n b a hc 0 d₀
    have hb' : ∀ r > p, b' r = 0 := by
      intro r hr
      change b r - (f.totalLinear (n+1) d₀) r = 0
      rw [f.totalLinear_component,hb r (by omega),hd₀ r hr,map_zero,sub_zero]
    obtain ⟨c₁,d₁,hb₁,ha₁⟩ := f.coneCycle_lowerB hf n p b' a' hc' hb' hda₀
    let b'' := b' - (B.differential (n+1+1) (n+1) c₁ + f.totalLinear (n+1) d₁)
    let a'' := a' + A.differential (n+1) n d₁
    have hc'' : f.IsConeCycle n b'' a'' := f.coneCycle_sub_boundary n b' a' hc' c₁ d₁
    obtain ⟨c₂,d₂,hb₂,ha₂⟩ := ih b'' a'' hc'' hb₁ ha₁
    refine ⟨c₁+c₂,d₀+d₁+d₂,?_,?_⟩
    · calc
        _ = B.differential (n+1+1) (n+1) c₂ + f.totalLinear (n+1) d₂ +
            (B.differential (n+1+1) (n+1) c₁ + f.totalLinear (n+1) d₁) +
            f.totalLinear (n+1) d₀ := by simp only [map_add]; abel
        _ = b := by rw [hb₂]; dsimp [b'',b']; abel
    · calc
        _ = -(A.differential (n+1) n d₂) - A.differential (n+1) n d₁ -
            A.differential (n+1) n d₀ := by simp only [map_add]; abel
        _ = a := by rw [ha₂]; dsimp [a'',a']; abel

theorem Map.coneCycle_isBoundary (hf : f.IsRowQuasiIso) (n : ℤ)
    (b : B.Total (n+1)) (a : A.Total n) (hc : f.IsConeCycle n b a) :
    ∃ (c : B.Total (n+1+1)) (d : A.Total (n+1)),
      B.differential (n+1+1) (n+1) c + f.totalLinear (n+1) d = b ∧
      -(A.differential (n+1) n d) = a := by
  obtain ⟨N,hN⟩ := B.total_exists_supportBound (n+1) b
  obtain ⟨M,hM⟩ := A.total_exists_supportBound n a
  exact f.coneCycle_isBoundary_aux hf n (max N (M+1)) b a hc
    (fun r hr => hN r (by omega)) (fun r hr => hM r (by omega))

theorem Map.totalCycles_injective (hf : f.IsRowQuasiIso) (n : ℤ) (a : A.Total n)
    (ha : A.differential n (n-1) a = 0) (b : B.Total (n+1))
    (hb : B.differential (n+1) n b = f.totalLinear n a) :
    ∃ d : A.Total (n+1), A.differential (n+1) n d = a := by
  have hc : f.IsConeCycle n (-b) a := ⟨by rw [map_neg,hb,neg_add_cancel],ha⟩
  obtain ⟨c,d,_,hd⟩ := f.coneCycle_isBoundary hf n (-b) a hc
  exact ⟨-d,by rw [map_neg,hd]⟩

theorem Map.totalCycles_surjective (hf : f.IsRowQuasiIso) (n : ℤ) (b : B.Total n)
    (hb : B.differential n (n-1) b = 0) :
    ∃ a : A.Total n, A.differential n (n-1) a = 0 ∧
      ∃ c : B.Total (n+1), B.differential (n+1) n c + f.totalLinear n a = b := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [add_sub_cancel_right] at hb ⊢
  have hc : f.IsConeCycle m b 0 := ⟨by rw [map_zero,add_zero,hb],map_zero _⟩
  obtain ⟨c,d,hc,hd⟩ := f.coneCycle_isBoundary hf m b 0 hc
  exact ⟨d,neg_eq_zero.mp hd,c,hc⟩

def explicitTotalCycles (A : RationalSpectrumBicomplex.{u}) (n : ℤ) :=
  LinearMap.ker (A.differential n (n-1))

def explicitTotalBoundaryMap (A : RationalSpectrumBicomplex.{u}) (n : ℤ) :
    A.Total (n+1) →ₗ[ℚ] A.explicitTotalCycles n :=
  (A.differential (n+1) n).codRestrict _ (fun x => A.differential_differential _ _ _ x)

abbrev explicitTotalBoundaries (A : RationalSpectrumBicomplex.{u}) (n : ℤ) :=
  LinearMap.range (A.explicitTotalBoundaryMap n)

def Map.explicitTotalCycleMap (n : ℤ) : A.explicitTotalCycles n →ₗ[ℚ] B.explicitTotalCycles n :=
  (f.totalLinear n).restrict (fun x hx => by
    change B.differential n (n-1) (f.totalLinear n x) = 0
    rw [f.totalLinear_comm,show A.differential n (n-1) x=0 from hx,map_zero])

def Map.explicitTotalHomologyMap (n : ℤ) :
    (A.explicitTotalCycles n ⧸ A.explicitTotalBoundaries n) →ₗ[ℚ]
      (B.explicitTotalCycles n ⧸ B.explicitTotalBoundaries n) :=
  (A.explicitTotalBoundaries n).mapQ (B.explicitTotalBoundaries n)
    (f.explicitTotalCycleMap n) (by
      rintro x ⟨w,rfl⟩
      refine ⟨f.totalLinear (n+1) w,Subtype.ext ?_⟩
      exact f.totalLinear_comm (n+1) n w)

theorem Map.explicitTotalHomologyMap_bijective (hf : f.IsRowQuasiIso) (n : ℤ) :
    Function.Bijective (f.explicitTotalHomologyMap n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a,rfl⟩ := (A.explicitTotalBoundaries n).mkQ_surjective z
    change (B.explicitTotalBoundaries n).mkQ (f.explicitTotalCycleMap n a) = 0 at hz
    have hm : f.explicitTotalCycleMap n a ∈ B.explicitTotalBoundaries n :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨b,hb⟩ := hm
    have he : B.differential (n+1) n b = f.totalLinear n a.val := congrArg Subtype.val hb
    obtain ⟨d,hd⟩ := f.totalCycles_injective hf n a.val a.property b he
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨d,Subtype.ext hd⟩
  · intro z
    obtain ⟨b,rfl⟩ := (B.explicitTotalBoundaries n).mkQ_surjective z
    obtain ⟨a,ha,c,hc⟩ := f.totalCycles_surjective hf n b.val b.property
    refine ⟨(A.explicitTotalBoundaries n).mkQ ⟨a,ha⟩,?_⟩
    change (B.explicitTotalBoundaries n).mkQ (f.explicitTotalCycleMap n ⟨a,ha⟩) =
      (B.explicitTotalBoundaries n).mkQ b
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-c,Subtype.ext ?_⟩
    change B.differential (n+1) n (-c) = f.totalLinear n a - b.val
    rw [map_neg,←hc]
    abel

attribute [local implicit_reducible] ShortComplex.moduleCatLeftHomologyData

def Map.explicitTotalLeftHomologyMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' _ _ (n+1) n (n-1)).map f.totalMap)
      (A.totalChainComplex.sc' (n+1) n (n-1)).moduleCatLeftHomologyData
      (B.totalChainComplex.sc' (n+1) n (n-1)).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (f.explicitTotalCycleMap n)
  φH := ModuleCat.ofHom (f.explicitTotalHomologyMap n)
  commi := rfl
  commf' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (f.totalLinear_comm (n+1) n x).symm
  commπ := rfl

theorem Map.totalMap_quasiIso (hf : f.IsRowQuasiIso) : QuasiIso f.totalMap := by
  rw [quasiIso_iff]
  intro n
  let γ := f.explicitTotalLeftHomologyMapData n
  apply (quasiIsoAt_iff' f.totalMap (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' (by rfl))
    ((ComplexShape.down ℤ).next_eq' (by change n-1+1=n; omega))).mpr
  exact γ.quasiIso_iff.mpr ((ConcreteCategory.isIso_iff_bijective γ.φH).mpr
    (f.explicitTotalHomologyMap_bijective hf n))

end RationalSpectrumBicomplex

end Novikov
