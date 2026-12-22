module

public import NovikovDefinitions.HigherSignature
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Function
open scoped Simplicial

namespace Novikov.HomotopySphere

universe u v

section Homology

variable (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (L : ChainComplex (ModuleCat.{v} ℤ) ℕ)

theorem homologyπ_eq_zero_iff_int (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ w : K.X (n + 1), K.d (n + 1) n w = K.iCycles n z := by
  have hi : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  have ex : (ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ (n + 1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n + 1) n hi)
  rw [ShortComplex.moduleCat_exact_iff] at ex
  have mono : Injective (K.iCycles n) := (ModuleCat.mono_iff_injective _).mp inferInstance
  have tc : ∀ w, K.iCycles n (K.toCycles (n + 1) n w) = K.d (n + 1) n w := fun w =>
    ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) w
  constructor
  · intro h
    obtain ⟨w, hw⟩ := ex z h
    exact ⟨w, (tc w).symm.trans (congrArg _ hw)⟩
  · rintro ⟨w, hw⟩
    have e : K.toCycles (n + 1) n w = z := mono ((tc w).trans hw)
    rw [← e]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n + 1) n) w

theorem homologyπ_surjective_int (n : ℕ) : Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

structure ChainTransfer where
  equiv : ∀ i, K.X i ≃ₗ[ℤ] L.X i
  comm : ∀ i j x, equiv j (K.d i j x) = L.d i j (equiv i x)

variable {K L}

namespace ChainTransfer

variable (φ : ChainTransfer K L)

def symm : ChainTransfer L K where
  equiv i := (φ.equiv i).symm
  comm i j x := by
    apply (φ.equiv j).injective
    rw [LinearEquiv.apply_symm_apply, φ.comm, LinearEquiv.apply_symm_apply]

theorem exists_cycle (n : ℕ) (z : K.cycles n) :
    ∃ z' : L.cycles n, L.iCycles n z' = φ.equiv n (K.iCycles n z) := by
  have h : L.d n ((ComplexShape.down ℕ).next n) (φ.equiv n (K.iCycles n z)) = 0 := by
    rw [← φ.comm]
    have h0 : K.d n ((ComplexShape.down ℕ).next n) (K.iCycles n z) = 0 :=
      ConcreteCategory.congr_hom (K.iCycles_d n ((ComplexShape.down ℕ).next n)) z
    rw [h0, map_zero]
  exact ⟨L.cyclesMk (φ.equiv n (K.iCycles n z)) _ rfl h, L.i_cyclesMk _ _ _ _⟩

def cycle (n : ℕ) (z : K.cycles n) : L.cycles n := (φ.exists_cycle n z).choose

theorem iCycles_cycle (n : ℕ) (z : K.cycles n) :
    L.iCycles n (φ.cycle n z) = φ.equiv n (K.iCycles n z) := (φ.exists_cycle n z).choose_spec

theorem homologyπ_cycle_eq {n : ℕ} {z w : K.cycles n} (h : K.homologyπ n z = K.homologyπ n w) :
    L.homologyπ n (φ.cycle n z) = L.homologyπ n (φ.cycle n w) := by
  rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff_int] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨φ.equiv (n + 1) c, ?_⟩
  rw [← φ.comm, hc, map_sub, map_sub, map_sub, φ.iCycles_cycle, φ.iCycles_cycle]

def homologyFun (n : ℕ) (x : K.homology n) : L.homology n :=
  L.homologyπ n (φ.cycle n (homologyπ_surjective_int K n x).choose)

theorem homologyFun_homologyπ {n : ℕ} (z : K.cycles n) (z' : L.cycles n)
    (h : L.iCycles n z' = φ.equiv n (K.iCycles n z)) :
    φ.homologyFun n (K.homologyπ n z) = L.homologyπ n z' := by
  have mono : Injective (L.iCycles n) := (ModuleCat.mono_iff_injective _).mp inferInstance
  have e : φ.cycle n z = z' := mono ((φ.iCycles_cycle n z).trans h.symm)
  rw [← e]
  exact φ.homologyπ_cycle_eq (homologyπ_surjective_int K n _).choose_spec

theorem homologyFun_symm_apply (n : ℕ) (x : K.homology n) :
    φ.symm.homologyFun n (φ.homologyFun n x) = x := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective_int K n x
  rw [φ.homologyFun_homologyπ z (φ.cycle n z) (φ.iCycles_cycle n z)]
  refine φ.symm.homologyFun_homologyπ (φ.cycle n z) z ?_
  change K.iCycles n z = (φ.equiv n).symm (L.iCycles n (φ.cycle n z))
  rw [φ.iCycles_cycle, LinearEquiv.symm_apply_apply]

def homology (n : ℕ) : K.homology n ≃+ L.homology n where
  toFun := φ.homologyFun n
  invFun := φ.symm.homologyFun n
  left_inv := φ.homologyFun_symm_apply n
  right_inv x := φ.symm.homologyFun_symm_apply n x
  map_add' x y := by
    obtain ⟨z, rfl⟩ := homologyπ_surjective_int K n x
    obtain ⟨w, rfl⟩ := homologyπ_surjective_int K n y
    rw [← map_add, φ.homologyFun_homologyπ z _ (φ.iCycles_cycle n z),
      φ.homologyFun_homologyπ w _ (φ.iCycles_cycle n w),
      φ.homologyFun_homologyπ (z + w) (φ.cycle n z + φ.cycle n w) (by
        rw [map_add, φ.iCycles_cycle, φ.iCycles_cycle, map_add, map_add]),
      map_add]

theorem homology_natural {K' : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    {L' : ChainComplex (ModuleCat.{v} ℤ) ℕ} (ψ : ChainTransfer K' L') (f : K ⟶ K')
    (g : L ⟶ L') (h : ∀ i x, ψ.equiv i (f.f i x) = g.f i (φ.equiv i x)) (n : ℕ)
    (x : K.homology n) :
    ψ.homology n (homologyMap f n x) = homologyMap g n (φ.homology n x) := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective_int K n x
  have e1 : homologyMap f n (K.homologyπ n z) = K'.homologyπ n (cyclesMap f n z) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f n) z
  have e2 : homologyMap g n (L.homologyπ n (φ.cycle n z)) =
      L'.homologyπ n (cyclesMap g n (φ.cycle n z)) :=
    ConcreteCategory.congr_hom (homologyπ_naturality g n) (φ.cycle n z)
  change ψ.homologyFun n (homologyMap f n (K.homologyπ n z)) =
    homologyMap g n (φ.homologyFun n (K.homologyπ n z))
  rw [φ.homologyFun_homologyπ z _ (φ.iCycles_cycle n z), e1, e2]
  refine ψ.homologyFun_homologyπ _ _ ?_
  have c1 : K'.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) :=
    ConcreteCategory.congr_hom (cyclesMap_i f n) z
  have c2 : L'.iCycles n (cyclesMap g n (φ.cycle n z)) =
      g.f n (L.iCycles n (φ.cycle n z)) :=
    ConcreteCategory.congr_hom (cyclesMap_i g n) (φ.cycle n z)
  rw [c1, c2, h, φ.iCycles_cycle]

end ChainTransfer

end Homology

section Cokernel

theorem cokernel_f_eq_zero_iff {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) (n : ℕ)
    (x : L.X n) : (cokernel.π f).f n x = 0 ↔ ∃ y : K.X n, f.f n y = x := by
  have ex : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
  have ex' := ex.map (eval (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n)
  rw [ShortComplex.moduleCat_exact_iff] at ex'
  constructor
  · exact fun h => ex' x h
  · rintro ⟨y, rfl⟩
    have h := congrArg (fun g => g.f n) (cokernel.condition f)
    exact ConcreteCategory.congr_hom h y

theorem cokernel_f_surjective {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) (n : ℕ) :
    Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

variable {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} {K' L' : ChainComplex (ModuleCat.{v} ℤ) ℕ}

theorem exists_cokernelTransfer (f : K ⟶ L) (f' : K' ⟶ L') (φ : ChainTransfer K K')
    (ψ : ChainTransfer L L') (h : ∀ i x, ψ.equiv i (f.f i x) = f'.f i (φ.equiv i x)) :
    ∃ χ : ChainTransfer (cokernel f) (cokernel f'),
      ∀ i x, χ.equiv i ((cokernel.π f).f i x) = (cokernel.π f').f i (ψ.equiv i x) := by
  have key : ∀ i (x : L.X i), (cokernel.π f).f i x = 0 ↔
      (cokernel.π f').f i (ψ.equiv i x) = 0 := by
    intro i x
    rw [cokernel_f_eq_zero_iff, cokernel_f_eq_zero_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ.equiv i y, (h i y).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨(φ.equiv i).symm y, (ψ.equiv i).injective ?_⟩
      rw [h, LinearEquiv.apply_symm_apply, hy]
  have hex : ∀ i, ∃ e : (cokernel f).X i ≃ₗ[ℤ] (cokernel f').X i,
      ∀ x, e ((cokernel.π f).f i x) = (cokernel.π f').f i (ψ.equiv i x) := by
    intro i
    set p : L.X i →ₗ[ℤ] (cokernel f).X i := ((cokernel.π f).f i).hom with hp
    set q : L.X i →ₗ[ℤ] (cokernel f').X i :=
      ((cokernel.π f').f i).hom.comp (ψ.equiv i).toLinearMap with hq
    have hps : Surjective p := cokernel_f_surjective f i
    have hqs : Surjective q := (cokernel_f_surjective f' i).comp (ψ.equiv i).surjective
    have hker : LinearMap.ker p = LinearMap.ker q := by
      ext x
      exact key i x
    let e1 := p.quotKerEquivOfSurjective hps
    let e2 := q.quotKerEquivOfSurjective hqs
    refine ⟨e1.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e2), fun x => ?_⟩
    have h1 : e1.symm (p x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change e2 (Submodule.quotEquivOfEq _ _ hker (e1.symm (p x))) = q x
    rw [h1]
    rfl
  choose e he using hex
  refine ⟨⟨e, fun i j x => ?_⟩, he⟩
  obtain ⟨y, rfl⟩ := cokernel_f_surjective f i x
  have c1 : (cokernel f).d i j ((cokernel.π f).f i y) = (cokernel.π f).f j (L.d i j y) :=
    ConcreteCategory.congr_hom ((cokernel.π f).comm i j) y
  have c2 : (cokernel f').d i j ((cokernel.π f').f i (ψ.equiv i y)) =
      (cokernel.π f').f j (L'.d i j (ψ.equiv i y)) :=
    ConcreteCategory.congr_hom ((cokernel.π f').comm i j) (ψ.equiv i y)
  rw [c1, he, he, c2, ψ.comm]

end Cokernel

section Singular

abbrev Simplices (X : TopCat.{u}) (n : ℕ) : Type u := (TopCat.toSSet.obj X).obj (op ⦋n⦌)

def simplicesMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) : Simplices X n → Simplices Y n :=
  (TopCat.toSSet.map f).app (op ⦋n⦌)

def simplexFace (X : TopCat.{u}) (n : ℕ) (i : Fin (n + 2)) :
    Simplices X (n + 1) → Simplices X n :=
  (TopCat.toSSet.obj X).δ i

open Classical in
def chainsEquiv (X : TopCat.{u}) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ≃ₗ[ℤ] (Simplices X n →₀ ℤ) :=
  (ModuleCat.coprodIsoDirectSum
      (fun _ : Simplices X n => ModuleCat.of ℤ (ULift.{u} ℤ))).toLinearEquiv.trans
    ((finsuppLequivDFinsupp ℤ).symm.trans
      (Finsupp.mapRange.linearEquiv (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)))

def simplexChain (X : TopCat.{u}) (n : ℕ) (σ : Simplices X n) :
    ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integralSingularChainFunctor.obj X).X n :=
  Sigma.ι (fun _ : Simplices X n => ModuleCat.of ℤ (ULift.{u} ℤ)) σ

theorem chainsEquiv_simplexChain (X : TopCat.{u}) (n : ℕ) (σ : Simplices X n) (r : ULift.{u} ℤ) :
    chainsEquiv X n (simplexChain X n σ r) = Finsupp.single σ r.down := by
  classical
  have h : (ModuleCat.coprodIsoDirectSum
      (fun _ : Simplices X n => ModuleCat.of ℤ (ULift.{u} ℤ))).hom (simplexChain X n σ r) =
      DirectSum.lof ℤ (Simplices X n) (fun _ => ULift.{u} ℤ) σ r :=
    ConcreteCategory.congr_hom (ModuleCat.ι_coprodIsoDirectSum_hom
      (fun _ : Simplices X n => ModuleCat.of ℤ (ULift.{u} ℤ)) σ) r
  change Finsupp.mapRange.linearEquiv (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)
    ((finsuppLequivDFinsupp ℤ).symm ((ModuleCat.coprodIsoDirectSum
      (fun _ : Simplices X n => ModuleCat.of ℤ (ULift.{u} ℤ))).hom (simplexChain X n σ r))) = _
  rw [h]
  have h2 : (finsuppLequivDFinsupp ℤ).symm
      (DirectSum.lof ℤ (Simplices X n) (fun _ => ULift.{u} ℤ) σ r) = Finsupp.single σ r := by
    rw [LinearEquiv.symm_apply_eq]
    exact (Finsupp.toDFinsupp_single σ r).symm
  rw [h2]
  exact Finsupp.mapRange_single (hf := map_zero (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ))

theorem chains_induction {X : TopCat.{u}} {n : ℕ}
    {P : (integralSingularChainFunctor.obj X).X n → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ σ r, P (simplexChain X n σ r)) (x : (integralSingularChainFunctor.obj X).X n) :
    P x := by
  have h : ∀ c : Simplices X n →₀ ℤ, P ((chainsEquiv X n).symm c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rwa [map_zero]
    | add a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
    | single σ m =>
      have e : (chainsEquiv X n).symm (Finsupp.single σ m) = simplexChain X n σ (ULift.up m) := by
        rw [LinearEquiv.symm_apply_eq, chainsEquiv_simplexChain]
      rw [e]
      exact single σ _
  simpa using h (chainsEquiv X n x)

theorem chains_map_simplexChain {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (σ : Simplices X n)
    (r : ULift.{u} ℤ) :
    (integralSingularChainFunctor.map f).f n (simplexChain X n σ r) =
      simplexChain Y n (simplicesMap f n σ) r := by
  have h : simplexChain X n σ ≫ (integralSingularChainFunctor.map f).f n =
      simplexChain Y n (simplicesMap f n σ) := by
    change Sigma.ι _ σ ≫ Sigma.map' _ _ = _
    exact (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
  exact ConcreteCategory.congr_hom h r

theorem chains_d_simplexChain (X : TopCat.{u}) (n : ℕ) (σ : Simplices X (n + 1))
    (r : ULift.{u} ℤ) :
    (integralSingularChainFunctor.obj X).d (n + 1) n (simplexChain X (n + 1) σ r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain X n (simplexFace X n i σ) r := by
  have h : simplexChain X (n + 1) σ ≫ (integralSingularChainFunctor.obj X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain X n (simplexFace X n i σ) := by
    have hd : (integralSingularChainFunctor.obj X).d (n + 1) n =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          Sigma.map' (simplexFace X n i) fun _ => 𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ)) :=
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ _
    rw [hd, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul]
    exact congrArg _ ((Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _))
  refine (ConcreteCategory.congr_hom h r).trans ?_
  have hs : ∀ t : Finset (Fin (n + 2)),
      (∑ i ∈ t, (-1 : ℤ) ^ (i : ℕ) • simplexChain X n (simplexFace X n i σ)) r =
        ∑ i ∈ t, (-1 : ℤ) ^ (i : ℕ) • simplexChain X n (simplexFace X n i σ) r := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => rfl
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg _ ih
  exact hs Finset.univ

variable {X X' : TopCat.{u}} {Y Y' : TopCat.{v}}

def simplicesCongr (e : X ≃ₜ Y) (n : ℕ) : Simplices X n ≃ Simplices Y n :=
  (TopCat.toSSetObjEquiv X (op ⦋n⦌)).trans
    (((Homeomorph.refl _).continuousMapCongr e).trans (TopCat.toSSetObjEquiv Y (op ⦋n⦌)).symm)

theorem simplicesCongr_face (e : X ≃ₜ Y) (n : ℕ) (i : Fin (n + 2)) (σ : Simplices X (n + 1)) :
    simplicesCongr e n (simplexFace X n i σ) =
      simplexFace Y n i (simplicesCongr e (n + 1) σ) :=
  rfl

theorem simplicesCongr_natural (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (σ : Simplices X n) :
    simplicesCongr e' n (simplicesMap f n σ) = simplicesMap g n (simplicesCongr e n σ) := by
  apply (TopCat.toSSetObjEquiv Y' (op ⦋n⦌)).injective
  refine ContinuousMap.ext fun t => ?_
  exact h _

def chainsCongrEquiv (e : X ≃ₜ Y) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ≃ₗ[ℤ] (integralSingularChainFunctor.obj Y).X n :=
  (chainsEquiv X n).trans
    ((Finsupp.domLCongr (simplicesCongr e n)).trans (chainsEquiv Y n).symm)

theorem chainsCongrEquiv_simplexChain (e : X ≃ₜ Y) (n : ℕ) (σ : Simplices X n) (m : ℤ) :
    chainsCongrEquiv e n (simplexChain X n σ (ULift.up m)) =
      simplexChain Y n (simplicesCongr e n σ) (ULift.up m) := by
  change (chainsEquiv Y n).symm (Finsupp.domLCongr (simplicesCongr e n)
    (chainsEquiv X n (simplexChain X n σ (ULift.up m)))) = _
  rw [chainsEquiv_simplexChain, Finsupp.domLCongr_single, LinearEquiv.symm_apply_eq,
    chainsEquiv_simplexChain]

def singularTransfer (e : X ≃ₜ Y) :
    ChainTransfer (integralSingularChainFunctor.obj X) (integralSingularChainFunctor.obj Y) where
  equiv := chainsCongrEquiv e
  comm i j x := by
    by_cases h : j + 1 = i
    · subst h
      induction x using chains_induction with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single σ r =>
        obtain ⟨m⟩ := r
        rw [chains_d_simplexChain, chainsCongrEquiv_simplexChain, chains_d_simplexChain, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, chainsCongrEquiv_simplexChain, simplicesCongr_face]
    · rw [(integralSingularChainFunctor.obj X).shape i j h,
        (integralSingularChainFunctor.obj Y).shape i j h]
      simp

theorem singularTransfer_natural (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (x : (integralSingularChainFunctor.obj X).X n) :
    (singularTransfer e').equiv n ((integralSingularChainFunctor.map f).f n x) =
      (integralSingularChainFunctor.map g).f n ((singularTransfer e).equiv n x) := by
  change chainsCongrEquiv e' n _ = _
  induction x using chains_induction with
  | zero => simp [singularTransfer]
  | add a b ha hb => simp only [map_add, ha, hb, singularTransfer]
  | single σ r =>
    obtain ⟨m⟩ := r
    change _ = (integralSingularChainFunctor.map g).f n
      (chainsCongrEquiv e n (simplexChain X n σ (ULift.up m)))
    rw [chains_map_simplexChain, chainsCongrEquiv_simplexChain, chainsCongrEquiv_simplexChain,
      chains_map_simplexChain, simplicesCongr_natural e e' f g h]

def integralHomologyCongr (e : X ≃ₜ Y) (n : ℕ) :
    integralHomology X n ≃+ integralHomology Y n :=
  (singularTransfer e).homology n

theorem integralHomologyCongr_natural (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (a : integralHomology X n) :
    integralHomologyCongr e' n (integralHomologyMap f n a) =
      integralHomologyMap g n (integralHomologyCongr e n a) :=
  (singularTransfer e).homology_natural (singularTransfer e') _ _
    (singularTransfer_natural e e' f g h) n a

def puncturedCongr (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) :
    TopCat.of ({x}ᶜ : Set X) ≃ₜ TopCat.of ({y}ᶜ : Set Y) :=
  e.subtype fun z => by
    subst h
    exact e.injective.ne_iff.symm

theorem exists_localTransfer (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) :
    ∃ χ : ChainTransfer (localIntegralChainComplex X x) (localIntegralChainComplex Y y),
      ∀ i a, χ.equiv i ((cokernel.π (integralSingularChainFunctor.map
          (puncturedSpaceInclusion X x))).f i a) =
        (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y))).f i
          ((singularTransfer e).equiv i a) :=
  exists_cokernelTransfer _ _ (singularTransfer (puncturedCongr e x y h)) (singularTransfer e)
    (singularTransfer_natural (puncturedCongr e x y h) e _ _ fun _ => rfl)

def localTransfer (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) :
    ChainTransfer (localIntegralChainComplex X x) (localIntegralChainComplex Y y) :=
  (exists_localTransfer e x y h).choose

def localHomologyCongr (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) (n : ℕ) :
    localIntegralHomology X x n ≃+ localIntegralHomology Y y n :=
  (localTransfer e x y h).homology n

theorem localHomologyCongr_toLocal (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) (n : ℕ)
    (a : integralHomology X n) :
    localHomologyCongr e x y h n (localIntegralHomologyMap X x n a) =
      localIntegralHomologyMap Y y n (integralHomologyCongr e n a) :=
  (singularTransfer e).homology_natural (localTransfer e x y h) _ _
    (exists_localTransfer e x y h).choose_spec n a

end Singular

end Novikov.HomotopySphere
