module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.ULift

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical TensorProduct

namespace Novikov.Banach

private theorem shortComplex_homology_scalar_zero_of_cycle {R : Type*} [Ring R] (S : ShortComplex (ModuleCat R)) (c : ℤ)
    (h : ∀ z : S.X₂, S.g z=0 → ∃ w : S.X₁, S.f w=c • z) (x : S.homology) : c • x=0 := by
  have hs : Function.Surjective S.homologyπ := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨y,hy⟩ := hs x
  let y₀ := S.moduleCatCyclesIso.hom y
  obtain ⟨w,hw⟩ := h y₀.val y₀.property
  have hc : c • y=S.toCycles w := by
    apply (ModuleCat.mono_iff_injective S.moduleCatCyclesIso.hom).mp inferInstance
    rw [map_zsmul]
    change c • y₀=(S.toCycles ≫ S.moduleCatCyclesIso.hom) w
    rw [S.toCycles_moduleCatCyclesIso_hom]
    exact Subtype.ext hw.symm
  rw [← hy,← map_zsmul,hc]
  exact congrArg (fun k : S.X₁ ⟶ S.homology => k w) S.toCycles_comp_homologyπ

private theorem shortComplex_homology_scalar_zero {R : Type*} [Ring R] (M : ModuleCat R) (f g : M ⟶ M)
    (hzero : f ≫ g=0) (a b c : ℤ) (h : a • f+b • g=c • 𝟙 M)
    (x : (ShortComplex.mk f g hzero).homology) : c • x=0 := by
  apply shortComplex_homology_scalar_zero_of_cycle _ c _ x
  intro z hz
  refine ⟨a • z,?_⟩
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z
  change a • f z+b • g z=c • z at he
  have hz' : b • g z=0 := (congrArg (b • ·) hz).trans (zsmul_zero b)
  rw [hz',add_zero] at he
  exact (map_zsmul f.hom a (z : M)).trans he

abbrev TateGroupOfOrderTwo := Multiplicative (ZMod 2)

def generator : TateGroupOfOrderTwo := Multiplicative.ofAdd (1 : ZMod 2)

private theorem generator_ne_one : generator ≠ (1 : TateGroupOfOrderTwo) := by decide

private theorem univ_tateGroupOfOrderTwo : (Finset.univ : Finset TateGroupOfOrderTwo)={1,generator} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x _
    rw [Finset.mem_insert,Finset.mem_singleton]
    change Fin 2 at x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [Ne.symm generator_ne_one]

open Rep Rep.FiniteCyclicGroup

universe u

section TateGeneral

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]

omit [CommRing R] in
private theorem generator_spans_of_univ (g : G) (hG : (Finset.univ : Finset G)={1,g})
    (a : G) : a ∈ Subgroup.zpowers g := by
  have ha : a ∈ (Finset.univ : Finset G) := Finset.mem_univ _
  rw [hG,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

private theorem generator_inv_of_univ (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) :
    g⁻¹=g := by
  have ha : g⁻¹ ∈ (Finset.univ : Finset G) := Finset.mem_univ _
  rw [hG,Finset.mem_insert,Finset.mem_singleton] at ha
  exact ha.resolve_left (fun h => hg (inv_eq_one.mp h))

private theorem norm_sub_generator_difference (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) :
    ModuleCat.ofHom M.norm.asHom.hom.toLinearMap -
      ModuleCat.ofHom (applyAsHom M g - 𝟙 M).hom.toLinearMap =
        (2:ℤ) • 𝟙 (ModuleCat.of R M.V) := by
  ext x
  simp [Rep.norm, Representation.norm, hG, Ne.symm hg, applyAsHom,
    sub_hom]
  abel

private theorem normHomCompSub_two (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G)
    (x : (normHomCompSub M g).homology) : (2:ℤ) • x=0 := by
  exact shortComplex_homology_scalar_zero _ _ _ (normHomCompSub M g).zero
    1 (-1) 2 (by simpa [sub_eq_add_neg] using norm_sub_generator_difference g hG hg M) x

private theorem subCompNormHom_two (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G)
    (x : (subCompNormHom M g).homology) : (2:ℤ) • x=0 := by
  have h : (-1 : ℤ) • (subCompNormHom M g).f+(1:ℤ) • (subCompNormHom M g).g =
      (2:ℤ) • 𝟙 (ModuleCat.of R M.V) := by
    rw [neg_one_zsmul,one_zsmul,add_comm,← sub_eq_add_neg]
    exact norm_sub_generator_difference g hG hg M
  exact shortComplex_homology_scalar_zero _ _ _ (subCompNormHom M g).zero (-1) 1 2 h x

theorem tateCohomology_positive_two_torsion_of_univ (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) (n : ℕ) [NeZero n]
    (x : (tateCohomologyFunctor (R:=R) (G:=G) n).obj M) :
    (2:ℤ) • x=0 := by
  let e := (TateCohomology.isoGroupCohomology (R:=R) (G:=G) n).app M
  have he : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply he
  rw [map_zsmul,map_zero]
  rcases Nat.even_or_odd n with hn|hn
  · let e' := groupCohomologyIsoEven M g (generator_spans_of_univ g hG) n hn
    have he' : Function.Injective e'.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    apply he'
    let y : groupCohomology M n := e.hom x
    change e'.hom.hom ((2:ℤ) • y)=e'.hom.hom 0
    rw [map_zsmul,map_zero]
    exact normHomCompSub_two g hG hg M _
  · let e' := groupCohomologyIsoOdd M g (generator_spans_of_univ g hG) n hn
    have he' : Function.Injective e'.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    apply he'
    let y : groupCohomology M n := e.hom x
    change e'.hom.hom ((2:ℤ) • y)=e'.hom.hom 0
    rw [map_zsmul,map_zero]
    exact subCompNormHom_two g hG hg M _

theorem tateCohomology_lower_two_torsion_of_univ (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) (n : ℕ) [NeZero n]
    (x : (tateCohomologyFunctor (R:=R) (G:=G) (-(n+1))).obj M) :
    (2:ℤ) • x=0 := by
  let e := (TateCohomology.isoGroupHomology (R:=R) (G:=G) (-(n+1)) n rfl).app M
  have he : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply he
  rw [map_zsmul,map_zero]
  rcases Nat.even_or_odd n with hn|hn
  · let e' := groupHomologyIsoEven M g (generator_spans_of_univ g hG) n hn
    have he' : Function.Injective e'.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    apply he'
    let y : groupHomology M n := e.hom x
    change e'.hom.hom ((2:ℤ) • y)=e'.hom.hom 0
    rw [map_zsmul,map_zero]
    exact subCompNormHom_two g hG hg M _
  · let e' := groupHomologyIsoOdd M g (generator_spans_of_univ g hG) n hn
    have he' : Function.Injective e'.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    apply he'
    let y : groupHomology M n := e.hom x
    change e'.hom.hom ((2:ℤ) • y)=e'.hom.hom 0
    rw [map_zsmul,map_zero]
    exact normHomCompSub_two g hG hg M _

open groupCohomology groupHomology

private theorem norm_on_generator (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) (x : M) :
    M.ρ.norm x=x+M.ρ g x := by
  simp [Representation.norm, hG, Ne.symm hg]

private theorem tateNorm_coordinates (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) (x : M) :
    (cochainsIso₀ M).hom (M.tateNorm ((chainsIso₀ M).inv x))=x+M.ρ g x := by
  unfold Rep.tateNorm
  simp [norm_on_generator g hG hg]

private theorem tateCohomology_zero_two_torsion (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G)
    (x : tateCohomology M 0) : (2:ℤ) • x=0 := by
  let S := (tateComplex M).sc' (-1) 0 1
  let e : tateCohomology M 0 ≅ S.homology :=
    (tateComplex M).homologyIsoSc' (-1) 0 1 (by simp) (by simp)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zsmul,map_zero]
  apply shortComplex_homology_scalar_zero_of_cycle S 2 _ (e.hom x)
  intro z hz
  let a : M := (cochainsIso₀ M).hom z
  have hzero : d₀₁ M a=0 := by
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (comp_d₀₁_eq M)) z
    change d₀₁ M a=(cochainsIso₁ M).hom ((inhomogeneousCochains M).d 0 1 z) at h
    change (inhomogeneousCochains M).d 0 1 z=0 at hz
    rwa [hz,map_zero] at h
  have ha : M.ρ g a=a := by
    have h := congrFun hzero g
    change M.ρ g a-a=0 at h
    exact sub_eq_zero.mp h
  refine ⟨(chainsIso₀ M).inv a,?_⟩
  apply (ModuleCat.mono_iff_injective (cochainsIso₀ M).hom).mp inferInstance
  change (cochainsIso₀ M).hom (M.tateNorm ((chainsIso₀ M).inv a))=
    (cochainsIso₀ M).hom ((2:ℤ) • z)
  rw [tateNorm_coordinates g hG hg,ha,← two_zsmul]
  exact (map_zsmul (cochainsIso₀ M).hom.hom 2 (z : (inhomogeneousCochains M).X 0)).symm

private theorem tateCohomology_neg_one_two_torsion (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G)
    (x : tateCohomology M (-1)) : (2:ℤ) • x=0 := by
  let S := ShortComplex.mk ((inhomogeneousChains M).d 1 0) M.tateNorm (Rep.d_comp_tateNorm M)
  let e : tateCohomology M (-1) ≅ S.homology :=
    (tateComplex M).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zsmul,map_zero]
  apply shortComplex_homology_scalar_zero_of_cycle S 2 _ (e.hom x)
  intro z hz
  let a : M := (chainsIso₀ M).hom z
  have hz' : M.tateNorm ((chainsIso₀ M).inv a)=0 := by simpa [S,a] using hz
  have hzero : a+M.ρ g a=0 := by
    rw [← tateNorm_coordinates g hG hg,hz',map_zero]
  have ha : M.ρ g a=-a := eq_neg_of_add_eq_zero_right hzero
  let b := Finsupp.single g (-a)
  refine ⟨(chainsIso₁ M).inv b,?_⟩
  apply (ModuleCat.mono_iff_injective (chainsIso₀ M).hom).mp inferInstance
  have h := congrArg (fun k : (inhomogeneousChains M).X 1 ⟶ ModuleCat.of R M.V =>
    k ((chainsIso₁ M).inv b)) (comp_d₁₀_eq M)
  change d₁₀ M ((chainsIso₁ M).hom ((chainsIso₁ M).inv b))=
    (chainsIso₀ M).hom ((inhomogeneousChains M).d 1 0 ((chainsIso₁ M).inv b)) at h
  change (chainsIso₀ M).hom ((inhomogeneousChains M).d 1 0 ((chainsIso₁ M).inv b))=
    (chainsIso₀ M).hom ((2:ℤ) • z)
  rw [← h,map_zsmul]
  change d₁₀ M ((chainsIso₁ M).hom ((chainsIso₁ M).inv b))=(2:ℤ) • a
  have hb : (chainsIso₁ M).hom ((chainsIso₁ M).inv b)=b := by simp
  rw [hb]
  change d₁₀ M (Finsupp.single g (-a))=(2:ℤ) • a
  rw [d₁₀_single,generator_inv_of_univ g hG hg,map_neg,ha,neg_neg,sub_neg_eq_add,two_zsmul]

theorem tateCohomology_two_torsion_of_univ (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) (n : ℤ)
    (x : tateCohomology M n) : (2:ℤ) • x=0 := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact tateCohomology_zero_two_torsion g hG hg M x
    | succ n => exact tateCohomology_positive_two_torsion_of_univ g hG hg M n.succ x
  | negSucc n =>
    cases n with
    | zero => exact tateCohomology_neg_one_two_torsion g hG hg M x
    | succ n => exact tateCohomology_lower_two_torsion_of_univ g hG hg M n.succ x

end TateGeneral

theorem tateCohomology_positive_two_torsion (M : Rep.{0} ℤ TateGroupOfOrderTwo) (n : ℕ) [NeZero n]
    (x : (tateCohomologyFunctor (R:=ℤ) (G:=TateGroupOfOrderTwo) n).obj M) : (2:ℤ) • x=0 :=
  tateCohomology_positive_two_torsion_of_univ generator univ_tateGroupOfOrderTwo generator_ne_one M n x

theorem tateCohomology_lower_two_torsion (M : Rep.{0} ℤ TateGroupOfOrderTwo) (n : ℕ) [NeZero n]
    (x : (tateCohomologyFunctor (R:=ℤ) (G:=TateGroupOfOrderTwo) (-(n+1))).obj M) : (2:ℤ) • x=0 :=
  tateCohomology_lower_two_torsion_of_univ generator univ_tateGroupOfOrderTwo generator_ne_one M n x

theorem tateCohomology_two_torsion (M : Rep.{0} ℤ TateGroupOfOrderTwo) (n : ℤ)
    (x : tateCohomology M n) : (2:ℤ) • x=0 :=
  tateCohomology_two_torsion_of_univ generator univ_tateGroupOfOrderTwo generator_ne_one M n x

theorem rationalTateCohomology_subsingleton_of_univ {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    [DecidableEq G] (g : G) (hG : (Finset.univ : Finset G)={1,g}) (hg : g≠1) (M : Rep.{u} R G) (n : ℤ) :
    Subsingleton (ℚ ⊗[ℤ] tateCohomology M n) := by
  have hz (z : ℚ ⊗[ℤ] tateCohomology M n) : z=0 := by
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      have hq : q=(2:ℤ) • (q/2) := by rw [two_zsmul]; ring
      calc
        q ⊗ₜ[ℤ] x = ((2:ℤ) • (q/2)) ⊗ₜ[ℤ] x := congrArg (fun s : ℚ => s ⊗ₜ[ℤ] x) hq
        _ = (q/2) ⊗ₜ[ℤ] ((2:ℤ) • x) := by
          simp only [two_zsmul,TensorProduct.add_tmul,TensorProduct.tmul_add]
        _ = 0 := by rw [tateCohomology_two_torsion_of_univ g hG hg,TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx,hy,add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem rationalTateCohomology_subsingleton (M : Rep.{0} ℤ TateGroupOfOrderTwo) (n : ℤ) :
    Subsingleton (ℚ ⊗[ℤ] tateCohomology M n) := by
  have hz (z : ℚ ⊗[ℤ] tateCohomology M n) : z=0 := by
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      have hq : q=(2:ℤ) • (q/2) := by rw [two_zsmul]; ring
      calc
        q ⊗ₜ[ℤ] x = ((2:ℤ) • (q/2)) ⊗ₜ[ℤ] x := congrArg (fun s : ℚ => s ⊗ₜ[ℤ] x) hq
        _ = (q/2) ⊗ₜ[ℤ] ((2:ℤ) • x) := by
          simp only [two_zsmul,TensorProduct.add_tmul,TensorProduct.tmul_add]
        _ = 0 := by rw [tateCohomology_two_torsion,TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx,hy,add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

def liftedGenerator : ULift.{u} TateGroupOfOrderTwo := ULift.up generator

theorem liftedGenerator_ne_one : liftedGenerator.{u}≠1 := fun h => generator_ne_one (congrArg ULift.down h)

theorem liftedGenerator_sq : liftedGenerator.{u}*liftedGenerator=1 := by
  apply ULift.ext
  change generator*generator=1
  decide

theorem liftedTateGroup_cases (g : ULift.{u} TateGroupOfOrderTwo) : g=1 ∨ g=liftedGenerator := by
  have h := Finset.mem_univ g.down
  rw [univ_tateGroupOfOrderTwo,Finset.mem_insert,Finset.mem_singleton] at h
  exact h.imp (congrArg ULift.up) (congrArg ULift.up)

theorem univ_liftedTateGroupOfOrderTwo : (Finset.univ : Finset (ULift.{u} TateGroupOfOrderTwo))={1,liftedGenerator} := by
  ext g
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact liftedTateGroup_cases g

def involutionLinearMap {A : Type u} [AddCommGroup A] (d : A →+ A) : A →ₗ[ULift.{u} ℤ] A where
  toFun := d
  map_add' := map_add d
  map_smul' r a := d.map_zsmul r.down a

theorem involutionLinearMap_sq {A : Type u} [AddCommGroup A] (d : A →+ A)
    (hd : Function.LeftInverse d d) : involutionLinearMap d*involutionLinearMap d=1 := by
  apply LinearMap.ext
  exact hd

def involutionRepresentation {A : Type u} [AddCommGroup A] (d : A →+ A) (hd : Function.LeftInverse d d) :
    Rep.{u} (ULift.{u} ℤ) (ULift.{u} TateGroupOfOrderTwo) :=
  Rep.of {
    toFun := fun g => if g=1 then 1 else involutionLinearMap d
    map_one' := ite_eq_left rfl
    map_mul' x y := by
      rcases liftedTateGroup_cases x with rfl|rfl <;> rcases liftedTateGroup_cases y with rfl|rfl <;>
      simp only [one_mul,mul_one,liftedGenerator_ne_one,ite_true,ite_false,liftedGenerator_sq,
        involutionLinearMap_sq d hd] }

theorem rationalInvolutionTateCohomology_subsingleton {A : Type u} [AddCommGroup A] (d : A →+ A)
    (hd : Function.LeftInverse d d) (n : ℤ) :
    Subsingleton (ℚ ⊗[ℤ] tateCohomology (involutionRepresentation d hd) n) :=
  rationalTateCohomology_subsingleton_of_univ liftedGenerator univ_liftedTateGroupOfOrderTwo
    liftedGenerator_ne_one (involutionRepresentation d hd) n

end Novikov.Banach
