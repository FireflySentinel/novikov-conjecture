module

public import Novikov.FiberTransfer

@[expose] public section

noncomputable section

open Set Function Matrix Module Metric
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov

def rationalChains (X : Type) [TopologicalSpace X] (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℚ X n :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)

theorem rationalChains_generator {X : Type} [TopologicalSpace X] {n : ℕ} (σ₀ : SingularSimplex X n) :
    rationalChains X n (Chains.generator σ₀) = Chains.generator σ₀ := by
  change Finsupp.mapRange (Algebra.linearMap ℤ ℚ) (map_zero _) (Finsupp.single σ₀ 1) = Finsupp.single σ₀ 1
  rw [Finsupp.mapRange_single,Algebra.linearMap_apply,map_one]

theorem rationalChains_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y))
    (n : ℕ) (c : Chains ℤ X n) :
    rationalChains Y n (Chains.push ℤ g n c) = Chains.push ℚ g n (rationalChains X n c) := by
  refine DFunLike.congr_fun (show (rationalChains Y n).comp (Chains.push ℤ g n) =
    ((Chains.push ℚ g n).restrictScalars ℤ).comp (rationalChains X n) from
      Chains.hom_ext fun σ₀ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    Chains.push_generator,rationalChains_generator,rationalChains_generator,Chains.push_generator]

theorem rationalChains_boundary {X : Type} [TopologicalSpace X] (n : ℕ) (c : Chains ℤ X (n+1)) :
    rationalChains X n (Chains.boundary ℤ n c) =
      Chains.boundary ℚ n (rationalChains X (n+1) c) := by
  refine DFunLike.congr_fun (show (rationalChains X n).comp (Chains.boundary ℤ n) =
    ((Chains.boundary ℚ n).restrictScalars ℤ).comp (rationalChains X (n+1)) from
      Chains.hom_ext fun σ₀ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    rationalChains_generator,Chains.boundary_generator,Chains.boundary_generator,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,rationalChains_generator,← Int.cast_smul_eq_zsmul ℚ]
  push_cast
  rfl

theorem rationalChains_supported {X : Type} [TopologicalSpace X] {n : ℕ} (A : Set X)
    (c : Chains ℤ X n) (hc : c ∈ Chains.supportedIn ℤ A n) :
    rationalChains X n c ∈ Chains.supportedIn ℚ A n := by
  refine (Chains.supported_le (R := ℤ) (S := Chains.simplicesIn A n)
    (M := ((Chains.supportedIn ℚ A n).restrictScalars ℤ).comap (rationalChains X n))
    fun σ₀ hσ => ?_) hc
  rw [Submodule.mem_comap,rationalChains_generator]
  exact Chains.generator_mem_supported hσ

theorem exists_rationalChains_eq_smul {X : Type} [TopologicalSpace X] {n : ℕ} (c : Chains ℚ X n) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ z : Chains ℤ X n, rationalChains X n z = (N : ℚ) • c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1,one_ne_zero,0,by rw [map_zero]; exact (smul_zero _).symm⟩
  | add a b ha hb =>
    obtain ⟨N,hN,x,hx⟩ := ha
    obtain ⟨M,hM,y,hy⟩ := hb
    refine ⟨N*M,mul_ne_zero hN hM,(M : ℤ) • x + (N : ℤ) • y,?_⟩
    rw [map_add,map_zsmul,map_zsmul,hx,hy,← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ (N : ℤ),smul_smul,smul_smul]
    change _ = ((N*M : ℕ) : ℚ) • (a + b : Chains ℚ X n)
    rw [smul_add]
    push_cast
    rw [mul_comm (M : ℚ)]
  | single σ₀ a =>
    refine ⟨a.den,a.den_nz,Finsupp.single σ₀ a.num,?_⟩
    change Finsupp.mapRange (Algebra.linearMap ℤ ℚ) (map_zero _) (Finsupp.single σ₀ a.num) =
      (a.den : ℚ) • Finsupp.single σ₀ a
    rw [Finsupp.mapRange_single,Finsupp.smul_single,Algebra.linearMap_apply,smul_eq_mul,
      mul_comm,Rat.mul_den_eq_num]
    rfl

theorem mem_supportedIn_of_rationalChains {X : Type} [TopologicalSpace X] {n : ℕ} (A : Set X)
    (c : Chains ℤ X n) (hc : rationalChains X n c ∈ Chains.supportedIn ℚ A n) :
    c ∈ Chains.supportedIn ℤ A n := by
  refine (Finsupp.mem_supported ℤ _).mpr fun σ₀ hσ => ?_
  refine (Finsupp.mem_supported ℚ _).mp hc ?_
  have e : (rationalChains X n c).support = c.support :=
    Finsupp.support_mapRange_of_injective (map_zero _) c (algebraMap ℤ ℚ).injective_int
  exact e ▸ hσ

structure FiberClass (r : ℕ) where
  chain : Chains ℤ (UnitDisk (r+2)) (r+2)
  boundary_mem : Chains.boundary ℤ (r+1) chain ∈
    Chains.supportedIn ℤ (UnitDisk.punctured (r+2)) (r+1)
  eval : Chains ℚ (UnitDisk (r+2)) (r+2) →ₗ[ℚ] ℚ
  eval_punctured : ∀ c ∈ Chains.supportedIn ℚ (UnitDisk.punctured (r+2)) (r+2), eval c = 0
  eval_boundary : ∀ c, eval (Chains.boundary ℚ (r+2) c) = 0
  eval_chain : eval (rationalChains _ _ chain) = 1

theorem contractible_unitDisk (k : ℕ) : ContractibleSpace (UnitDisk k) := by
  have h : Convex ℝ {c : EuclideanSpace ℝ (Fin k) | ‖c‖ < 1} := by
    have e : {c : EuclideanSpace ℝ (Fin k) | ‖c‖ < 1} = ball 0 1 := by
      ext c
      exact mem_ball_zero_iff.symm
    rw [e]
    exact convex_ball _ _
  exact h.contractibleSpace ⟨0,show ‖(0 : EuclideanSpace ℝ (Fin k))‖ < 1 by simp⟩

theorem nonempty_fiberClass (r : ℕ) : Nonempty (FiberClass r) := by
  have := contractible_unitDisk (r+2)
  let e := (oaiHomologyHomotopyEquiv ℚ (puncturedDiskHomeomorph (r+2)).toHomotopyEquiv
    (r+1)).trans (oaiPuncturedEuclideanTopEquiv ℚ r)
  obtain ⟨β,hβ,hc⟩ := (singularComplex ℚ (UnitDisk.punctured (r+2))).exists_representative (r+1)
    (e.symm 1)
  have hne : β ∉ (singularComplex ℚ (UnitDisk.punctured (r+2))).boundaries (r+1) := by
    intro h
    have h0 := (Complex.cycleClass_eq_zero_iff _ hβ).mpr h
    rw [hc] at h0
    have h1 := congrArg e h0
    rw [e.apply_symm_apply,map_zero] at h1
    exact one_ne_zero h1
  have hβ0 : Chains.boundary ℚ r β = 0 := (Complex.mem_cycles_succ ..).mp hβ
  obtain ⟨γ,hγ⟩ := exists_boundary_of_subsingleton (n := r)
    (Chains.subsingleton_of_contractible ℚ (X := UnitDisk (r+2)) r)
    (Chains.push ℚ (Chains.inclusion (UnitDisk.punctured (r+2))) (r+1) β)
    ((Chains.push_boundary ℚ (Chains.inclusion (UnitDisk.punctured (r+2))) r β).symm.trans
      (by rw [hβ0,map_zero]))
  have hmem : Chains.boundary ℚ (r+1) γ ∈
      Chains.supportedIn ℚ (UnitDisk.punctured (r+2)) (r+1) := by
    rw [hγ]
    exact Chains.push_supportedIn ℚ _ (A := univ) (fun p _ => p.2) _ (Chains.mem_supportedIn_univ β)
  let p : Submodule ℚ (Chains ℚ (UnitDisk (r+2)) (r+2)) :=
    Chains.supportedIn ℚ (UnitDisk.punctured (r+2)) (r+2) ⊔
      LinearMap.range (Chains.boundary ℚ (r+2))
  have hp : γ ∉ p := by
    intro h
    obtain ⟨c,hc,d,⟨w,hw⟩,hcd⟩ := Submodule.mem_sup.mp h
    obtain ⟨c',hc'⟩ := exists_punctured_lift _ c hc
    refine hne ?_
    have h1 : Chains.boundary ℚ (r+1) c' = β := by
      refine Chains.injective_push ℚ (Chains.inclusion (UnitDisk.punctured (r+2)))
        Subtype.val_injective (r+1) ?_
      rw [Chains.push_boundary,hc',← hγ,← hcd,← hw,map_add,boundary_square,add_zero]
    exact ⟨c',h1⟩
  obtain ⟨f,hf,hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  have h0 (c : Chains ℚ (UnitDisk (r+2)) (r+2)) (hc : c ∈ p) : f c = 0 := by
    have h : f c ∈ p.map f := Submodule.mem_map_of_mem hc
    rwa [hfp,Submodule.mem_bot] at h
  obtain ⟨N,hN,z,hz⟩ := exists_rationalChains_eq_smul γ
  have hfz : f (rationalChains _ _ z) ≠ 0 := by
    rw [hz,map_smul,smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN) hf
  refine ⟨⟨z,?_,(f (rationalChains _ _ z))⁻¹ • f,fun c hc => ?_,fun c => ?_,?_⟩⟩
  · refine mem_supportedIn_of_rationalChains _ _ ?_
    rw [rationalChains_boundary,hz,map_smul]
    exact Submodule.smul_mem _ _ hmem
  · rw [LinearMap.smul_apply,h0 c (Submodule.mem_sup_left hc),smul_zero]
  · rw [LinearMap.smul_apply,h0 _ (Submodule.mem_sup_right ⟨c,rfl⟩),smul_zero]
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hfz]

def fiberContraction (m : ℕ) : Chains.Contraction (vertex (0 : Fin (m+1))) :=
  Chains.linearContraction (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (m+1))) _

namespace FiberClass

variable {r : ℕ} (F : FiberClass r)

def cycle : Chains ℚ (UnitDisk (r+2)) (r+2) := rationalChains _ _ F.chain

theorem cycle_boundary_mem : Chains.boundary ℚ (r+1) F.cycle ∈
    Chains.supportedIn ℚ (UnitDisk.punctured (r+2)) (r+1) := by
  rw [cycle,← rationalChains_boundary]
  exact rationalChains_supported _ _ F.boundary_mem

theorem eval_cycle : F.eval F.cycle = 1 := F.eval_chain

def fiber (q n : ℕ) (τ : C(Simplex n, OrientedPlane q (r+2))) :
    Chains ℚ (PlaneDisk τ) (r+2+n) :=
  rationalChains _ _ (fiberChains F.chain n τ)

theorem rationalChains_transferAt {q n : ℕ} {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (c : Chains ℤ B n) :
    rationalChains _ _ (transferAt n (fiberChains F.chain n) P c) =
      transferAt n (F.fiber q n) P (rationalChains B n c) := by
  refine DFunLike.congr_fun (show (rationalChains _ _).comp
    (transferAt n (fiberChains F.chain n) P) =
    ((transferAt n (F.fiber q n) P).restrictScalars ℤ).comp (rationalChains B n) from
      Chains.hom_ext fun σ₀ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    transferAt_generator,rationalChains_generator,transferAt_generator,rationalChains_push]
  rfl

theorem transfer_boundary {q n : ℕ} {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (c : Chains ℚ B (n+1)) :
    Chains.boundary ℚ (r+2+n) (transferAt (n+1) (F.fiber q (n+1)) P c) -
      transferAt n (F.fiber q n) P (Chains.boundary ℚ n c) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n) := by
  have key : (⊤ : Submodule ℚ (Chains ℚ B (n+1))) ≤
      (Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n)).comap
        ((Chains.boundary ℚ (r+2+n)).comp (transferAt (n+1) (F.fiber q (n+1)) P) -
          (transferAt n (F.fiber q n) P).comp (Chains.boundary ℚ n)) := by
    have htop : (⊤ : Submodule ℚ (Chains ℚ B (n+1))) =
        Chains.supported ℚ (univ : Set (SingularSimplex B (n+1))) := (Finsupp.supported_univ ..).symm
    rw [htop]
    refine Chains.supported_le fun σ₀ _ => ?_
    have h := rationalChains_supported _ _ (transfer_boundary_of_fiber
      (fiberBoundary (q := q) F.boundary_mem n) P (Chains.generator σ₀))
    rw [map_sub,rationalChains_boundary] at h
    erw [F.rationalChains_transferAt P (Chains.generator σ₀),F.rationalChains_transferAt] at h
    rw [rationalChains_boundary,rationalChains_generator] at h
    exact h
  exact key (Submodule.mem_top (x := c))

def localEval : ∀ n : ℕ, SingularSimplex (UnitDisk (r+2)) (r+2+n) → Chains ℚ (Simplex (r+2+n)) n
  | 0, ρ => F.eval (Chains.generator ρ) • Chains.generator (ContinuousMap.const _ (vertex 0))
  | n+1, ρ => Chains.cone ℚ (fiberContraction (r+2+(n+1))) n
      (∑ i : Fin (r+2+n+2), (-1 : ℚ)^i.val •
        Chains.push ℚ (facet i : C(Simplex (r+2+n), Simplex (r+2+n+1))) n
          (localEval n (ρ.comp (facet i))))

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']

def slant (n : ℕ) : Chains ℚ (B × UnitDisk (r+2)) (r+2+n) →ₗ[ℚ] Chains ℚ B n :=
  Chains.linearExtend fun τ => Chains.push ℚ (ContinuousMap.fst.comp τ) n
    (F.localEval n (ContinuousMap.snd.comp τ))

theorem slant_generator (n : ℕ) (τ : SingularSimplex (B × UnitDisk (r+2)) (r+2+n)) :
    F.slant n (Chains.generator τ) = Chains.push ℚ (ContinuousMap.fst.comp τ) n
      (F.localEval n (ContinuousMap.snd.comp τ)) :=
  Chains.linearExtend_generator _ _

theorem slant_push (n : ℕ) (g : C(B', B)) (c : Chains ℚ (B' × UnitDisk (r+2)) (r+2+n)) :
    F.slant n (Chains.push ℚ (g.prodMap (.id _)) (r+2+n) c) =
      Chains.push ℚ g n (F.slant n c) := by
  refine DFunLike.congr_fun (show (F.slant n).comp (Chains.push ℚ (g.prodMap (.id _)) (r+2+n)) =
    (Chains.push ℚ g n).comp (F.slant n) from Chains.hom_ext fun τ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Chains.push_generator,slant_generator,
    slant_generator,OAI.Topology.SingularHomology.push_comp]
  rfl

theorem sum_eq_slant_boundary (n : ℕ) (ρ : SingularSimplex (UnitDisk (r+2)) (r+2+(n+1))) :
    (∑ i : Fin (r+2+n+2), (-1 : ℚ)^i.val •
      Chains.push ℚ (facet i : C(Simplex (r+2+n), Simplex (r+2+n+1))) n
        (F.localEval n (ρ.comp (facet i)))) =
      F.slant n (Chains.boundary ℚ (r+2+n)
        (Chains.generator ((ContinuousMap.id (Simplex (r+2+n+1))).prodMk ρ))) := by
  rw [Chains.boundary_generator,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,slant_generator]
  rfl

theorem augment_slant (c : Chains ℚ (B × UnitDisk (r+2)) (r+2+0)) :
    Chains.augment ℚ (F.slant 0 c) =
      F.eval (Chains.push ℚ (ContinuousMap.snd : C(B × UnitDisk (r+2), _)) (r+2) c) := by
  refine DFunLike.congr_fun (show (Chains.augment ℚ).comp (F.slant (B := B) 0) =
    F.eval.comp (Chains.push ℚ (ContinuousMap.snd : C(B × UnitDisk (r+2), _)) (r+2)) from
      Chains.hom_ext fun τ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,slant_generator,Chains.push_generator]
  change Chains.augment ℚ (Chains.push ℚ _ 0 (F.eval (Chains.generator _) •
    Chains.generator _)) = _
  rw [map_smul,map_smul,Chains.push_generator,Chains.augment_generator,smul_eq_mul,mul_one]

theorem slant_boundary (n : ℕ) (c : Chains ℚ (B × UnitDisk (r+2)) (r+2+(n+1))) :
    Chains.boundary ℚ n (F.slant (n+1) c) = F.slant n (Chains.boundary ℚ (r+2+n) c) := by
  induction n using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    refine DFunLike.congr_fun (show (Chains.boundary ℚ n).comp (F.slant (B := B) (n+1)) =
      (F.slant n).comp (Chains.boundary ℚ (r+2+n)) from Chains.hom_ext fun τ => ?_) c
    rw [LinearMap.comp_apply,LinearMap.comp_apply,slant_generator,← Chains.push_boundary]
    let ρ : SingularSimplex (UnitDisk (r+2)) (r+2+(n+1)) := ContinuousMap.snd.comp τ
    let g : C(Simplex (r+2+(n+1)), B) := ContinuousMap.fst.comp τ
    have hτ : Chains.generator (R := ℚ) τ = Chains.push ℚ (g.prodMap (.id _)) (r+2+(n+1))
        (Chains.generator ((ContinuousMap.id _).prodMk ρ)) := by
      rw [Chains.push_generator]
      rfl
    have e : F.slant n (Chains.boundary ℚ (r+2+n) (Chains.generator τ)) =
        Chains.push ℚ g n (F.slant n (Chains.boundary ℚ (r+2+n)
          (Chains.generator ((ContinuousMap.id (Simplex (r+2+n+1))).prodMk ρ)))) := by
      rw [← slant_push,Chains.push_boundary]
      exact congrArg (fun a => F.slant n (Chains.boundary ℚ (r+2+n) a)) hτ
    rw [e]
    change Chains.push ℚ g n (Chains.boundary ℚ n (F.localEval (n+1) ρ)) = _
    refine congrArg (Chains.push ℚ g n) ?_
    rw [localEval,sum_eq_slant_boundary]
    let y := F.slant n (Chains.boundary ℚ (r+2+n)
      (Chains.generator ((ContinuousMap.id (Simplex (r+2+n+1))).prodMk ρ)))
    change Chains.boundary ℚ n (Chains.cone ℚ (fiberContraction (r+2+(n+1))) n y) = y
    cases n with
    | zero =>
      have h : Chains.augment ℚ y = 0 := by
        rw [augment_slant,Chains.push_boundary,F.eval_boundary]
      rw [Chains.boundary_cone_zero,h,zero_smul,sub_zero]
    | succ m =>
      have h : Chains.boundary ℚ m y = 0 :=
        (ih m (by omega) _).trans ((congrArg (F.slant m) (boundary_square _)).trans
          (map_zero _))
      rw [Chains.boundary_cone_succ,h,map_zero,sub_zero]

theorem localEval_punctured (n : ℕ) (ρ : SingularSimplex (UnitDisk (r+2)) (r+2+n))
    (h : ∀ s, ρ s ∈ UnitDisk.punctured (r+2)) : F.localEval n ρ = 0 := by
  induction n with
  | zero =>
    change F.eval (Chains.generator ρ) • _ = 0
    rw [F.eval_punctured (Chains.generator ρ) (Chains.generator_mem_supported h),zero_smul]
  | succ n ih =>
    rw [localEval,Finset.sum_eq_zero,map_zero]
    intro i _
    rw [ih _ (fun s => h _),map_zero,smul_zero]

theorem slant_punctured (n : ℕ) (c : Chains ℚ (B × UnitDisk (r+2)) (r+2+n))
    (hc : c ∈ Chains.supportedIn ℚ {p | p.2 ∈ UnitDisk.punctured (r+2)} (r+2+n)) :
    F.slant n c = 0 := by
  refine (Chains.supported_le (R := ℚ)
    (S := Chains.simplicesIn {p : B × UnitDisk (r+2) | p.2 ∈ UnitDisk.punctured (r+2)} (r+2+n))
    (M := LinearMap.ker (F.slant (B := B) n)) fun τ hτ => ?_) hc
  rw [LinearMap.mem_ker,slant_generator,localEval_punctured F n _ (fun s => hτ s),map_zero]

theorem slant_supported (n : ℕ) (A : Set B) (c : Chains ℚ (B × UnitDisk (r+2)) (r+2+n))
    (hc : c ∈ Chains.supportedIn ℚ {p | p.1 ∈ A} (r+2+n)) :
    F.slant n c ∈ Chains.supportedIn ℚ A n := by
  refine (Chains.supported_le (R := ℚ)
    (S := Chains.simplicesIn {p : B × UnitDisk (r+2) | p.1 ∈ A} (r+2+n))
    (M := (Chains.supportedIn ℚ A n).comap (F.slant (B := B) n)) fun τ hτ => ?_) hc
  rw [Submodule.mem_comap,slant_generator]
  exact Chains.push_supportedIn ℚ _ (A := univ) (U := A) (fun s _ => hτ s) _
    (Chains.mem_supportedIn_univ _)

theorem eval_push_radial (h : EuclideanSpace ℝ (Fin (r+2)) →L[ℝ] EuclideanSpace ℝ (Fin (r+2)))
    (hd : 0 < h.det) (ψ : C(UnitDisk (r+2), UnitDisk (r+2))) (hψ : ∀ c, (ψ c).1 = frameRadial h c.1) :
    F.eval (Chains.push ℚ ψ (r+2) F.cycle) = 1 := by
  let H : Matrix (Fin (r+2)) (Fin (r+2)) ℝ := Matrix.toEuclideanLin.symm h.toLinearMap
  have hH : frameMap H = h := ContinuousLinearMap.ext fun c => by
    change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm h.toLinearMap) c = h c
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hdet : 0 < H.det := by
    have e : (frameMap H).toLinearMap = Matrix.toEuclideanLin H := rfl
    have h' : H.det = h.det := by
      rw [← hH]
      change H.det = LinearMap.det (frameMap H).toLinearMap
      rw [e,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    rwa [h']
  obtain ⟨g,hg⟩ := joinedIn_one_of_det_pos H hdet
  have hinj (a : I) : Injective (frameMap (g a)) := by
    have hu : IsUnit (g a) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hg a))
    obtain ⟨u,hu⟩ := hu
    have e : (↑u⁻¹ : Matrix (Fin (r+2)) (Fin (r+2)) ℝ) * g a = 1 := by
      rw [← hu]
      exact u.inv_mul
    intro x y hxy
    have h := congrArg (frameMap (↑u⁻¹ : Matrix (Fin (r+2)) (Fin (r+2)) ℝ)) hxy
    rwa [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← frameMap_mul,e,
      frameMap_one] at h
  have hn (a : I) (c : UnitDisk (r+2)) : ‖frameRadial (frameMap (g a)) c.1‖ < 1 :=
    (norm_frameRadial (hinj a) _).trans_lt c.2
  have hne (a : I) (c : UnitDisk.punctured (r+2)) : frameRadial (frameMap (g a)) c.1.1 ≠ 0 := by
    rw [ne_eq,← norm_eq_zero,norm_frameRadial (hinj a),norm_eq_zero]
    exact c.2
  have hcont {X : Type} [TopologicalSpace X] (a : X → I) (ha : Continuous a)
      (v : X → EuclideanSpace ℝ (Fin (r+2))) (hv : Continuous v) :
      Continuous fun x => frameRadial (frameMap (g (a x))) (v x) :=
    continuous_frameRadial _ (continuous_frameMap.comp (g.continuous.comp ha)) (fun x => hinj _) v hv
  let incl := Chains.inclusion (UnitDisk.punctured (r+2))
  let ψ' : C(UnitDisk.punctured (r+2), UnitDisk.punctured (r+2)) :=
    ⟨fun c => ⟨⟨frameRadial (frameMap (g 1)) c.1.1,hn 1 c.1⟩,hne 1 c⟩,
      ((hcont (fun _ => 1) continuous_const _ (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  have hψψ : ψ.comp incl = incl.comp ψ' := ContinuousMap.ext fun c => Subtype.ext (by
    change (ψ c.1).1 = frameRadial (frameMap (g 1)) c.1.1
    rw [hψ,g.target,hH])
  have hhom : ψ'.Homotopic (.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨⟨frameRadial (frameMap (g p.1)) p.2.1.1,hn p.1 p.2.1⟩,hne p.1 p.2⟩
      continuous_toFun := ((hcont (fun p : I × UnitDisk.punctured (r+2) => p.1) continuous_fst _
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
          _).subtype_mk _
      map_zero_left := fun c => Subtype.ext (Subtype.ext ?_)
      map_one_left := fun _ => rfl }⟩
    change frameRadial (frameMap (g 0)) c.1.1 = c.1.1
    rw [g.source,frameMap_one]
    by_cases h0 : c.1.1 = 0
    · simp [frameRadial,h0]
    change (‖c.1.1‖ / ‖c.1.1‖) • c.1.1 = c.1.1
    rw [div_self (norm_ne_zero_iff.mpr h0),one_smul]
  obtain ⟨β,hβ⟩ := exists_punctured_lift _ _ F.cycle_boundary_mem
  have hβ0 : Chains.boundary ℚ r β = 0 := by
    refine Chains.injective_push ℚ incl Subtype.val_injective r ?_
    rw [map_zero,Chains.push_boundary,hβ,boundary_square]
  obtain ⟨η,hη⟩ := exists_boundary_of_homotopic hhom β hβ0
  have := contractible_unitDisk (r+2)
  obtain ⟨w,hw⟩ := exists_boundary_of_subsingleton (n := r+1)
    (Chains.subsingleton_of_contractible ℚ (X := UnitDisk (r+2)) (r+1))
    (Chains.push ℚ ψ (r+2) F.cycle - F.cycle - Chains.push ℚ incl (r+2) η) (by
      rw [map_sub,map_sub,← Chains.push_boundary,← Chains.push_boundary,← hβ,hη,map_sub,
        OAI.Topology.SingularHomology.push_comp,OAI.Topology.SingularHomology.push_comp,hψψ]
      change _ - _ - (_ - Chains.push ℚ incl (r+1) (Chains.push ℚ (.id _) (r+1) β)) = 0
      rw [OAI.Topology.SingularHomology.push_id]
      exact sub_self _)
  have h := congrArg F.eval hw
  rw [F.eval_boundary,map_sub,map_sub,F.eval_cycle,F.eval_punctured (Chains.push ℚ incl (r+2) η)
    (Chains.push_supportedIn ℚ incl (A := univ) (fun p _ => p.2) _
      (Chains.mem_supportedIn_univ η)),sub_zero] at h
  exact sub_eq_zero.mp h.symm

end FiberClass

namespace PlaneDisk

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] {q k : ℕ}
  {P : C(B, OrientedPlane q k)}

def Trivialization.comp (T : Trivialization P) (g : C(B', B)) : Trivialization (P.comp g) :=
  ⟨T.frame.comp g,fun _ => T.injective _,fun _ c => T.mem _ c,fun _ A h => T.positive _ A h⟩

def Trivialization.retract (T : Trivialization P) : C(PlaneDisk P, B × UnitDisk k) :=
  ⟨T.homeomorph.symm,T.homeomorph.symm.continuous⟩

theorem Trivialization.retract_lift (T : Trivialization P) (g : C(B', B)) :
    T.retract.comp (PlaneDisk.lift P g) = (g.prodMap (.id _)).comp (T.comp g).retract := rfl

theorem Trivialization.retract_punctured (T : Trivialization P) (p : PlaneDisk P)
    (h : p ∈ punctured P) : (T.retract p).2 ∈ UnitDisk.punctured k := by
  have e : T.map (T.homeomorph.symm p) = p := T.homeomorph.apply_symm_apply p
  exact (T.map_mem_punctured _).mp (e.symm ▸ h)

end PlaneDisk

namespace FiberClass

variable {r q : ℕ} (F : FiberClass r) {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
  {P : C(B, OrientedPlane q (r+2))} (T : PlaneDisk.Trivialization P)

def retraction (n : ℕ) : Chains ℚ B n →ₗ[ℚ] Chains ℚ B n :=
  (F.slant n).comp ((Chains.push ℚ T.retract (r+2+n)).comp
    (transferAt n (F.fiber q n) P))

theorem retraction_push (n : ℕ) (g : C(B', B)) (c : Chains ℚ B' n) :
    F.retraction T n (Chains.push ℚ g n c) =
      Chains.push ℚ g n (F.retraction (T.comp g) n c) := by
  change F.slant n (Chains.push ℚ T.retract (r+2+n)
    (transferAt n (F.fiber q n) P (Chains.push ℚ g n c))) = _
  rw [← transferAt_push,OAI.Topology.SingularHomology.push_comp,T.retract_lift,
    ← OAI.Topology.SingularHomology.push_comp,slant_push]
  rfl

theorem slant_retract_punctured (n : ℕ) (c : Chains ℚ (PlaneDisk P) (r+2+n))
    (hc : c ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n)) :
    F.slant n (Chains.push ℚ T.retract (r+2+n) c) = 0 :=
  F.slant_punctured n _ (Chains.push_supportedIn ℚ T.retract (A := PlaneDisk.punctured P)
    (U := {p | p.2 ∈ UnitDisk.punctured (r+2)}) (fun p h => T.retract_punctured p h) _ hc)

theorem retraction_boundary (n : ℕ) (c : Chains ℚ B (n+1)) :
    Chains.boundary ℚ n (F.retraction T (n+1) c) =
      F.retraction T n (Chains.boundary ℚ n c) := by
  change Chains.boundary ℚ n (F.slant (n+1) (Chains.push ℚ T.retract (r+2+(n+1))
    (transferAt (n+1) (F.fiber q (n+1)) P c))) =
    F.slant n (Chains.push ℚ T.retract (r+2+n)
      (transferAt n (F.fiber q n) P (Chains.boundary ℚ n c)))
  rw [slant_boundary]
  have h := F.transfer_boundary P c
  have h0 := F.slant_retract_punctured T n _ h
  rw [map_sub,map_sub,sub_eq_zero] at h0
  rw [← h0,Chains.push_boundary]
  rfl

theorem retraction_vertex (b : B) :
    F.retraction T 0 (Chains.generator (ContinuousMap.const _ b)) =
      Chains.generator (ContinuousMap.const _ b) := by
  let σ₀ : C(Simplex 0, B) := ContinuousMap.const _ b
  let N := PlaneDisk.trivialization (P.comp σ₀) (by omega : 0 < r+2)
  let h : EuclideanSpace ℝ (Fin (r+2)) →L[ℝ] EuclideanSpace ℝ (Fin (r+2)) :=
    (T.inverse b).comp (N.frame (vertex 0))
  have hM : (T.frame b).comp h = N.frame (vertex 0) := ContinuousLinearMap.ext fun c =>
    T.injective_inverse b (N.mem (vertex 0) c)
  have hd : 0 < h.det := by
    obtain ⟨A,hA⟩ := Quotient.exists_rep (P b)
    have hmul : frameOrientationSign A.1 (N.frame (vertex 0)) =
        frameOrientationSign A.1 (T.frame b) * h.det := by
      unfold frameOrientationSign
      rw [← hM,← ContinuousLinearMap.comp_assoc]
      exact LinearMap.det_comp ((frameMap A.1.transpose).comp (T.frame b)).toLinearMap
        h.toLinearMap
    have h1 := N.positive (vertex 0) A hA
    rw [hmul] at h1
    exact pos_of_mul_pos_right h1 (T.positive b A hA).le
  let V : C(UnitDisk (r+2), PlaneDisk P) := (PlaneDisk.lift P σ₀).comp
    (N.map.comp (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _)))
  let ψ : C(UnitDisk (r+2), UnitDisk (r+2)) := ContinuousMap.snd.comp (T.retract.comp V)
  have hfst : ContinuousMap.fst.comp (T.retract.comp V) = ContinuousMap.const _ b := rfl
  have hψ (c : UnitDisk (r+2)) : (ψ c).1 = frameRadial h c.1 := by
    change frameRadial (T.inverse b) (frameRadial (N.frame (vertex 0)) c.1) = frameRadial h c.1
    have e : frameRadial (N.frame (vertex 0)) c.1 =
        (‖c.1‖ / ‖N.frame (vertex 0) c.1‖) • T.frame b (h c.1) := by
      rw [frameRadial,← hM]
      rfl
    by_cases h0 : c.1 = 0
    · simp [frameRadial,h0]
    have hc : ‖c.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hN : ‖N.frame (vertex 0) c.1‖ ≠ 0 := norm_ne_zero_iff.mpr fun e =>
      h0 (N.injective _ (e.trans (map_zero _).symm))
    have ha : 0 < ‖c.1‖ / ‖N.frame (vertex 0) c.1‖ := by positivity
    have hinv : T.inverse b (frameRadial (N.frame (vertex 0)) c.1) =
        (‖c.1‖ / ‖N.frame (vertex 0) c.1‖) • h c.1 := by
      rw [e,map_smul,T.inverse_frame]
    change (‖frameRadial (N.frame (vertex 0)) c.1‖ /
      ‖T.inverse b (frameRadial (N.frame (vertex 0)) c.1)‖) •
      T.inverse b (frameRadial (N.frame (vertex 0)) c.1) = (‖c.1‖ / ‖h c.1‖) • h c.1
    rw [norm_frameRadial (N.injective _),hinv,norm_smul,Real.norm_of_nonneg ha.le,smul_smul]
    refine congrArg (· • h c.1) ?_
    have hh : ‖h c.1‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => hN (by
      rw [← hM,ContinuousLinearMap.comp_apply,e,map_zero,norm_zero])
    field_simp
  have ht : transferAt 0 (F.fiber q 0) P (Chains.generator σ₀) =
      Chains.push ℚ V (r+2) F.cycle := by
    rw [transferAt_generator]
    have h0 : F.fiber q 0 (P.comp σ₀) = Chains.push ℚ (N.map.comp
        (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _))) (r+2) F.cycle :=
      rationalChains_push _ _ _
    rw [h0]
    exact OAI.Topology.SingularHomology.push_comp ..
  change F.slant 0 (Chains.push ℚ T.retract (r+2)
    (transferAt 0 (F.fiber q 0) P (Chains.generator σ₀))) = Chains.generator σ₀
  rw [ht,OAI.Topology.SingularHomology.push_comp]
  have e : Chains.push ℚ (T.retract.comp V) (r+2) F.cycle =
      Chains.push ℚ ((ContinuousMap.const _ b).prodMk (.id _)) (r+2)
        (Chains.push ℚ ψ (r+2) F.cycle) := by
    rw [OAI.Topology.SingularHomology.push_comp]
    rfl
  rw [e]
  have key (c : Chains ℚ (UnitDisk (r+2)) (r+2)) :
      F.slant 0 (Chains.push ℚ ((ContinuousMap.const _ b).prodMk (.id _)) (r+2) c) =
        F.eval c • Chains.generator (ContinuousMap.const (Simplex 0) b) := by
    refine DFunLike.congr_fun (show (F.slant (B := B) 0).comp
      (Chains.push ℚ ((ContinuousMap.const (UnitDisk (r+2)) b).prodMk (.id _)) (r+2)) =
      F.eval.smulRight (Chains.generator (ContinuousMap.const (Simplex 0) b)) from
        Chains.hom_ext fun ρ => ?_) c
    rw [LinearMap.comp_apply,LinearMap.smulRight_apply,Chains.push_generator,slant_generator]
    change Chains.push ℚ (ContinuousMap.const _ b) 0 (F.eval (Chains.generator ρ) •
      Chains.generator (ContinuousMap.const (Simplex 0) (vertex 0))) = _
    rw [map_smul,Chains.push_generator]
    rfl
  rw [key,F.eval_push_radial h hd ψ hψ,one_smul]

def defect (n : ℕ) (τ : C(Simplex n, OrientedPlane q (r+2))) (S : PlaneDisk.Trivialization τ) :
    Chains ℚ (Simplex n) n :=
  F.retraction S n (Chains.generator (ContinuousMap.id _)) -
    Chains.generator (ContinuousMap.id _)

def homotopyChain : ∀ (n : ℕ) (τ : C(Simplex n, OrientedPlane q (r+2)))
    (_ : PlaneDisk.Trivialization τ), Chains ℚ (Simplex n) (n+1)
  | 0, _, _ => 0
  | n+1, τ, S => Chains.cone ℚ (fiberContraction (n+1)) (n+1) (F.defect (n+1) τ S -
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val •
        Chains.push ℚ (facet i : C(Simplex n, Simplex (n+1))) (n+1)
          (homotopyChain n (τ.comp (facet i)) (S.comp (facet i))))

def homotopy (n : ℕ) : Chains ℚ B n →ₗ[ℚ] Chains ℚ B (n+1) :=
  Chains.linearExtend fun σ₀ => Chains.push ℚ σ₀ (n+1)
    (F.homotopyChain n (P.comp σ₀) (T.comp σ₀))

theorem homotopy_generator (n : ℕ) (σ₀ : SingularSimplex B n) :
    F.homotopy T n (Chains.generator σ₀) =
      Chains.push ℚ σ₀ (n+1) (F.homotopyChain n (P.comp σ₀) (T.comp σ₀)) :=
  Chains.linearExtend_generator _ _

theorem sum_eq_homotopy (n : ℕ) (τ : C(Simplex (n+1), OrientedPlane q (r+2)))
    (S : PlaneDisk.Trivialization τ) :
    (∑ i : Fin (n+2), (-1 : ℚ)^i.val •
      Chains.push ℚ (facet i : C(Simplex n, Simplex (n+1))) (n+1)
        (F.homotopyChain n (τ.comp (facet i)) (S.comp (facet i)))) =
      F.homotopy S n (Chains.boundary ℚ n (Chains.generator (ContinuousMap.id _))) := by
  rw [Chains.boundary_generator,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ContinuousMap.id_comp,homotopy_generator]

theorem push_defect (n : ℕ) (σ₀ : SingularSimplex B n) :
    Chains.push ℚ σ₀ n (F.defect n (P.comp σ₀) (T.comp σ₀)) =
      F.retraction T n (Chains.generator σ₀) - Chains.generator σ₀ := by
  rw [defect,map_sub,← retraction_push,Chains.push_generator,ContinuousMap.comp_id]

theorem homotopy_zero (c : Chains ℚ B 0) :
    Chains.boundary ℚ 0 (F.homotopy T 0 c) = F.retraction T 0 c - c := by
  refine DFunLike.congr_fun (show (Chains.boundary ℚ 0).comp (F.homotopy T 0) =
    F.retraction T 0 - LinearMap.id from Chains.hom_ext fun σ₀ => ?_) c
  have e : σ₀ = ContinuousMap.const (Simplex 0) (σ₀ (vertex 0)) :=
    ContinuousMap.ext fun s => by
      have : Subsingleton (Simplex 0) :=
        inferInstanceAs (Subsingleton ↥(OAI.Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1)))
      exact congrArg σ₀ (Subsingleton.elim _ _)
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,homotopy_generator]
  change Chains.boundary ℚ 0 (Chains.push ℚ σ₀ 1 0) = _
  rw [map_zero,map_zero,e,retraction_vertex,sub_self]

theorem homotopy_succ (n : ℕ) (c : Chains ℚ B (n+1)) :
    Chains.boundary ℚ (n+1) (F.homotopy T (n+1) c) +
      F.homotopy T n (Chains.boundary ℚ n c) = F.retraction T (n+1) c - c := by
  induction n using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    refine DFunLike.congr_fun (show (Chains.boundary ℚ (n+1)).comp (F.homotopy T (n+1)) +
      (F.homotopy T n).comp (Chains.boundary ℚ n) = F.retraction T (n+1) - LinearMap.id from
        Chains.hom_ext fun σ₀ => ?_) c
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,homotopy_generator]
    let τ := P.comp σ₀
    let S := T.comp σ₀
    let ι : Chains ℚ (Simplex (n+1)) (n+1) := Chains.generator (ContinuousMap.id _)
    let y := F.defect (n+1) τ S - F.homotopy S n (Chains.boundary ℚ n ι)
    have hy : Chains.boundary ℚ n y = 0 := by
      have h1 : Chains.boundary ℚ n (F.defect (n+1) τ S) =
          F.retraction S n (Chains.boundary ℚ n ι) - Chains.boundary ℚ n ι := by
        rw [defect,map_sub,retraction_boundary]
      have h2 : Chains.boundary ℚ n (F.homotopy S n (Chains.boundary ℚ n ι)) =
          F.retraction S n (Chains.boundary ℚ n ι) - Chains.boundary ℚ n ι := by
        cases n with
        | zero => exact F.homotopy_zero S _
        | succ m =>
          have h := ih m (by omega) S (Chains.boundary ℚ (m+1) ι)
          rwa [boundary_square,map_zero,add_zero] at h
      rw [map_sub,h1,h2,sub_self]
    have hh : F.homotopyChain (n+1) τ S = Chains.cone ℚ (fiberContraction (n+1)) (n+1) y := by
      rw [homotopyChain,sum_eq_homotopy]
    have hb : Chains.boundary ℚ (n+1) (F.homotopyChain (n+1) τ S) = y := by
      rw [hh,Chains.boundary_cone_succ,hy,map_zero,sub_zero]
    have e : F.homotopy T n (Chains.boundary ℚ n (Chains.generator σ₀)) =
        Chains.push ℚ σ₀ (n+1) (F.homotopy S n (Chains.boundary ℚ n ι)) := by
      have hg : Chains.boundary ℚ n (Chains.generator (R := ℚ) σ₀) =
          Chains.push ℚ σ₀ n (Chains.boundary ℚ n ι) := by
        rw [Chains.push_boundary,Chains.push_generator,ContinuousMap.comp_id]
      rw [hg]
      refine DFunLike.congr_fun (show (F.homotopy T n).comp (Chains.push ℚ σ₀ n) =
        (Chains.push ℚ σ₀ (n+1)).comp (F.homotopy S n) from Chains.hom_ext fun ρ => ?_) _
      rw [LinearMap.comp_apply,LinearMap.comp_apply,Chains.push_generator,homotopy_generator,
        homotopy_generator,OAI.Topology.SingularHomology.push_comp]
      rfl
    rw [← Chains.push_boundary,hb,e,map_sub,sub_add_cancel,push_defect]

theorem homotopy_supported (n : ℕ) (A : Set B) (c : Chains ℚ B n)
    (hc : c ∈ Chains.supportedIn ℚ A n) : F.homotopy T n c ∈ Chains.supportedIn ℚ A (n+1) := by
  refine (Chains.supported_le (R := ℚ) (S := Chains.simplicesIn A n)
    (M := (Chains.supportedIn ℚ A (n+1)).comap (F.homotopy T n)) fun σ₀ hσ => ?_) hc
  rw [Submodule.mem_comap,homotopy_generator]
  exact Chains.push_supportedIn ℚ σ₀ (A := univ) (U := A) (fun s _ => hσ s) _
    (Chains.mem_supportedIn_univ _)

include T in
theorem exists_of_transfer (n : ℕ) (A : Set B) (z : Chains ℚ B (n+1))
    (hz : Chains.boundary ℚ n z ∈ Chains.supportedIn ℚ A n)
    (w : Chains ℚ (PlaneDisk P) (r+2+(n+2)))
    (p c : Chains ℚ (PlaneDisk P) (r+2+(n+1)))
    (hp : p ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+(n+1)))
    (hc : c ∈ Chains.supportedIn ℚ {e | e.1.1 ∈ A} (r+2+(n+1)))
    (h : transferAt (n+1) (F.fiber q (n+1)) P z =
      Chains.boundary ℚ (r+2+(n+1)) w + p + c) :
    ∃ u : Chains ℚ B (n+2), z - Chains.boundary ℚ (n+1) u ∈ Chains.supportedIn ℚ A (n+1) := by
  let a := F.slant (n+1) (Chains.push ℚ T.retract (r+2+(n+1)) c)
  have ha : a ∈ Chains.supportedIn ℚ A (n+1) :=
    F.slant_supported (n+1) A _ (Chains.push_supportedIn ℚ T.retract
      (A := {e : PlaneDisk P | e.1.1 ∈ A}) (U := {p : B × UnitDisk (r+2) | p.1 ∈ A})
    (fun _ he => he) _ hc)
  have hr : F.retraction T (n+1) z = Chains.boundary ℚ (n+1)
      (F.slant (n+2) (Chains.push ℚ T.retract (r+2+(n+2)) w)) + a := by
    change F.slant (n+1) (Chains.push ℚ T.retract (r+2+(n+1))
      (transferAt (n+1) (F.fiber q (n+1)) P z)) = _
    rw [h,map_add,map_add,map_add,map_add,F.slant_retract_punctured T (n+1) p hp,add_zero,
      slant_boundary,Chains.push_boundary]
    rfl
  refine ⟨F.slant (n+2) (Chains.push ℚ T.retract (r+2+(n+2)) w) - F.homotopy T (n+1) z,?_⟩
  have h1 := F.homotopy_succ T n z
  rw [hr] at h1
  have e : z - Chains.boundary ℚ (n+1)
      (F.slant (n+2) (Chains.push ℚ T.retract (r+2+(n+2)) w) - F.homotopy T (n+1) z) =
      a - F.homotopy T n (Chains.boundary ℚ n z) := by
    rw [map_sub,eq_sub_of_add_eq h1]
    abel
  rw [e]
  exact sub_mem ha (F.homotopy_supported T n A _ hz)

end FiberClass

end Novikov
