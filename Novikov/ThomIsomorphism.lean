module

public import Novikov.FiberInjective
public import Novikov.ThomVanishing
public import Novikov.GoodSimplex
public import Novikov.IntegralEuclideanLocalHomology

@[expose] public section

noncomputable section

open Set Function
open OAI.Topology.SingularHomology

namespace Novikov

theorem chains_mem_of_generator {X : Type} [TopologicalSpace X] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℚ M] {S : Submodule ℚ M} (f : Chains ℚ X n →ₗ[ℚ] M)
    (h : ∀ σ₀ : SingularSimplex X n, f (Chains.generator σ₀) ∈ S) (x : Chains ℚ X n) :
    f x ∈ S := by
  refine Finsupp.induction_linear x ?_ (fun a b ha hb => ?_) fun σ₀ c => ?_
  · rw [show f (0 : Chains ℚ X n) = 0 from map_zero f]
    exact S.zero_mem
  · rw [show f (a+b : Chains ℚ X n) = f a + f b from map_add f a b]
    exact S.add_mem ha hb
  · have e : (Finsupp.single σ₀ c : Chains ℚ X n) = c • Chains.generator σ₀ :=
      (Finsupp.smul_single_one σ₀ c).symm
    rw [e,map_smul]
    exact S.smul_mem c (h σ₀)

theorem oaiPuncturedEuclideanBelow (n d : ℕ) (h : n+1 < d) :
    Subsingleton (OAIH ℚ (puncturedSpace (Fin (d+1) → ℝ)) (n+1)) := by
  induction n generalizing d with
  | zero =>
    obtain ⟨e,rfl⟩ : ∃ e, d = e+2 := ⟨d-2,by omega⟩
    let E := Fin (e+2) → ℝ
    have : ContractibleSpace (puncturedProductCover E 1) :=
      puncturedProductCover_contractible E 1 one_ne_zero
    have : ContractibleSpace (puncturedProductCover E (-1)) :=
      puncturedProductCover_contractible E (-1) (by norm_num)
    have := puncturedEuclideanPathConnected e
    have h0 : Subsingleton (oaiReducedH0 ℚ (puncturedSpace E)) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      refine (Homology.equivOfPathConnected ℚ (puncturedSpace E)).injective ?_
      exact (LinearMap.mem_ker.mp a.2).trans (LinearMap.mem_ker.mp b.2).symm
    have e1 := (oaiHomologyHomotopyEquiv ℚ
      (puncturedEuclideanSuccHomeomorph (e+2)).toHomotopyEquiv 1).trans
      ((oaiMayerVietorisOne ℚ (puncturedProductCover E 1) (puncturedProductCover E (-1))
        (puncturedProductCover_open E 1) (puncturedProductCover_open E (-1))
        (puncturedProductCover_union E)).trans
        (oaiReducedH0HomotopyEquiv ℚ (puncturedProductIntersectionHomotopyEquiv E)))
    exact e1.injective.subsingleton
  | succ n ih =>
    obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
    have := ih e (by omega)
    exact (oaiPuncturedEuclideanShift ℚ (e+1) n).injective.subsingleton

theorem exists_relative_boundary {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ)
    [Subsingleton (Relative.Homology ℚ U n)] (c : Chains ℚ X n)
    (hc : (Chains.supportedComplex ℚ U).projection.f n c ∈
      (Chains.supportedComplex ℚ U).quotientComplex.cycles n) :
    ∃ w, c - Chains.boundary ℚ n w ∈ Chains.supportedIn ℚ U n := by
  have h : (Chains.supportedComplex ℚ U).quotientComplex.cycleClass _ hc = 0 :=
    Subsingleton.elim (α := Relative.Homology ℚ U n) _ _
  exact (Subcomplex.projection_mem_boundaries _).mp
    ((Complex.cycleClass_eq_zero_iff _ hc).mp h)

theorem exists_relative_boundary_succ {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ)
    [Subsingleton (Relative.Homology ℚ U (n+1))] (c : Chains ℚ X (n+1))
    (hc : Chains.boundary ℚ n c ∈ Chains.supportedIn ℚ U n) :
    ∃ w, c - Chains.boundary ℚ (n+1) w ∈ Chains.supportedIn ℚ U (n+1) :=
  exists_relative_boundary U (n+1) c ((Subcomplex.projection_mem_cycles _).mpr hc)

theorem exists_relative_boundary_zero {X : Type} [TopologicalSpace X] (U : Set X)
    [Subsingleton (Relative.Homology ℚ U 0)] (c : Chains ℚ X 0) :
    ∃ w, c - Chains.boundary ℚ 0 w ∈ Chains.supportedIn ℚ U 0 :=
  exists_relative_boundary U 0 c (Complex.mem_cycles_zero _ _)

namespace PlaneDisk

variable {B : Type} [TopologicalSpace B] {q k : ℕ} (P : C(B, OrientedPlane q k))

def baseSimplex {m : ℕ} (σ₀ : SingularSimplex (PlaneDisk P) m) : C(Simplex m, B) :=
  ⟨fun t => (σ₀ t).1.1,
    continuous_fst.comp (continuous_subtype_val.comp σ₀.continuous)⟩

def sectionSimplex {m : ℕ} (σ₀ : SingularSimplex (PlaneDisk P) m) :
    C(Simplex m, PlaneDisk (P.comp (baseSimplex P σ₀))) :=
  ⟨fun t => ⟨(t,(σ₀ t).1.2),(σ₀ t).2⟩,
    (continuous_id.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp σ₀.continuous))).subtype_mk _⟩

theorem generator_eq_push {m : ℕ} (σ₀ : SingularSimplex (PlaneDisk P) m) :
    (Chains.generator σ₀ : Chains ℚ (PlaneDisk P) m) =
      Chains.push ℚ (lift P (baseSimplex P σ₀)) m (Chains.generator (sectionSimplex P σ₀)) := by
  rw [Chains.push_generator]
  rfl

theorem push_lift_punctured {B' : Type} [TopologicalSpace B'] (g : C(B', B)) {m : ℕ}
    {c : Chains ℚ (PlaneDisk (P.comp g)) m}
    (hc : c ∈ Chains.supportedIn ℚ (punctured (P.comp g)) m) :
    Chains.push ℚ (lift P g) m c ∈ Chains.supportedIn ℚ (punctured P) m :=
  Chains.push_supportedIn ℚ (lift P g) (A := punctured (P.comp g)) (U := punctured P)
    (fun _ h => h) _ hc

end PlaneDisk

namespace ThomModel

variable {q k : ℕ}

abbrev DiskOp (q k m m' : ℕ) := ∀ τ : C(Simplex m, OrientedPlane q k),
  C(Simplex m, PlaneDisk τ) → Chains ℚ (PlaneDisk τ) m'

abbrev BaseOp (q k m m' : ℕ) := ∀ τ : C(Simplex m, OrientedPlane q k),
  C(Simplex m, PlaneDisk τ) → Chains ℚ (Simplex m) m'

variable {m m' : ℕ} {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
  (P : C(B, OrientedPlane q k))

def liftDisk (β : DiskOp q k m m') : Chains ℚ (PlaneDisk P) m →ₗ[ℚ] Chains ℚ (PlaneDisk P) m' :=
  Chains.linearExtend fun σ₀ => Chains.push ℚ (PlaneDisk.lift P (PlaneDisk.baseSimplex P σ₀)) m'
    (β _ (PlaneDisk.sectionSimplex P σ₀))

def liftBase (α : BaseOp q k m m') : Chains ℚ (PlaneDisk P) m →ₗ[ℚ] Chains ℚ B m' :=
  Chains.linearExtend fun σ₀ => Chains.push ℚ (PlaneDisk.baseSimplex P σ₀) m'
    (α _ (PlaneDisk.sectionSimplex P σ₀))

def liftSelf (γ : C(Simplex m, OrientedPlane q k) → Chains ℚ (Simplex m) m') :
    Chains ℚ B m →ₗ[ℚ] Chains ℚ B m' :=
  Chains.linearExtend fun σ₀ => Chains.push ℚ σ₀ m' (γ (P.comp σ₀))

def liftUp (δ : ∀ τ : C(Simplex m, OrientedPlane q k), Chains ℚ (PlaneDisk τ) m') :
    Chains ℚ B m →ₗ[ℚ] Chains ℚ (PlaneDisk P) m' :=
  Chains.linearExtend fun σ₀ => Chains.push ℚ (PlaneDisk.lift P σ₀) m' (δ (P.comp σ₀))

theorem liftDisk_push (β : DiskOp q k m m') (g : C(B', B))
    (x : Chains ℚ (PlaneDisk (P.comp g)) m) :
    liftDisk P β (Chains.push ℚ (PlaneDisk.lift P g) m x) =
      Chains.push ℚ (PlaneDisk.lift P g) m' (liftDisk (P.comp g) β x) := by
  refine DFunLike.congr_fun (show (liftDisk P β).comp (Chains.push ℚ (PlaneDisk.lift P g) m) =
    (Chains.push ℚ (PlaneDisk.lift P g) m').comp (liftDisk (P.comp g) β) from
      Chains.hom_ext fun σ₀ => ?_) x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Chains.push_generator,liftDisk,liftDisk,
    Chains.linearExtend_generator,Chains.linearExtend_generator,
    OAI.Topology.SingularHomology.push_comp]
  rfl

theorem liftBase_push (α : BaseOp q k m m') (g : C(B', B))
    (x : Chains ℚ (PlaneDisk (P.comp g)) m) :
    liftBase P α (Chains.push ℚ (PlaneDisk.lift P g) m x) =
      Chains.push ℚ g m' (liftBase (P.comp g) α x) := by
  refine DFunLike.congr_fun (show (liftBase P α).comp (Chains.push ℚ (PlaneDisk.lift P g) m) =
    (Chains.push ℚ g m').comp (liftBase (P.comp g) α) from Chains.hom_ext fun σ₀ => ?_) x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Chains.push_generator,liftBase,liftBase,
    Chains.linearExtend_generator,Chains.linearExtend_generator,
    OAI.Topology.SingularHomology.push_comp]
  rfl

theorem liftSelf_push (γ : C(Simplex m, OrientedPlane q k) → Chains ℚ (Simplex m) m')
    (g : C(B', B)) (c : Chains ℚ B' m) :
    liftSelf P γ (Chains.push ℚ g m c) = Chains.push ℚ g m' (liftSelf (P.comp g) γ c) := by
  refine DFunLike.congr_fun (show (liftSelf P γ).comp (Chains.push ℚ g m) =
    (Chains.push ℚ g m').comp (liftSelf (P.comp g) γ) from Chains.hom_ext fun σ₀ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Chains.push_generator,liftSelf,liftSelf,
    Chains.linearExtend_generator,Chains.linearExtend_generator,
    OAI.Topology.SingularHomology.push_comp]
  rfl

theorem liftUp_push (δ : ∀ τ : C(Simplex m, OrientedPlane q k), Chains ℚ (PlaneDisk τ) m')
    (g : C(B', B)) (c : Chains ℚ B' m) :
    liftUp P δ (Chains.push ℚ g m c) =
      Chains.push ℚ (PlaneDisk.lift P g) m' (liftUp (P.comp g) δ c) := by
  refine DFunLike.congr_fun (show (liftUp P δ).comp (Chains.push ℚ g m) =
    (Chains.push ℚ (PlaneDisk.lift P g) m').comp (liftUp (P.comp g) δ) from
      Chains.hom_ext fun σ₀ => ?_) c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Chains.push_generator,liftUp,liftUp,
    Chains.linearExtend_generator,Chains.linearExtend_generator,
    OAI.Topology.SingularHomology.push_comp]
  rfl

theorem liftDisk_punctured (β : DiskOp q k m m')
    (h : ∀ τ s, (∀ t, s t ∈ PlaneDisk.punctured τ) →
      β τ s ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) m')
    {x : Chains ℚ (PlaneDisk P) m} (hx : x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) m) :
    liftDisk P β x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) m' := by
  refine (Chains.supported_le (R := ℚ) (S := Chains.simplicesIn (PlaneDisk.punctured P) m)
    (M := (Chains.supportedIn ℚ (PlaneDisk.punctured P) m').comap (liftDisk P β))
    fun σ₀ hσ => ?_) hx
  rw [Submodule.mem_comap,liftDisk,Chains.linearExtend_generator]
  exact PlaneDisk.push_lift_punctured P _ (h _ _ fun t => hσ t)

theorem liftBase_punctured (α : BaseOp q k m m')
    (h : ∀ τ s, (∀ t, s t ∈ PlaneDisk.punctured τ) → α τ s = 0)
    {x : Chains ℚ (PlaneDisk P) m} (hx : x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) m) :
    liftBase P α x = 0 := by
  have key : x ∈ LinearMap.ker (liftBase P α) := by
    refine (Chains.supported_le (R := ℚ) (S := Chains.simplicesIn (PlaneDisk.punctured P) m)
      (M := LinearMap.ker (liftBase P α)) fun σ₀ hσ => ?_) hx
    rw [LinearMap.mem_ker,liftBase,Chains.linearExtend_generator,h _ _ (fun t => hσ t),map_zero]
  exact LinearMap.mem_ker.mp key

theorem liftDisk_section (β : DiskOp q k m m') (σ₀ : SingularSimplex (PlaneDisk P) m) :
    liftDisk (P.comp (PlaneDisk.baseSimplex P σ₀)) β
        (Chains.generator (PlaneDisk.sectionSimplex P σ₀)) =
      β _ (PlaneDisk.sectionSimplex P σ₀) := by
  rw [liftDisk,Chains.linearExtend_generator]
  exact OAI.Topology.SingularHomology.push_id ..

theorem liftBase_section (α : BaseOp q k m m') (σ₀ : SingularSimplex (PlaneDisk P) m) :
    liftBase (P.comp (PlaneDisk.baseSimplex P σ₀)) α
        (Chains.generator (PlaneDisk.sectionSimplex P σ₀)) =
      α _ (PlaneDisk.sectionSimplex P σ₀) := by
  rw [liftBase,Chains.linearExtend_generator]
  exact OAI.Topology.SingularHomology.push_id ..

theorem liftSelf_id (τ : C(Simplex m, OrientedPlane q k))
    (γ : C(Simplex m, OrientedPlane q k) → Chains ℚ (Simplex m) m') :
    liftSelf τ γ (Chains.generator (ContinuousMap.id _)) = γ τ := by
  rw [liftSelf,Chains.linearExtend_generator]
  exact OAI.Topology.SingularHomology.push_id ..

theorem liftUp_id (τ : C(Simplex m, OrientedPlane q k))
    (δ : ∀ τ : C(Simplex m, OrientedPlane q k), Chains ℚ (PlaneDisk τ) m') :
    liftUp τ δ (Chains.generator (ContinuousMap.id _)) = δ τ := by
  rw [liftUp,Chains.linearExtend_generator]
  exact OAI.Topology.SingularHomology.push_id ..

theorem model_base {n m : ℕ}
    (Q : Chains ℚ B n →ₗ[ℚ] Chains ℚ (PlaneDisk P) m)
    (R : ∀ τ : C(Simplex n, OrientedPlane q k),
      Chains ℚ (Simplex n) n →ₗ[ℚ] Chains ℚ (PlaneDisk τ) m)
    (hQ : ∀ (g : C(Simplex n, B)) (y : Chains ℚ (Simplex n) n),
      Q (Chains.push ℚ g n y) = Chains.push ℚ (PlaneDisk.lift P g) m (R (P.comp g) y))
    (h : ∀ σ₀ : SingularSimplex B n,
      R (P.comp σ₀) (Chains.generator (ContinuousMap.id _)) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured (P.comp σ₀)) m)
    (z : Chains ℚ B n) : Q z ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) m := by
  refine chains_mem_of_generator Q (fun σ₀ => ?_) z
  have e : (Chains.generator σ₀ : Chains ℚ B n) =
      Chains.push ℚ σ₀ n (Chains.generator (ContinuousMap.id _)) := by
    rw [Chains.push_generator,ContinuousMap.comp_id]
  rw [e,hQ]
  exact PlaneDisk.push_lift_punctured P _ (h σ₀)

end ThomModel

namespace FiberClass

open ThomModel

variable {r q : ℕ} (F : FiberClass r)

def thom {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) (n : ℕ) :
    Chains ℚ B n →ₗ[ℚ] Chains ℚ (PlaneDisk P) (r+2+n) :=
  transferAt n (F.fiber q n) P

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
  (P : C(B, OrientedPlane q (r+2)))

theorem thom_push (g : C(B', B)) (n : ℕ) (c : Chains ℚ B' n) :
    F.thom P n (Chains.push ℚ g n c) =
      Chains.push ℚ (PlaneDisk.lift P g) (r+2+n) (F.thom (P.comp g) n c) :=
  (transferAt_push n (F.fiber q n) P g c).symm

theorem thom_boundary (n : ℕ) (c : Chains ℚ B (n+1)) :
    Chains.boundary ℚ (r+2+n) (F.thom P (n+1) c) - F.thom P n (Chains.boundary ℚ n c) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n) :=
  F.transfer_boundary P c

theorem thom_zero_boundary (c : Chains ℚ B 0) :
    Chains.boundary ℚ (r+1) (F.thom P 0 c) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+1) := by
  have key : (Chains.boundary ℚ (r+1)).comp (F.thom P 0) c ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+1) := by
    refine chains_mem_of_generator _ (fun σ₀ => ?_) c
    change Chains.boundary ℚ (r+1) (transferAt 0 (F.fiber q 0) P (Chains.generator σ₀)) ∈ _
    rw [transferAt_generator,← Chains.push_boundary]
    refine PlaneDisk.push_lift_punctured P σ₀ ?_
    let T := PlaneDisk.trivialization (P.comp σ₀) (by omega : 0 < r+2)
    let g : C(UnitDisk (r+2), PlaneDisk (P.comp σ₀)) :=
      T.map.comp (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _))
    have e : F.fiber q 0 (P.comp σ₀) = Chains.push ℚ g (r+2) F.cycle :=
      rationalChains_push g _ F.chain
    rw [e,← Chains.push_boundary]
    exact Chains.push_supportedIn ℚ g (A := UnitDisk.punctured (r+2))
      (U := PlaneDisk.punctured (P.comp σ₀))
      (fun c hc => (T.map_mem_punctured (vertex 0,c)).mpr hc) _ F.cycle_boundary_mem
  exact key

variable {n : ℕ}

def puncturedEquiv (τ : C(Simplex n, OrientedPlane q (r+2))) :
    PlaneDisk.punctured τ ≃ₜ Simplex n × puncturedSpace (Fin (r+2) → ℝ) :=
  (PlaneDisk.puncturedHomeomorph (PlaneDisk.trivialization τ (by omega))).symm.trans
    ((Homeomorph.refl _).prodCongr (puncturedDiskHomeomorph (r+2)))

theorem subsingleton_relative (τ : C(Simplex n, OrientedPlane q (r+2))) (j : ℕ)
    (hj : j ≠ r+2) : Subsingleton (Relative.Homology ℚ (PlaneDisk.punctured τ) j) := by
  have : ContractibleSpace (PlaneDisk τ) := PlaneDisk.contractible (by omega)
  have : ContractibleSpace (Simplex n) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨_,(vertex (0 : Fin (n+1))).2⟩
  have := puncturedEuclideanPathConnected r
  have : PathConnectedSpace (PlaneDisk.punctured τ) :=
    (puncturedEquiv τ).symm.surjective.pathConnectedSpace (puncturedEquiv τ).symm.continuous
  match j, hj with
  | 0, _ => exact Relative.subsingleton_zero ℚ (PlaneDisk.punctured τ)
  | 1, _ => exact Relative.subsingleton_one ℚ (PlaneDisk.punctured τ)
  | j+2, hj =>
    obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Simplex n)
    let e : ContinuousMap.HomotopyEquiv (PlaneDisk.punctured τ)
        (puncturedSpace (Fin (r+2) → ℝ)) :=
      ((puncturedEquiv τ).toHomotopyEquiv.trans (h.prodCongr (.refl _))).trans
        (Homeomorph.punitProd _).toHomotopyEquiv
    have : Subsingleton (OAIH ℚ (puncturedSpace (Fin (r+2) → ℝ)) (j+1)) := by
      by_cases hh : r+1 ≤ j
      · exact oaiPuncturedEuclideanAbove ℚ (r+1) j hh
      · exact oaiPuncturedEuclideanBelow j (r+1) (by omega)
    have : Subsingleton (OAIH ℚ (PlaneDisk.punctured τ) (j+1)) :=
      (oaiHomologyHomotopyEquiv ℚ e (j+1)).injective.subsingleton
    exact (Relative.connectingEquiv ℚ (PlaneDisk.punctured τ) j).injective.subsingleton

def relativeTopEquiv (τ : C(Simplex n, OrientedPlane q (r+2))) :
    Relative.Homology ℚ (PlaneDisk.punctured τ) (r+2) ≃ₗ[ℚ] ℚ := by
  have : ContractibleSpace (PlaneDisk τ) := PlaneDisk.contractible (by omega)
  have : ContractibleSpace (Simplex n) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨_,(vertex (0 : Fin (n+1))).2⟩
  let h : ContinuousMap.HomotopyEquiv (Simplex n) Unit :=
    Classical.choice (ContractibleSpace.hequiv_unit (Simplex n))
  let e : ContinuousMap.HomotopyEquiv (PlaneDisk.punctured τ)
      (puncturedSpace (Fin (r+2) → ℝ)) :=
    ((puncturedEquiv τ).toHomotopyEquiv.trans (h.prodCongr (.refl _))).trans
      (Homeomorph.punitProd _).toHomotopyEquiv
  exact (Relative.connectingEquiv ℚ (PlaneDisk.punctured τ) r).trans
    ((oaiHomologyHomotopyEquiv ℚ e (r+1)).trans (oaiPuncturedEuclideanTopEquiv ℚ r))

def vertexChain (n : ℕ) : Chains ℚ (Simplex n) 0 :=
  Chains.generator (ContinuousMap.const (Simplex 0) (vertex 0))

theorem augment_eq_zero_of_thom (τ : C(Simplex n, OrientedPlane q (r+2)))
    (z : Chains ℚ (Simplex n) 0) (w : Chains ℚ (PlaneDisk τ) (r+2+1))
    (h : F.thom τ 0 z - Chains.boundary ℚ (r+2) w ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2)) :
    Chains.augment ℚ z = 0 := by
  let T := PlaneDisk.trivialization τ (by omega : 0 < r+2)
  have h0 := F.homotopy_zero T z
  have e : F.homotopy T 0 z = 0 := by
    refine DFunLike.congr_fun (show F.homotopy T 0 = 0 from Chains.hom_ext fun σ₀ => ?_) z
    rw [F.homotopy_generator]
    exact map_zero _
  rw [e,map_zero] at h0
  have h1 : F.retraction T 0 z = z := sub_eq_zero.mp h0.symm
  have h2 : F.retraction T 0 z = Chains.boundary ℚ 0
      (F.slant 1 (Chains.push ℚ T.retract (r+2+1) w)) := by
    have h3 := F.slant_retract_punctured T 0 _ h
    rw [map_sub,map_sub,sub_eq_zero] at h3
    change F.slant 0 (Chains.push ℚ T.retract (r+2+0) (F.thom τ 0 z)) = _
    rw [F.slant_boundary,← Chains.push_boundary]
    exact h3
  rw [← h1,h2,Chains.augment_boundary]

theorem exists_thom_multiple (τ : C(Simplex n, OrientedPlane q (r+2)))
    (y : Chains ℚ (PlaneDisk τ) (r+2))
    (hy : Chains.boundary ℚ (r+1) y ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+1)) :
    ∃ (c : ℚ) (w : Chains ℚ (PlaneDisk τ) (r+2+1)),
      y - c • F.thom τ 0 (vertexChain n) - Chains.boundary ℚ (r+2) w ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2) := by
  let A := Chains.supportedComplex ℚ (PlaneDisk.punctured τ)
  have hu : A.projection.f (r+2) (F.thom τ 0 (vertexChain n)) ∈ A.quotientComplex.cycles (r+2) :=
    (Subcomplex.projection_mem_cycles _).mpr (F.thom_zero_boundary τ _)
  have hy' : A.projection.f (r+2) y ∈ A.quotientComplex.cycles (r+2) :=
    (Subcomplex.projection_mem_cycles _).mpr hy
  let a : A.quotientComplex.cycles (r+2) := ⟨_,hu⟩
  let b : A.quotientComplex.cycles (r+2) := ⟨_,hy'⟩
  let u : Relative.Homology ℚ (PlaneDisk.punctured τ) (r+2) :=
    A.quotientComplex.quotientMap (r+2) a
  let v : Relative.Homology ℚ (PlaneDisk.punctured τ) (r+2) :=
    A.quotientComplex.quotientMap (r+2) b
  let e := relativeTopEquiv τ
  have hne : e u ≠ 0 := by
    intro h
    have h0 : u = 0 := e.injective (h.trans (map_zero e).symm)
    obtain ⟨w,hw⟩ := (Subcomplex.projection_mem_boundaries _).mp
      ((Complex.cycleClass_eq_zero_iff _ hu).mp h0)
    have h1 := F.augment_eq_zero_of_thom τ (vertexChain n) w hw
    rw [vertexChain,Chains.augment_generator] at h1
    exact one_ne_zero h1
  let c := e v / e u
  have h0 : v - c • u = 0 := by
    refine e.injective ?_
    rw [map_sub,map_smul,map_zero,smul_eq_mul,div_mul_cancel₀ _ hne,sub_self]
  have h2 : b - c • a ∈ A.quotientComplex.boundariesInCycles (r+2) := by
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    change A.quotientComplex.quotientMap (r+2) (b - c • a) = 0
    rw [map_sub,map_smul]
    exact h0
  have h3 : A.projection.f (r+2) (y - c • F.thom τ 0 (vertexChain n)) ∈
      A.quotientComplex.boundaries (r+2) := by
    have e : A.projection.f (r+2) (y - c • F.thom τ 0 (vertexChain n)) = (b - c • a).1 := by
      have hm (x z : (singularComplex ℚ (PlaneDisk τ)).M (r+2)) :
          A.projection.f (r+2) (x - c • z) =
            A.projection.f (r+2) x - c • A.projection.f (r+2) z := by
        rw [map_sub,map_smul]
      exact hm y (F.thom τ 0 (vertexChain n))
    rw [e]
    exact h2
  obtain ⟨w,hw⟩ := (Subcomplex.projection_mem_boundaries _).mp h3
  exact ⟨c,w,hw⟩

def lowOp (F : FiberClass r) : ∀ j : ℕ, DiskOp q (r+2) j (j+1)
  | 0 => fun τ s => Classical.epsilon fun w =>
      Chains.generator s - Chains.boundary ℚ 0 w ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured τ) 0 ∧
      ((∀ t, s t ∈ PlaneDisk.punctured τ) →
        w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) 1)
  | j+1 => fun τ s => Classical.epsilon fun w =>
      Chains.generator s - liftDisk τ (lowOp F j) (Chains.boundary ℚ j (Chains.generator s)) -
          Chains.boundary ℚ (j+1) w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+1) ∧
      ((∀ t, s t ∈ PlaneDisk.punctured τ) →
        w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+2))

theorem model_identity {m m' : ℕ} (Q : Chains ℚ (PlaneDisk P) m →ₗ[ℚ] Chains ℚ (PlaneDisk P) m')
    (R : ∀ (τ : C(Simplex m, OrientedPlane q (r+2))),
      Chains ℚ (PlaneDisk τ) m →ₗ[ℚ] Chains ℚ (PlaneDisk τ) m')
    (hQ : ∀ (g : C(Simplex m, B)) (y : Chains ℚ (PlaneDisk (P.comp g)) m),
      Q (Chains.push ℚ (PlaneDisk.lift P g) m y) =
        Chains.push ℚ (PlaneDisk.lift P g) m' (R (P.comp g) y))
    (h : ∀ σ₀ : SingularSimplex (PlaneDisk P) m,
      R (P.comp (PlaneDisk.baseSimplex P σ₀))
          (Chains.generator (PlaneDisk.sectionSimplex P σ₀)) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured (P.comp (PlaneDisk.baseSimplex P σ₀))) m')
    (x : Chains ℚ (PlaneDisk P) m) : Q x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) m' := by
  refine chains_mem_of_generator Q (fun σ₀ => ?_) x
  rw [PlaneDisk.generator_eq_push P σ₀,hQ]
  exact PlaneDisk.push_lift_punctured P _ (h σ₀)

theorem low_zero_ext (β : DiskOp q (r+2) 0 1)
    (h : ∀ τ s, Chains.generator s - Chains.boundary ℚ 0 (β τ s) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured τ) 0)
    (x : Chains ℚ (PlaneDisk P) 0) :
    x - Chains.boundary ℚ 0 (liftDisk P β x) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) 0 := by
  refine model_identity P (LinearMap.id - (Chains.boundary ℚ 0).comp (liftDisk P β))
    (fun τ => LinearMap.id - (Chains.boundary ℚ 0).comp (liftDisk τ β)) (fun g y => ?_)
    (fun σ₀ => ?_) x
  · simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,← Chains.push_boundary,
      liftDisk_push,map_sub]
  · rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,liftDisk_section]
    exact h _ _

theorem low_succ_ext {j : ℕ} (β : DiskOp q (r+2) j (j+1)) (β' : DiskOp q (r+2) (j+1) (j+2))
    (h : ∀ τ s, Chains.generator s - liftDisk τ β (Chains.boundary ℚ j (Chains.generator s)) -
      Chains.boundary ℚ (j+1) (β' τ s) ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+1))
    (x : Chains ℚ (PlaneDisk P) (j+1)) :
    x - liftDisk P β (Chains.boundary ℚ j x) - Chains.boundary ℚ (j+1) (liftDisk P β' x) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (j+1) := by
  refine model_identity P
    (LinearMap.id - (liftDisk P β).comp (Chains.boundary ℚ j) -
      (Chains.boundary ℚ (j+1)).comp (liftDisk P β'))
    (fun τ => LinearMap.id - (liftDisk τ β).comp (Chains.boundary ℚ j) -
      (Chains.boundary ℚ (j+1)).comp (liftDisk τ β')) (fun g y => ?_) (fun σ₀ => ?_) x
  · simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,← Chains.push_boundary,
      liftDisk_push,map_sub]
  · rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,liftDisk_section]
    exact h _ _

theorem lowOp_zero_spec (τ : C(Simplex 0, OrientedPlane q (r+2)))
    (s : C(Simplex 0, PlaneDisk τ)) :
    Chains.generator s - Chains.boundary ℚ 0 (lowOp F 0 τ s) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured τ) 0 ∧
      ((∀ t, s t ∈ PlaneDisk.punctured τ) →
        lowOp F 0 τ s ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) 1) := by
  refine Classical.epsilon_spec (p := fun w : Chains ℚ (PlaneDisk τ) 1 =>
    Chains.generator s - Chains.boundary ℚ 0 w ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured τ) 0 ∧
      ((∀ t, s t ∈ PlaneDisk.punctured τ) →
        w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) 1)) ?_
  by_cases h : ∀ t, s t ∈ PlaneDisk.punctured τ
  · refine ⟨0,?_,fun _ => zero_mem _⟩
    rw [map_zero,sub_zero]
    exact Chains.generator_mem_supported h
  have := subsingleton_relative (r := r) τ 0 (by omega)
  obtain ⟨w,hw⟩ := exists_relative_boundary_zero (PlaneDisk.punctured τ) (Chains.generator s)
  exact ⟨w,hw,fun h' => (h h').elim⟩

theorem lowOp_spec (j : ℕ) (hj : j ≤ r+1) :
    (∀ (τ : C(Simplex j, OrientedPlane q (r+2))) (s : C(Simplex j, PlaneDisk τ)),
      (∀ t, s t ∈ PlaneDisk.punctured τ) →
        lowOp F j τ s ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+1)) ∧
    ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (y : Chains ℚ (PlaneDisk P) (j+1)),
      Chains.boundary ℚ j y -
        Chains.boundary ℚ j (liftDisk P (lowOp F j) (Chains.boundary ℚ j y)) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) j := by
  induction j with
  | zero =>
    refine ⟨fun τ s => (F.lowOp_zero_spec τ s).2,fun P y => ?_⟩
    exact low_zero_ext P _ (fun τ s => (F.lowOp_zero_spec τ s).1) _
  | succ j ih =>
    obtain ⟨hp,hb⟩ := ih (by omega)
    have spec (τ : C(Simplex (j+1), OrientedPlane q (r+2))) (s : C(Simplex (j+1), PlaneDisk τ)) :
        Chains.generator s -
            liftDisk τ (lowOp F j) (Chains.boundary ℚ j (Chains.generator s)) -
            Chains.boundary ℚ (j+1) (lowOp F (j+1) τ s) ∈
              Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+1) ∧
          ((∀ t, s t ∈ PlaneDisk.punctured τ) →
            lowOp F (j+1) τ s ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+2)) := by
      refine Classical.epsilon_spec (p := fun w : Chains ℚ (PlaneDisk τ) (j+2) =>
        Chains.generator s -
            liftDisk τ (lowOp F j) (Chains.boundary ℚ j (Chains.generator s)) -
            Chains.boundary ℚ (j+1) w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+1) ∧
          ((∀ t, s t ∈ PlaneDisk.punctured τ) →
            w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+2))) ?_
      by_cases h : ∀ t, s t ∈ PlaneDisk.punctured τ
      · refine ⟨0,?_,fun _ => zero_mem _⟩
        rw [map_zero,sub_zero]
        have hg : Chains.generator (R := ℚ) s ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured τ) (j+1) :=
          Chains.generator_mem_supported h
        refine sub_mem hg (liftDisk_punctured τ _ hp ?_)
        rw [Chains.boundary_generator]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
          (Chains.generator_mem_supported fun t => h _)
      have := subsingleton_relative (r := r) τ (j+1) (by omega)
      have hy : Chains.boundary ℚ j (Chains.generator s -
          liftDisk τ (lowOp F j) (Chains.boundary ℚ j (Chains.generator s))) ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured τ) j := by
        rw [map_sub]
        exact hb τ (Chains.generator s)
      obtain ⟨w,hw⟩ := exists_relative_boundary_succ (PlaneDisk.punctured τ) j _ hy
      exact ⟨w,hw,fun h' => (h h').elim⟩
    refine ⟨fun τ s => (spec τ s).2,fun P y => ?_⟩
    have h := low_succ_ext P (lowOp F j) (lowOp F (j+1)) (fun τ s => (spec τ s).1)
      (Chains.boundary ℚ (j+1) y)
    rwa [boundary_square,map_zero,sub_zero] at h

def IsCyc {B : Type} [TopologicalSpace B] : ∀ n : ℕ, Chains ℚ B n → Prop
  | 0, _ => True
  | n+1, z => Chains.boundary ℚ n z = 0

structure Stage (r q n : ℕ) where
  α : BaseOp q (r+2) (r+2+n) n
  β : DiskOp q (r+2) (r+2+n) (r+2+n+1)
  γ : C(Simplex n, OrientedPlane q (r+2)) → Chains ℚ (Simplex n) (n+1)
  δ : ∀ τ : C(Simplex n, OrientedPlane q (r+2)), Chains ℚ (PlaneDisk τ) (r+2+n+2)

structure Ready (n : ℕ) (S : Stage r q n) : Prop where
  pres : ∀ (τ : C(Simplex (r+2+n), OrientedPlane q (r+2)))
    (s : C(Simplex (r+2+n), PlaneDisk τ)), (∀ t, s t ∈ PlaneDisk.punctured τ) →
      S.α τ s = 0 ∧ S.β τ s ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1)
  onto : ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
    (x : Chains ℚ (PlaneDisk P) (r+2+n+1)),
    Chains.boundary ℚ (r+2+n) x -
      F.thom P n (liftBase P S.α (Chains.boundary ℚ (r+2+n) x)) -
      Chains.boundary ℚ (r+2+n) (liftDisk P S.β (Chains.boundary ℚ (r+2+n) x)) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n)
  bounds : ∀ (τ : C(Simplex (r+2+n+1), OrientedPlane q (r+2)))
    (s : C(Simplex (r+2+n+1), PlaneDisk τ)),
    ∃ a : Chains ℚ (Simplex (r+2+n+1)) (n+1),
      Chains.boundary ℚ n a = liftBase τ S.α (Chains.boundary ℚ (r+2+n) (Chains.generator s))
  retract : ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
    (z : Chains ℚ B n), IsCyc n z →
      z = Chains.boundary ℚ n (liftSelf P S.γ z) + liftBase P S.α (F.thom P n z)
  up : ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
    (z : Chains ℚ B n), IsCyc n z →
      Chains.boundary ℚ (r+2+n+1) (liftUp P S.δ z) - F.thom P (n+1) (liftSelf P S.γ z) +
        liftDisk P S.β (F.thom P n z) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n+1)

theorem exists_stage_zero : ∃ S : Stage r q 0, F.Ready 0 S ∧
    ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (x : Chains ℚ (PlaneDisk P) (r+2)),
      Chains.boundary ℚ (r+1) x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+1) →
        x - F.thom P 0 (liftBase P S.α x) - Chains.boundary ℚ (r+2) (liftDisk P S.β x) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2) := by
  obtain ⟨hp,hb⟩ := F.lowOp_spec (q := q) (r+1) le_rfl
  have models (τ : C(Simplex (r+2), OrientedPlane q (r+2))) (s : C(Simplex (r+2), PlaneDisk τ)) :
      ∃ (a : Chains ℚ (Simplex (r+2)) 0) (w : Chains ℚ (PlaneDisk τ) (r+2+1)),
        Chains.generator s - F.thom τ 0 a - Chains.boundary ℚ (r+2) w -
            liftDisk τ (lowOp F (r+1)) (Chains.boundary ℚ (r+1) (Chains.generator s)) ∈
              Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2) ∧
          ((∀ t, s t ∈ PlaneDisk.punctured τ) →
            a = 0 ∧ w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+1)) := by
    by_cases h : ∀ t, s t ∈ PlaneDisk.punctured τ
    · refine ⟨0,0,?_,fun _ => ⟨rfl,zero_mem _⟩⟩
      rw [map_zero,map_zero,sub_zero,sub_zero]
      have hg : Chains.generator (R := ℚ) s ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2) :=
        Chains.generator_mem_supported h
      refine sub_mem hg (liftDisk_punctured τ _ hp ?_)
      rw [Chains.boundary_generator]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
        (Chains.generator_mem_supported fun t => h _)
    have hy : Chains.boundary ℚ (r+1) (Chains.generator s -
        liftDisk τ (lowOp F (r+1)) (Chains.boundary ℚ (r+1) (Chains.generator s))) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+1) := by
      rw [map_sub]
      exact hb τ (Chains.generator s)
    obtain ⟨c,w,hw⟩ := F.exists_thom_multiple τ _ hy
    refine ⟨c • vertexChain (r+2),w,?_,fun h' => (h h').elim⟩
    rw [map_smul]
    refine (congrArg (· ∈ _) ?_).mp hw
    abel
  choose α β hαβ using models
  have ident {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (x : Chains ℚ (PlaneDisk P) (r+2)) :
      x - F.thom P 0 (liftBase P α x) - Chains.boundary ℚ (r+2) (liftDisk P β x) -
        liftDisk P (lowOp F (r+1)) (Chains.boundary ℚ (r+1) x) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2) := by
    refine model_identity P
      (LinearMap.id - (F.thom P 0).comp (liftBase P α) -
        (Chains.boundary ℚ (r+2)).comp (liftDisk P β) -
        (liftDisk P (lowOp F (r+1))).comp (Chains.boundary ℚ (r+1)))
      (fun τ => LinearMap.id - (F.thom τ 0).comp (liftBase τ α) -
        (Chains.boundary ℚ (r+2)).comp (liftDisk τ β) -
        (liftDisk τ (lowOp F (r+1))).comp (Chains.boundary ℚ (r+1)))
      (fun g y => ?_) (fun σ₀ => ?_) x
    · simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        ← Chains.push_boundary,liftDisk_push,liftBase_push,F.thom_push,map_sub]
    · rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
        LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,liftBase_section,
        liftDisk_section]
      exact (hαβ _ _).1
  have onto {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (x : Chains ℚ (PlaneDisk P) (r+2))
      (hx : Chains.boundary ℚ (r+1) x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+1)) :
      x - F.thom P 0 (liftBase P α x) - Chains.boundary ℚ (r+2) (liftDisk P β x) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2) := by
    have h := add_mem (ident P x) (liftDisk_punctured P _ hp hx)
    rwa [sub_add_cancel] at h
  have bounds (τ : C(Simplex (r+2+1), OrientedPlane q (r+2)))
      (s : C(Simplex (r+2+1), PlaneDisk τ)) :
      ∃ a : Chains ℚ (Simplex (r+2+1)) 1,
        Chains.boundary ℚ 0 a =
          liftBase τ α (Chains.boundary ℚ (r+2) (Chains.generator s)) := by
    let z := liftBase τ α (Chains.boundary ℚ (r+2) (Chains.generator s))
    have h := onto τ (Chains.boundary ℚ (r+2) (Chains.generator s)) (by
      rw [boundary_square]
      exact zero_mem _)
    have hz : Chains.augment ℚ z = 0 := by
      refine F.augment_eq_zero_of_thom τ z (Chains.generator s -
        liftDisk τ β (Chains.boundary ℚ (r+2) (Chains.generator s))) ?_
      rw [map_sub]
      refine (Submodule.neg_mem_iff _).mp ((congrArg (· ∈ _) ?_).mp h)
      change _ = -(F.thom τ 0 z - _)
      abel
    refine ⟨Endpoints.pathLift ℚ (vertex (0 : Fin (r+2+1+1))) z,?_⟩
    rw [Endpoints.boundary_pathLift,hz,zero_smul,sub_zero]
  have gam (τ : C(Simplex 0, OrientedPlane q (r+2))) :
      ∃ (g : Chains ℚ (Simplex 0) 1) (d : Chains ℚ (PlaneDisk τ) (r+2+2)),
        Chains.generator (ContinuousMap.id _) =
          Chains.boundary ℚ 0 g +
            liftBase τ α (F.thom τ 0 (Chains.generator (ContinuousMap.id _))) ∧
        Chains.boundary ℚ (r+2+1) d - F.thom τ 1 g +
          liftDisk τ β (F.thom τ 0 (Chains.generator (ContinuousMap.id _))) ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+1) := by
    let z : Chains ℚ (Simplex 0) 0 := Chains.generator (ContinuousMap.id _)
    let c := z - liftBase τ α (F.thom τ 0 z)
    have h := onto τ (F.thom τ 0 z) (F.thom_zero_boundary τ z)
    have h' : F.thom τ 0 c - Chains.boundary ℚ (r+2) (liftDisk τ β (F.thom τ 0 z)) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2) := by
      change F.thom τ 0 (z - liftBase τ α (F.thom τ 0 z)) - _ ∈ _
      rw [map_sub]
      exact h
    have hc : Chains.augment ℚ c = 0 := F.augment_eq_zero_of_thom τ c _ h'
    let g := Endpoints.pathLift ℚ (vertex (0 : Fin (0+1))) c
    have hg : Chains.boundary ℚ 0 g = c := by
      rw [Endpoints.boundary_pathLift,hc,zero_smul,sub_zero]
    have := subsingleton_relative (r := r) τ (r+2+1) (by omega)
    have hy : Chains.boundary ℚ (r+2) (F.thom τ 1 g - liftDisk τ β (F.thom τ 0 z)) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2) := by
      have h1 := F.thom_boundary τ 0 g
      rw [hg] at h1
      rw [map_sub]
      refine (congrArg (· ∈ _) ?_).mp (add_mem h1 h')
      change (Chains.boundary ℚ (r+2) (F.thom τ 1 g) - F.thom τ 0 c) + (F.thom τ 0 c - _) = _
      abel
    obtain ⟨d,hd⟩ := exists_relative_boundary_succ (PlaneDisk.punctured τ) (r+2) _ hy
    refine ⟨g,d,?_,?_⟩
    · rw [hg]
      exact (sub_add_cancel _ _).symm
    · refine (Submodule.neg_mem_iff _).mp ((congrArg (· ∈ _) ?_).mp hd)
      change (F.thom τ 1 g - _ - _ : Chains ℚ (PlaneDisk τ) (r+2+1)) = -(_ - F.thom τ 1 g + _)
      abel
  choose γ δ hγδ using gam
  refine ⟨⟨α,β,γ,δ⟩,⟨fun τ s h => (hαβ τ s).2 h,fun P x => ?_,bounds,fun P z _ => ?_,
    fun P z _ => ?_⟩,onto⟩
  · exact onto P _ (by
      rw [boundary_square]
      exact zero_mem _)
  · refine DFunLike.congr_fun (show (LinearMap.id : Chains ℚ _ 0 →ₗ[ℚ] _) =
      (Chains.boundary ℚ 0).comp (liftSelf P γ) + (liftBase P α).comp (F.thom P 0) from
        Chains.hom_ext fun σ₀ => ?_) z
    have e : (Chains.generator σ₀ : Chains ℚ _ 0) =
        Chains.push ℚ σ₀ 0 (Chains.generator (ContinuousMap.id _)) := by
      rw [Chains.push_generator,ContinuousMap.comp_id]
    rw [LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,e,
      liftSelf_push,F.thom_push,liftBase_push,liftSelf_id,← Chains.push_boundary,← map_add]
    exact congrArg _ (hγδ _).1
  · refine model_base P
      ((Chains.boundary ℚ (r+2+1)).comp (liftUp P δ) - (F.thom P 1).comp (liftSelf P γ) +
        (liftDisk P β).comp (F.thom P 0))
      (fun τ => (Chains.boundary ℚ (r+2+1)).comp (liftUp τ δ) -
        (F.thom τ 1).comp (liftSelf τ γ) + (liftDisk τ β).comp (F.thom τ 0))
      (fun g y => ?_) (fun σ₀ => ?_) z
    · simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,liftUp_push,
        liftSelf_push,F.thom_push,liftDisk_push,← Chains.push_boundary,map_sub,map_add]
    · rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,liftUp_id,liftSelf_id]
      exact (hγδ _).2

theorem exists_stage_succ {n : ℕ} (S : Stage r q n) (h : F.Ready n S) :
    ∃ S' : Stage r q (n+1), F.Ready (n+1) S' ∧
      (∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
        (x : Chains ℚ (PlaneDisk P) (r+2+n+1)),
        Chains.boundary ℚ n (liftBase P S'.α x) =
          liftBase P S.α (Chains.boundary ℚ (r+2+n) x)) ∧
      ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
        (x : Chains ℚ (PlaneDisk P) (r+2+n+1)),
        Chains.boundary ℚ (r+2+n) x ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n) →
          x - F.thom P (n+1) (liftBase P S'.α x) -
              Chains.boundary ℚ (r+2+n+1) (liftDisk P S'.β x) ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n+1) := by
  have hpα : ∀ τ s, (∀ t, s t ∈ PlaneDisk.punctured τ) → S.α τ s = 0 :=
    fun τ s hs => (h.pres τ s hs).1
  have hpβ : ∀ τ s, (∀ t, s t ∈ PlaneDisk.punctured τ) →
      S.β τ s ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1) :=
    fun τ s hs => (h.pres τ s hs).2
  have tp {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
      (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (c : Chains ℚ B' (n+1)) :
      F.thom P (n+1) (Chains.push ℚ g (n+1) c) =
        Chains.push ℚ (PlaneDisk.lift P g) (r+2+n+1) (F.thom (P.comp g) (n+1) c) :=
    F.thom_push P g (n+1) c
  have tq {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
      (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (c : Chains ℚ B' (n+2)) :
      F.thom P (n+2) (Chains.push ℚ g (n+2) c) =
        Chains.push ℚ (PlaneDisk.lift P g) (r+2+n+1+1) (F.thom (P.comp g) (n+2) c) :=
    F.thom_push P g (n+2) c
  have models (τ : C(Simplex (r+2+n+1), OrientedPlane q (r+2)))
      (s : C(Simplex (r+2+n+1), PlaneDisk τ)) :
      ∃ (a : Chains ℚ (Simplex (r+2+n+1)) (n+1))
        (w : Chains ℚ (PlaneDisk τ) (r+2+n+1+1)),
        Chains.boundary ℚ n a =
            liftBase τ S.α (Chains.boundary ℚ (r+2+n) (Chains.generator s)) ∧
        Chains.generator s - F.thom τ (n+1) a - Chains.boundary ℚ (r+2+n+1) w -
            liftDisk τ S.β (Chains.boundary ℚ (r+2+n) (Chains.generator s)) ∈
              Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1) ∧
          ((∀ t, s t ∈ PlaneDisk.punctured τ) →
            a = 0 ∧ w ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1+1)) := by
    by_cases hs : ∀ t, s t ∈ PlaneDisk.punctured τ
    · have hg : Chains.generator (R := ℚ) s ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1) :=
        Chains.generator_mem_supported hs
      have hdg : Chains.boundary ℚ (r+2+n) (Chains.generator s) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n) := by
        rw [Chains.boundary_generator]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
          (Chains.generator_mem_supported fun t => hs _)
      refine ⟨0,0,?_,?_,fun _ => ⟨rfl,zero_mem _⟩⟩
      · rw [map_zero,liftBase_punctured τ _ hpα hdg]
      · rw [map_zero,map_zero,sub_zero,sub_zero]
        exact sub_mem hg (liftDisk_punctured τ _ hpβ hdg)
    obtain ⟨a,ha⟩ := h.bounds τ s
    have := subsingleton_relative (r := r) τ (r+2+n+1) (by omega)
    have hy : Chains.boundary ℚ (r+2+n) (Chains.generator s - F.thom τ (n+1) a -
        liftDisk τ S.β (Chains.boundary ℚ (r+2+n) (Chains.generator s))) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n) := by
      have h1 := F.thom_boundary τ n a
      rw [ha] at h1
      have h2 := h.onto τ (Chains.generator s)
      rw [map_sub,map_sub]
      refine (congrArg (· ∈ _) ?_).mp (sub_mem h2 h1)
      abel
    obtain ⟨w,hw⟩ := exists_relative_boundary_succ (PlaneDisk.punctured τ) (r+2+n) _ hy
    refine ⟨a,w,ha,?_,fun h' => (hs h').elim⟩
    refine (congrArg (· ∈ _) ?_).mp hw
    abel
  choose α β hαβ using models
  have chain {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (x : Chains ℚ (PlaneDisk P) (r+2+n+1)) :
      Chains.boundary ℚ n (liftBase P α x) =
        liftBase P S.α (Chains.boundary ℚ (r+2+n) x) := by
    refine DFunLike.congr_fun (show (Chains.boundary ℚ n).comp (liftBase P α) =
      (liftBase P S.α).comp (Chains.boundary ℚ (r+2+n)) from Chains.hom_ext fun σ₀ => ?_) x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,PlaneDisk.generator_eq_push P σ₀,
      liftBase_push,← Chains.push_boundary,← Chains.push_boundary,liftBase_push,liftBase_section]
    exact congrArg _ (hαβ _ _).1
  have ident {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (x : Chains ℚ (PlaneDisk P) (r+2+n+1)) :
      x - F.thom P (n+1) (liftBase P α x) - Chains.boundary ℚ (r+2+n+1) (liftDisk P β x) -
        liftDisk P S.β (Chains.boundary ℚ (r+2+n) x) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n+1) := by
    refine model_identity P
      (LinearMap.id - (F.thom P (n+1)).comp (liftBase P α) -
        (Chains.boundary ℚ (r+2+n+1)).comp (liftDisk P β) -
        (liftDisk P S.β).comp (Chains.boundary ℚ (r+2+n)))
      (fun τ => LinearMap.id - (F.thom τ (n+1)).comp (liftBase τ α) -
        (Chains.boundary ℚ (r+2+n+1)).comp (liftDisk τ β) -
        (liftDisk τ S.β).comp (Chains.boundary ℚ (r+2+n)))
      (fun g y => ?_) (fun σ₀ => ?_) x
    · simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        ← Chains.push_boundary,liftDisk_push,liftBase_push,tp,map_sub]
    · rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
        LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,liftBase_section,
        liftDisk_section]
      exact (hαβ _ _).2.1
  have onto {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
      (x : Chains ℚ (PlaneDisk P) (r+2+n+1))
      (hx : Chains.boundary ℚ (r+2+n) x ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n)) :
      x - F.thom P (n+1) (liftBase P α x) - Chains.boundary ℚ (r+2+n+1) (liftDisk P β x) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n+1) := by
    have h1 := add_mem (ident P x) (liftDisk_punctured P _ hpβ hx)
    rwa [sub_add_cancel] at h1
  have bounds (τ : C(Simplex (r+2+n+1+1), OrientedPlane q (r+2)))
      (s : C(Simplex (r+2+n+1+1), PlaneDisk τ)) :
      ∃ a : Chains ℚ (Simplex (r+2+n+1+1)) (n+2),
        Chains.boundary ℚ (n+1) a =
          liftBase τ α (Chains.boundary ℚ (r+2+n+1) (Chains.generator s)) := by
    have : ContractibleSpace (Simplex (r+2+n+1+1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (r+2+n+1+1+1))).contractibleSpace
        ⟨_,(vertex (0 : Fin (r+2+n+1+1+1))).2⟩
    refine exists_boundary_of_subsingleton (n := n)
      (Chains.subsingleton_of_contractible ℚ (X := Simplex (r+2+n+1+1)) n) _ ?_
    rw [chain,boundary_square,map_zero]
  have gam (τ : C(Simplex (n+1), OrientedPlane q (r+2))) :
      ∃ (g : Chains ℚ (Simplex (n+1)) (n+2)) (d : Chains ℚ (PlaneDisk τ) (r+2+n+1+2)),
        Chains.generator (ContinuousMap.id _) =
          Chains.boundary ℚ (n+1) g +
            liftBase τ α (F.thom τ (n+1) (Chains.generator (ContinuousMap.id _))) +
            liftSelf τ S.γ (Chains.boundary ℚ n (Chains.generator (ContinuousMap.id _))) ∧
        Chains.boundary ℚ (r+2+n+1+1) d - F.thom τ (n+2) g +
          liftDisk τ β (F.thom τ (n+1) (Chains.generator (ContinuousMap.id _))) -
          liftUp τ S.δ (Chains.boundary ℚ n (Chains.generator (ContinuousMap.id _))) ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1+1) := by
    let z : Chains ℚ (Simplex (n+1)) (n+1) := Chains.generator (ContinuousMap.id _)
    let dz := Chains.boundary ℚ n z
    have hdz : IsCyc n dz := by
      cases n with
      | zero => trivial
      | succ m => exact boundary_square _
    have h3 := h.retract τ dz hdz
    have h4 := h.up τ dz hdz
    let c := z - liftBase τ α (F.thom τ (n+1) z) - liftSelf τ S.γ dz
    have htd := F.thom_boundary τ n z
    have hc : Chains.boundary ℚ n c = 0 := by
      have h5 : liftBase τ S.α (Chains.boundary ℚ (r+2+n) (F.thom τ (n+1) z)) =
          liftBase τ S.α (F.thom τ n dz) := by
        rw [← sub_eq_zero,← map_sub]
        exact liftBase_punctured τ _ hpα htd
      change Chains.boundary ℚ n (z - liftBase τ α (F.thom τ (n+1) z) -
        liftSelf τ S.γ dz) = 0
      rw [map_sub,map_sub,chain,h5]
      change dz - liftBase τ S.α (F.thom τ n dz) -
        Chains.boundary ℚ n (liftSelf τ S.γ dz) = 0
      rw [sub_sub,sub_eq_zero]
      exact h3.trans (add_comm _ _)
    have : ContractibleSpace (Simplex (n+1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1+1))).contractibleSpace
        ⟨_,(vertex (0 : Fin (n+1+1))).2⟩
    obtain ⟨g,hg⟩ := exists_boundary_of_subsingleton (n := n)
      (Chains.subsingleton_of_contractible ℚ (X := Simplex (n+1)) n) c hc
    have := subsingleton_relative (r := r) τ (r+2+n+1+1) (by omega)
    have hy : Chains.boundary ℚ (r+2+n+1) (F.thom τ (n+2) g - liftDisk τ β (F.thom τ (n+1) z) +
        liftUp τ S.δ dz) ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1) := by
      have h1 : Chains.boundary ℚ (r+2+n+1) (F.thom τ (n+2) g) - F.thom τ (n+1) c ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1) := by
        have h := F.thom_boundary τ (n+1) g
        rw [hg] at h
        exact h
      have h2 := ident τ (F.thom τ (n+1) z)
      have h6 : liftDisk τ S.β (Chains.boundary ℚ (r+2+n) (F.thom τ (n+1) z)) -
          liftDisk τ S.β (F.thom τ n dz) ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured τ) (r+2+n+1) := by
        rw [← map_sub]
        exact liftDisk_punctured τ _ hpβ htd
      have h7 := add_mem (add_mem (add_mem h1 h2) h6) h4
      rw [map_add,map_sub]
      refine (congrArg (· ∈ _) ?_).mp h7
      have ec : F.thom τ (n+1) c = F.thom τ (n+1) z -
          F.thom τ (n+1) (liftBase τ α (F.thom τ (n+1) z)) -
          F.thom τ (n+1) (liftSelf τ S.γ dz) := by
        change F.thom τ (n+1) (z - liftBase τ α (F.thom τ (n+1) z) - liftSelf τ S.γ dz) = _
        rw [map_sub,map_sub]
      rw [ec]
      abel
    obtain ⟨d,hd⟩ := exists_relative_boundary_succ (PlaneDisk.punctured τ) (r+2+n+1) _ hy
    refine ⟨g,d,?_,?_⟩
    · rw [hg]
      change z = z - liftBase τ α (F.thom τ (n+1) z) - liftSelf τ S.γ dz +
        liftBase τ α (F.thom τ (n+1) z) + liftSelf τ S.γ dz
      abel
    · refine (Submodule.neg_mem_iff _).mp ((congrArg (· ∈ _) ?_).mp hd)
      change (F.thom τ (n+2) g - liftDisk τ β (F.thom τ (n+1) z) + liftUp τ S.δ dz -
          Chains.boundary ℚ (r+2+n+1+1) d : Chains ℚ (PlaneDisk τ) (r+2+n+1+1)) =
        -(Chains.boundary ℚ (r+2+n+1+1) d - F.thom τ (n+2) g +
          liftDisk τ β (F.thom τ (n+1) z) - liftUp τ S.δ dz)
      abel
  choose γ δ hγδ using gam
  refine ⟨⟨α,β,γ,δ⟩,⟨fun τ s hs => (hαβ τ s).2.2 hs,fun P x => ?_,bounds,fun P z hz => ?_,
    fun P z hz => ?_⟩,chain,onto⟩
  · exact onto P _ ((congrArg (· ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n))
      (boundary_square (R := ℚ) (n := r+2+n) x)).mpr (zero_mem _))
  · have key : z = Chains.boundary ℚ (n+1) (liftSelf P γ z) +
        liftBase P α (F.thom P (n+1) z) + liftSelf P S.γ (Chains.boundary ℚ n z) := by
      refine DFunLike.congr_fun (show (LinearMap.id : Chains ℚ _ (n+1) →ₗ[ℚ] _) =
        (Chains.boundary ℚ (n+1)).comp (liftSelf P γ) + (liftBase P α).comp (F.thom P (n+1)) +
          (liftSelf P S.γ).comp (Chains.boundary ℚ n) from Chains.hom_ext fun σ₀ => ?_) z
      have e : (Chains.generator σ₀ : Chains ℚ _ (n+1)) =
          Chains.push ℚ σ₀ (n+1) (Chains.generator (ContinuousMap.id _)) := by
        rw [Chains.push_generator,ContinuousMap.comp_id]
      rw [LinearMap.id_apply,LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,
        LinearMap.comp_apply,LinearMap.comp_apply,e,liftSelf_push,tp,liftBase_push,
        ← Chains.push_boundary,← Chains.push_boundary,liftSelf_push,liftSelf_id,← map_add,
        ← map_add]
      exact congrArg _ (hγδ _).1
    rw [show Chains.boundary ℚ n z = 0 from hz,map_zero,add_zero] at key
    exact key
  · have key : Chains.boundary ℚ (r+2+n+1+1) (liftUp P δ z) - F.thom P (n+2) (liftSelf P γ z) +
        liftDisk P β (F.thom P (n+1) z) - liftUp P S.δ (Chains.boundary ℚ n z) ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n+1+1) := by
      refine model_base P
        ((Chains.boundary ℚ (r+2+n+1+1)).comp (liftUp P δ) -
          (F.thom P (n+2)).comp (liftSelf P γ) + (liftDisk P β).comp (F.thom P (n+1)) -
          (liftUp P S.δ).comp (Chains.boundary ℚ n))
        (fun τ => (Chains.boundary ℚ (r+2+n+1+1)).comp (liftUp τ δ) -
          (F.thom τ (n+2)).comp (liftSelf τ γ) + (liftDisk τ β).comp (F.thom τ (n+1)) -
          (liftUp τ S.δ).comp (Chains.boundary ℚ n))
        (fun g y => ?_) (fun σ₀ => ?_) z
      · simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,liftUp_push,
          liftSelf_push,tp,tq,liftDisk_push,← Chains.push_boundary,map_sub,map_add]
      · rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
          LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,liftUp_id,liftSelf_id]
        exact (hγδ _).2
    rwa [show Chains.boundary ℚ n z = 0 from hz,map_zero,sub_zero] at key

theorem exists_stage (n : ℕ) : ∃ S : Stage r q n, F.Ready n S := by
  induction n with
  | zero =>
    obtain ⟨S,h,-⟩ := F.exists_stage_zero (q := q)
    exact ⟨S,h⟩
  | succ n ih =>
    obtain ⟨S,h⟩ := ih
    obtain ⟨S',h',-,-⟩ := F.exists_stage_succ S h
    exact ⟨S',h'⟩

theorem thom_surjective_zero (x : Chains ℚ (PlaneDisk P) (r+2))
    (hx : Chains.boundary ℚ (r+1) x ∈ Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+1)) :
    ∃ z w, x - F.thom P 0 z - Chains.boundary ℚ (r+2) w ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2) := by
  obtain ⟨S,-,h⟩ := F.exists_stage_zero (q := q)
  exact ⟨_,_,h P x hx⟩

theorem thom_surjective_succ (n : ℕ) (x : Chains ℚ (PlaneDisk P) (r+2+n+1))
    (hx : Chains.boundary ℚ (r+2+n) x ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n)) :
    ∃ z : Chains ℚ B (n+1), Chains.boundary ℚ n z = 0 ∧ ∃ w,
      x - F.thom P (n+1) z - Chains.boundary ℚ (r+2+n+1) w ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n+1) := by
  obtain ⟨S,h⟩ := F.exists_stage (q := q) n
  obtain ⟨S',-,hc,ho⟩ := F.exists_stage_succ S h
  refine ⟨liftBase P S'.α x,?_,liftDisk P S'.β x,ho P x hx⟩
  rw [hc]
  exact liftBase_punctured P _ (fun τ s hs => (h.pres τ s hs).1) hx

theorem thom_injective (n : ℕ) (z : Chains ℚ B n) (hz : IsCyc n z)
    (w : Chains ℚ (PlaneDisk P) (r+2+n+1))
    (hw : F.thom P n z - Chains.boundary ℚ (r+2+n) w ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n)) :
    ∃ v, Chains.boundary ℚ n v = z := by
  obtain ⟨S,h⟩ := F.exists_stage (q := q) n
  obtain ⟨S',-,hc,-⟩ := F.exists_stage_succ S h
  refine ⟨liftSelf P S.γ z + liftBase P S'.α w,?_⟩
  have e : liftBase P S.α (F.thom P n z) =
      liftBase P S.α (Chains.boundary ℚ (r+2+n) w) := by
    rw [← sub_eq_zero,← map_sub]
    exact liftBase_punctured P _ (fun τ s hs => (h.pres τ s hs).1) hw
  rw [map_add,hc,← e]
  exact (h.retract P z hz).symm

end FiberClass

theorem exists_supported_bounding {X : Type} [TopologicalSpace X] (V : Set X)
    [ContractibleSpace V] (n : ℕ) (c : Chains ℚ X (n+1))
    (hc : c ∈ Chains.supportedIn ℚ V (n+1)) (hd : Chains.boundary ℚ n c = 0) :
    ∃ w ∈ Chains.supportedIn ℚ V (n+2), Chains.boundary ℚ (n+1) w = c := by
  have : Subsingleton (Homology ℚ V (n+1)) := Chains.subsingleton_of_contractible ℚ (X := V) n
  have : Subsingleton ((Chains.supportedComplex ℚ V).complex.Homology (n+1)) :=
    (Relative.subspaceEquiv ℚ V (n+1)).symm.injective.subsingleton
  have h := (Complex.subsingleton_homology_iff (Chains.supportedComplex ℚ V).complex (n+1)).mp
    this
  have hz : (⟨c,hc⟩ : (Chains.supportedComplex ℚ V).complex.M (n+1)) ∈
      (Chains.supportedComplex ℚ V).complex.cycles (n+1) :=
    (Complex.mem_cycles_succ ..).mpr (Subtype.ext hd)
  obtain ⟨w,hw⟩ := h hz
  exact ⟨w.1,w.2,congrArg Subtype.val hw⟩

theorem bijective_relative_projection {X : Type} [TopologicalSpace X] (V : Set X)
    [ContractibleSpace V] (m : ℕ) (hm : 2 ≤ m) :
    Bijective ((Chains.supportedComplex ℚ V).projection.homologyMap m) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  let A := Chains.supportedComplex ℚ V
  constructor
  · refine (ChainMap.injective_iff _ _).mpr fun x hx hb => ?_
    change Chains ℚ X (k+2) at x
    obtain ⟨w,hw⟩ := (Subcomplex.projection_mem_boundaries _).mp hb
    change Chains ℚ X (k+2+1) at w
    change x - Chains.boundary ℚ (k+2) w ∈ Chains.supportedIn ℚ V (k+2) at hw
    have hx' : Chains.boundary ℚ (k+1) x = 0 := (Complex.mem_cycles_succ ..).mp hx
    obtain ⟨c,-,hc⟩ := exists_supported_bounding V (k+1) _ hw (by
      rw [map_sub,hx',boundary_square,sub_zero])
    refine ⟨(w + c : Chains ℚ X (k+3)),?_⟩
    change Chains.boundary ℚ (k+2) (w+c) = x
    rw [map_add,hc,add_sub_cancel]
  · refine (ChainMap.surjective_iff _ _).mpr fun y hy => ?_
    obtain ⟨x,rfl⟩ := A.shortExact.surjective (k+2) y
    change Chains ℚ X (k+2) at x
    have hx : Chains.boundary ℚ (k+1) x ∈ Chains.supportedIn ℚ V (k+1) :=
      (Subcomplex.projection_mem_cycles _).mp hy
    obtain ⟨c,hc,hd⟩ := exists_supported_bounding V k _ hx (boundary_square _)
    refine ⟨(x - c : Chains ℚ X (k+2)),(Complex.mem_cycles_succ ..).mpr ?_,?_⟩
    · change Chains.boundary ℚ (k+1) (x-c) = 0
      rw [map_sub,hd,sub_self]
    · refine (Subcomplex.projection_mem_boundaries _).mpr ⟨0,?_⟩
      have e : (x - c - x - Chains.boundary ℚ (k+2) 0 : Chains ℚ X (k+2)) = -c := by
        rw [map_zero]
        abel
      exact (congrArg (· ∈ Chains.supportedIn ℚ V (k+2)) e).mpr (neg_mem hc)

theorem quasiIso_excision {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (U : Set X) (V : Set Y) (hV : IsOpen V) (hf : Topology.IsOpenEmbedding f)
    (hc : range f ∪ V = univ) (hU : f ⁻¹' V = U) (hm : MapsTo f U V) :
    (Relative.inducedMap ℚ U V f hm).QuasiIso := by
  subst hU
  exact Relative.excision ℚ f hV hf hc

namespace ThomSpace

variable {q k : ℕ} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

def bundleMap {B : Type} [TopologicalSpace B] (γ : C(B, OrientedPlane q k)) (f : C(B, Y)) :
    C(PlaneDisk γ, ThomSpace q k Y) :=
  ⟨fun p => point (γ p.1.1) p.1.2 (f p.1.1),
    continuous_point (γ.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val)
      (f.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩

theorem bundleMap_height {B : Type} [TopologicalSpace B] (γ : C(B, OrientedPlane q k))
    (f : C(B, Y)) (p : PlaneDisk γ) : height (bundleMap γ f p) = ‖p.1.2‖ :=
  (exists_point p.2.1 p.2.2.le (f p.1.1)).1

theorem bundleMap_punctured {B : Type} [TopologicalSpace B] (γ : C(B, OrientedPlane q k))
    (f : C(B, Y)) :
    MapsTo (bundleMap γ f) (PlaneDisk.punctured γ) {t | 0 < height t} := by
  intro p hp
  change 0 < height (bundleMap γ f p)
  rw [bundleMap_height]
  exact norm_pos_iff.mpr hp

def universalDisk (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    C(PlaneDisk (ContinuousMap.fst : C(OrientedPlane q k × Y, OrientedPlane q k)),
      ThomSpace q k Y) :=
  bundleMap ContinuousMap.fst ContinuousMap.snd

theorem preimage_universalDisk :
    universalDisk q k Y ⁻¹' {t | 0 < height t} =
      PlaneDisk.punctured (ContinuousMap.fst : C(OrientedPlane q k × Y, OrientedPlane q k)) := by
  ext p
  change 0 < height (universalDisk q k Y p) ↔ p.1.2 ≠ 0
  rw [universalDisk,bundleMap_height]
  exact norm_pos_iff

omit [TopologicalSpace Y] in
theorem point_plane_vector_label [Nonempty Y] (t : {t : ThomSpace q k Y // height t < 1}) :
    point (plane t) (vector t.1) (label t.1) = t.1 := by
  obtain ⟨t,ht⟩ := t
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change height (mk a) < 1 at ht
  have ha := not_isBase_of_height_lt ht
  rcases a with ⟨⟨⟨A,w⟩,hA,hw⟩,y⟩ | u
  swap
  · exact (ha trivial).elim
  have e1 : plane ⟨mk (.inl (⟨(A,w),hA,hw⟩,y)),ht⟩ = Quotient.mk _ (⟨A,hA⟩ : Frame q k) :=
    plane_eq_of_eq_some (plane?_mk_of_not_isBase ha)
  have e2 : vector (mk (.inl (⟨(A,w),hA,hw⟩,y)) : ThomSpace q k Y) = frameMap A w :=
    vector_mk_of_not_isBase ha
  have e3 : label (mk (.inl (⟨(A,w),hA,hw⟩,y)) : ThomSpace q k Y) = y :=
    label_mk_of_not_isBase ha
  refine Eq.trans (congr (congr (congrArg point e1) e2) e3) ?_
  have e4 : point (Quotient.mk _ (⟨A,hA⟩ : Frame q k)) (frameMap A w) y =
      mk (pointRep ⟨A,hA⟩ (frameMap A w) y) := rfl
  have hn : ‖frameMap A w‖ ≤ 1 := (norm_frameMap hA w).trans_le hw
  have hc := (norm_clampToBall_frameMap (A := ⟨A,hA⟩) (frameProjection_frameMap hA w) hn).1
  refine e4.trans (Quotient.sound (Or.inr ⟨⟨1,one_mem _,(Matrix.mul_one _).symm⟩,?_,rfl⟩))
  change frameMap A w = frameMap A (clampToBall (frameMap A.transpose (frameMap A w)))
  rw [hc]
  exact (frameProjection_frameMap hA w).symm

theorem isOpenEmbedding_universalDisk : Topology.IsOpenEmbedding (universalDisk q k Y) := by
  rcases isEmpty_or_nonempty Y with h | h
  · have : IsEmpty (PlaneDisk (ContinuousMap.fst :
        C(OrientedPlane q k × Y, OrientedPlane q k))) := ⟨fun p => h.false p.1.1.2⟩
    exact .of_isEmpty _
  let P : C(OrientedPlane q k × Y, OrientedPlane q k) := ContinuousMap.fst
  have hlt (p : PlaneDisk P) : height (universalDisk q k Y p) < 1 := by
    rw [universalDisk,bundleMap_height]
    exact p.2.2
  let e : PlaneDisk P ≃ₜ {t : ThomSpace q k Y // height t < 1} :=
    { toFun := fun p => ⟨universalDisk q k Y p,hlt p⟩
      invFun := fun t => ⟨((plane t,label t.1),vector t.1),by
        have h := data_of_height_lt t.2
        refine ⟨?_,by rw [h.2.2.2.2]; exact t.2⟩
        change (plane t).projection (vector t.1) = vector t.1
        rw [projection_plane]
        exact h.2.2.2.1⟩
      left_inv := fun p => by
        have h := exists_point p.2.1 p.2.2.le p.1.1.2
        refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
        · exact plane_point p.2.1 _ (hlt p)
        · exact h.2.2.2 p.2.2
        · exact (h.2.2.1 p.2.2).2
      right_inv := fun t => Subtype.ext (point_plane_vector_label t)
      continuous_toFun := (universalDisk q k Y).continuous.subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ((continuous_plane.prodMk ?_).prodMk ?_) _
        · exact continuousOn_label.comp_continuous continuous_subtype_val fun t => t.2
        · exact continuousOn_vector.comp_continuous continuous_subtype_val fun t => t.2 }
  exact isOpen_height_lt.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem range_universalDisk_union :
    range (universalDisk q k Y) ∪ {t | 0 < height t} = univ := by
  refine eq_univ_of_forall fun t => ?_
  by_cases ht : height t < 1
  swap
  · exact Or.inr (lt_of_lt_of_le zero_lt_one (not_lt.mp ht))
  have : Nonempty Y := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep t
    have ha := not_isBase_of_height_lt ht
    rcases a with p | u
    · exact ⟨p.2⟩
    · exact (ha trivial).elim
  have h := data_of_height_lt ht
  refine Or.inl ⟨⟨((plane ⟨t,ht⟩,label t),vector t),?_,by rw [h.2.2.2.2]; exact ht⟩,
    point_plane_vector_label ⟨t,ht⟩⟩
  change (plane ⟨t,ht⟩).projection (vector t) = vector t
  rw [projection_plane]
  exact h.2.2.2.1

theorem map_point (g : C(Y, Y')) (h : OrientedPlane q k) (v : EuclideanSpace ℝ (Fin q))
    (y : Y) : map g (point h v y) = point h v (g y) := by
  obtain ⟨A,rfl⟩ := Quotient.exists_rep h
  rfl

theorem map_comp_universalDisk (g : C(Y, Y')) :
    (map g).comp (universalDisk q k Y) =
      (universalDisk q k Y').comp (PlaneDisk.lift
        (ContinuousMap.fst : C(OrientedPlane q k × Y', OrientedPlane q k))
        ((ContinuousMap.id _).prodMap g)) :=
  ContinuousMap.ext fun p => map_point g p.1.1.1 p.1.2 p.1.1.2

end ThomSpace

namespace FiberClass

variable {r q : ℕ} (F : FiberClass r) {B : Type} [TopologicalSpace B]
  (P : C(B, OrientedPlane q (r+2)))

theorem thom_cycle (n : ℕ) (z : Chains ℚ B n) (hz : z ∈ (singularComplex ℚ B).cycles n) :
    (Chains.supportedComplex ℚ (PlaneDisk.punctured P)).projection.f (r+2+n) (F.thom P n z) ∈
      (Chains.supportedComplex ℚ (PlaneDisk.punctured P)).quotientComplex.cycles (r+2+n) := by
  cases n with
  | zero => exact (Subcomplex.projection_mem_cycles _).mpr (F.thom_zero_boundary P z)
  | succ n =>
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    have h := F.thom_boundary P n z
    have hz' : Chains.boundary ℚ n z = 0 := (Complex.mem_cycles_succ ..).mp hz
    rw [hz',map_zero,sub_zero] at h
    exact h

def thomCycles (n : ℕ) : (singularComplex ℚ B).cycles n →ₗ[ℚ]
    Relative.Homology ℚ (PlaneDisk.punctured P) (r+2+n) :=
  let A := Chains.supportedComplex ℚ (PlaneDisk.punctured P)
  let f : (singularComplex ℚ B).M n →ₗ[ℚ] A.quotientComplex.M (r+2+n) :=
    (A.projection.f (r+2+n)).comp (F.thom P n)
  (A.quotientComplex.quotientMap (r+2+n)).comp
    (f.restrict (p := (singularComplex ℚ B).cycles n)
      (q := A.quotientComplex.cycles (r+2+n)) fun z hz => F.thom_cycle P n z hz)

def thomRelative (n : ℕ) : Homology ℚ B n →ₗ[ℚ]
    Relative.Homology ℚ (PlaneDisk.punctured P) (r+2+n) :=
  Submodule.liftQ _ (F.thomCycles P n) fun z hz => by
    obtain ⟨v,hv⟩ := hz
    change Chains ℚ B (n+1) at v
    have hv' : Chains.boundary ℚ n v = z.1 := hv
    refine LinearMap.mem_ker.mpr ((Complex.cycleClass_eq_zero_iff _
      (F.thom_cycle P n z.1 z.2)).mpr ?_)
    refine (Subcomplex.projection_mem_boundaries _).mpr ⟨F.thom P (n+1) v,?_⟩
    have h := F.thom_boundary P n v
    rw [hv'] at h
    exact (Submodule.neg_mem_iff _).mp ((congrArg (· ∈ Chains.supportedIn ℚ
      (PlaneDisk.punctured P) (r+2+n)) (neg_sub _ _)).mpr h)

theorem bijective_thomRelative (n : ℕ) : Bijective (F.thomRelative P n) := by
  let A := Chains.supportedComplex ℚ (PlaneDisk.punctured P)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z,hz,rfl⟩ := (singularComplex ℚ B).exists_representative n x
    have h0 : A.quotientComplex.cycleClass _ (F.thom_cycle P n z hz) = 0 := hx
    obtain ⟨w,hw⟩ := (Subcomplex.projection_mem_boundaries _).mp
      ((Complex.cycleClass_eq_zero_iff _ _).mp h0)
    refine (Complex.cycleClass_eq_zero_iff _ hz).mpr ?_
    have hc : FiberClass.IsCyc n z := by
      cases n with
      | zero => trivial
      | succ m => exact (Complex.mem_cycles_succ ..).mp hz
    exact F.thom_injective P n z hc w hw
  · intro y
    obtain ⟨c,hc,rfl⟩ := A.quotientComplex.exists_representative (r+2+n) y
    obtain ⟨x,rfl⟩ := A.shortExact.surjective (r+2+n) c
    change Chains ℚ (PlaneDisk P) (r+2+n) at x
    have key : ∃ z : Chains ℚ B n, z ∈ (singularComplex ℚ B).cycles n ∧
        ∃ w, x - F.thom P n z - Chains.boundary ℚ (r+2+n) w ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured P) (r+2+n) := by
      cases n with
      | zero =>
        obtain ⟨z,w,h⟩ := F.thom_surjective_zero P x
          ((Subcomplex.projection_mem_cycles (A := A) (n := r+1)).mp hc)
        exact ⟨z,Complex.mem_cycles_zero _ _,w,h⟩
      | succ n =>
        obtain ⟨z,hz,w,h⟩ := F.thom_surjective_succ P n x
          ((Subcomplex.projection_mem_cycles (A := A) (n := r+2+n)).mp hc)
        exact ⟨z,(Complex.mem_cycles_succ ..).mpr hz,w,h⟩
    obtain ⟨z,hz,w,h⟩ := key
    refine ⟨(singularComplex ℚ B).cycleClass z hz,?_⟩
    change A.quotientComplex.cycleClass _ (F.thom_cycle P n z hz) =
      A.quotientComplex.cycleClass _ hc
    refine (Complex.cycleClass_eq_iff _ _ _).mpr ?_
    refine (Subcomplex.projection_mem_boundaries _).mpr ⟨-w,?_⟩
    refine (Submodule.neg_mem_iff _).mp ((congrArg (· ∈ Chains.supportedIn ℚ
      (PlaneDisk.punctured P) (r+2+n)) ?_).mp h)
    change x - F.thom P n z - Chains.boundary ℚ (r+2+n) w =
      -(F.thom P n z - x - Chains.boundary ℚ (r+2+n) (-w))
    rw [map_neg]
    abel

variable (q) (Y : Type) [TopologicalSpace Y]

def thomExcision (m : ℕ) :
    Relative.Homology ℚ (PlaneDisk.punctured
        (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2)))) m ≃ₗ[ℚ]
      Relative.Homology ℚ {t : ThomSpace q (r+2) Y | 0 < ThomSpace.height t} m :=
  (Relative.inducedMap ℚ _ _ (ThomSpace.universalDisk q (r+2) Y)
    (ThomSpace.bundleMap_punctured _ _)).homologyEquiv
    (quasiIso_excision _ _ _
      (isOpen_lt continuous_const ThomSpace.continuous_height)
      ThomSpace.isOpenEmbedding_universalDisk ThomSpace.range_universalDisk_union
      ThomSpace.preimage_universalDisk _) m

def thomAbsolute (n : ℕ) :
    Homology ℚ (ThomSpace q (r+2) Y) (r+2+n) ≃ₗ[ℚ]
      Relative.Homology ℚ {t : ThomSpace q (r+2) Y | 0 < ThomSpace.height t} (r+2+n) := by
  have : ContractibleSpace {t : ThomSpace q (r+2) Y | 0 < ThomSpace.height t} :=
    ThomSpace.contractible_nonzero
  exact LinearEquiv.ofBijective _ (bijective_relative_projection _ (r+2+n) (by omega))

def thomEquiv (n : ℕ) :
    Homology ℚ (OrientedPlane q (r+2) × Y) n ≃ₗ[ℚ]
      Homology ℚ (ThomSpace q (r+2) Y) (r+2+n) :=
  (LinearEquiv.ofBijective _ (F.bijective_thomRelative
    (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2))) n)).trans
    ((thomExcision q Y (r+2+n)).trans (thomAbsolute q Y n).symm)

variable {q Y}

theorem thomEquiv_eq_iff (n : ℕ) (z : Chains ℚ (OrientedPlane q (r+2) × Y) n)
    (hz : z ∈ (singularComplex ℚ _).cycles n)
    (u : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n))
    (hu : u ∈ (singularComplex ℚ _).cycles (r+2+n)) :
    F.thomEquiv q Y n ((singularComplex ℚ _).cycleClass z hz) =
        (singularComplex ℚ _).cycleClass u hu ↔
      ∃ w, u - Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+n)
            (F.thom ContinuousMap.fst n z) - Chains.boundary ℚ (r+2+n) w ∈
          Chains.supportedIn ℚ {t | 0 < ThomSpace.height t} (r+2+n) := by
  let V : Set (ThomSpace q (r+2) Y) := {t | 0 < ThomSpace.height t}
  let A := Chains.supportedComplex ℚ V
  let v := Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+n)
    (F.thom ContinuousMap.fst n z)
  have hv : A.projection.f (r+2+n) v ∈ A.quotientComplex.cycles (r+2+n) :=
    (Relative.inducedMap ℚ _ V (ThomSpace.universalDisk q (r+2) Y)
      (ThomSpace.bundleMap_punctured _ _)).maps_cycles (F.thom_cycle _ n z hz)
  change (thomAbsolute q Y n).symm (thomExcision q Y (r+2+n)
    (F.thomRelative _ n ((singularComplex ℚ _).cycleClass z hz))) = _ ↔ _
  rw [LinearEquiv.symm_apply_eq]
  change A.quotientComplex.cycleClass _ hv =
    A.quotientComplex.cycleClass _ (A.projection.maps_cycles hu) ↔ _
  rw [Complex.cycleClass_eq_iff]
  have e : A.projection.f (r+2+n) v - A.projection.f (r+2+n) u =
      A.projection.f (r+2+n) (v - u : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n)) :=
    (map_sub (A.projection.f (r+2+n)) v u).symm
  rw [e]
  have hb : A.projection.f (r+2+n) (v - u : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n)) ∈
      A.quotientComplex.boundaries (r+2+n) ↔
      ∃ w : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n+1),
        v - u - Chains.boundary ℚ (r+2+n) w ∈ Chains.supportedIn ℚ V (r+2+n) :=
    Subcomplex.projection_mem_boundaries _
  rw [hb]
  have key (w : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n+1)) :
      v - u - Chains.boundary ℚ (r+2+n) w =
        -(u - v - Chains.boundary ℚ (r+2+n) (-w)) := by
    rw [map_neg]
    abel
  constructor
  · rintro ⟨w,hw⟩
    rw [key] at hw
    exact ⟨-w,(Submodule.neg_mem_iff _).mp hw⟩
  · rintro ⟨w,hw⟩
    refine ⟨-w,?_⟩
    rw [key,neg_neg]
    exact neg_mem hw

theorem thomEquiv_naturality {Y' : Type} [TopologicalSpace Y'] (g : C(Y, Y')) (n : ℕ)
    (x : Homology ℚ (OrientedPlane q (r+2) × Y) n) :
    F.thomEquiv q Y' n (Homology.map ℚ ((ContinuousMap.id _).prodMap g) n x) =
      Homology.map ℚ (ThomSpace.map g) (r+2+n) (F.thomEquiv q Y n x) := by
  obtain ⟨z,hz,rfl⟩ := (singularComplex ℚ _).exists_representative n x
  obtain ⟨u,hu,e⟩ := (singularComplex ℚ _).exists_representative (r+2+n)
    (F.thomEquiv q Y n ((singularComplex ℚ _).cycleClass z hz))
  obtain ⟨w,hw⟩ := (F.thomEquiv_eq_iff n z hz u hu).mp e.symm
  rw [← e]
  refine (F.thomEquiv_eq_iff n _ ((inducedMap ℚ _).maps_cycles hz) _
    ((inducedMap ℚ (ThomSpace.map g)).maps_cycles hu)).mpr
    ⟨Chains.push ℚ (ThomSpace.map g) (r+2+n+1) w,?_⟩
  have k : Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y') (r+2+n)
        (F.thom ContinuousMap.fst n
          (Chains.push ℚ ((ContinuousMap.id (OrientedPlane q (r+2))).prodMap g) n z)) =
      Chains.push ℚ (ThomSpace.map g) (r+2+n)
        (Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+n)
          (F.thom ContinuousMap.fst n z)) := by
    refine (congrArg _ (F.thom_push
      (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y', OrientedPlane q (r+2)))
      ((ContinuousMap.id (OrientedPlane q (r+2))).prodMap g) n z)).trans ?_
    refine (OAI.Topology.SingularHomology.push_comp ..).trans
      (Eq.trans ?_ (OAI.Topology.SingularHomology.push_comp ..).symm)
    exact DFunLike.congr_fun (congrArg (fun f => Chains.push ℚ f (r+2+n))
      (ThomSpace.map_comp_universalDisk g).symm) _
  have h := Chains.push_supportedIn ℚ (ThomSpace.map g)
    (A := {t : ThomSpace q (r+2) Y | 0 < ThomSpace.height t})
    (U := {t : ThomSpace q (r+2) Y' | 0 < ThomSpace.height t})
    (fun t ht => show 0 < ThomSpace.height (ThomSpace.map g t) by
      rw [ThomSpace.height_map]; exact ht) (r+2+n) hw
  have hm (a b c : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n)) :
      Chains.push ℚ (ThomSpace.map g) (r+2+n) (a - b - c) =
        Chains.push ℚ (ThomSpace.map g) (r+2+n) a - Chains.push ℚ (ThomSpace.map g) (r+2+n) b -
          Chains.push ℚ (ThomSpace.map g) (r+2+n) c := by
    rw [map_sub,map_sub]
  replace h := (congrArg (· ∈ Chains.supportedIn ℚ
    {t : ThomSpace q (r+2) Y' | 0 < ThomSpace.height t} (r+2+n)) (hm _ _ _)).mp h
  rw [← k,Chains.push_boundary] at h
  exact h

end FiberClass

end Novikov
