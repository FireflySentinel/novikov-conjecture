module

public import Novikov.CollarSign
public import Novikov.FiberModel
public import Novikov.ClosedManifoldSum
public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d r q : ℕ}

def pointClassOf (M : ClosedOrientedManifold.{0} d) (x : M.space) :
    Relative.Homology ℤ ({x}ᶜ : Set M.space) d :=
  (Chains.supportedComplex ℤ ({x}ᶜ : Set M.space)).projection.homologyMap d
    (integralAbsoluteHomologyEquiv M.space d M.fundamentalClass)

def PreservesPointClass (M N : ClosedOrientedManifold.{0} d) {U : Set M.space} (e : C(U, N.space))
    (he : Injective e) (u : U) (ε : ℤ) : Prop :=
  ∃ κ : Relative.Homology ℤ ({u}ᶜ : Set U) d,
    (Relative.inducedMap ℤ ({u}ᶜ : Set U) ({u.1}ᶜ : Set M.space) ⟨Subtype.val, continuous_subtype_val⟩
        (fun _ hy h => hy (Subtype.ext h))).homologyMap
          d κ = pointClassOf M u.1 ∧
      (Relative.inducedMap ℤ ({u}ᶜ : Set U) ({e u}ᶜ : Set N.space) e
        (fun _ hy h => hy (he h))).homologyMap d κ = ε • pointClassOf N (e u)

abbrev openBox (M : ClosedOrientedManifold.{0} d)
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M.space)) (ρ : ℝ) : Set M.space :=
  j '' (univ ×ˢ ball 0 ρ)

abbrev boxComplement (M : ClosedOrientedManifold.{0} d)
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M.space)) : Set M.space :=
  (j '' (univ ×ˢ closedBall 0 1))ᶜ

theorem exists_chain_decomposition {M : Type} [TopologicalSpace M] (U V : Set M) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) (z : Chains ℤ M n)
    (hz : z ∈ (singularComplex ℤ M).cycles n) :
    ∃ z₁ ∈ supportedIn ℤ U n, ∃ z₂ ∈ supportedIn ℤ V n, ∃ e, z = z₁ + z₂ + boundary ℤ n e := by
  have t : z ∈ supportedIn ℤ (U ∪ V) n := by
    rw [hUV]
    exact mem_supportedIn_univ z
  obtain ⟨y, -, hs⟩ := Excision.exists_small_representative hU hV z t
    (ChainMap.maps_cycles _ hz)
  change z - boundary ℤ n y ∈ supportedIn ℤ U n ⊔ supportedIn ℤ V n at hs
  obtain ⟨z₁, h₁, z₂, h₂, h⟩ := Submodule.mem_sup.mp hs
  exact ⟨z₁, h₁, z₂, h₂, y, eq_add_of_sub_eq h.symm⟩

theorem exists_push_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : IsInducing f) (S : Set X) {n : ℕ} {c : Chains ℤ Y n} (hc : c ∈ supportedIn ℤ (f '' S) n) :
    ∃ c' ∈ supportedIn ℤ S n, push ℤ f n c' = c := by
  rw [← Chains.map_supportedIn ℤ f hf] at hc
  exact hc

theorem mem_supportedIn_inter {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}
    {c : Chains ℤ X n} (hA : c ∈ supportedIn ℤ A n) (hB : c ∈ supportedIn ℤ B n) :
    c ∈ supportedIn ℤ (A ∩ B) n := by
  change c ∈ Finsupp.supported ℤ ℤ {f : SingularSimplex X n | ∀ t, f t ∈ A ∩ B}
  rw [show {f : SingularSimplex X n | ∀ t, f t ∈ A ∩ B} =
      {f | ∀ t, f t ∈ A} ∩ {f | ∀ t, f t ∈ B} from Set.ext fun _ => forall_and,
    Finsupp.supported_inter]
  exact ⟨hA, hB⟩

theorem mem_range_sup_of_cycleClass_eq_zero {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (c : Chains ℤ X n)
    (hc : (Chains.supportedComplex ℤ S).projection.f n c ∈ (Relative.complex ℤ S).cycles n)
    (h : (Relative.complex ℤ S).cycleClass ((Chains.supportedComplex ℤ S).projection.f n c) hc = 0) :
    c ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ S n := by
  obtain ⟨e, he⟩ := decomposition_of_relative_cycleClass_eq_zero S n c hc h
  exact Submodule.mem_sup.mpr ⟨_, ⟨e, rfl⟩, _, he, add_sub_cancel _ _⟩

theorem cycleClass_eq_zero_of_mem_range_sup {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (c : Chains ℤ X n)
    (hc : (Chains.supportedComplex ℤ S).projection.f n c ∈ (Relative.complex ℤ S).cycles n)
    (h : c ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ S n) :
    (Relative.complex ℤ S).cycleClass ((Chains.supportedComplex ℤ S).projection.f n c) hc = 0 := by
  obtain ⟨_, ⟨e, rfl⟩, s, hs, h⟩ := Submodule.mem_sup.mp h
  exact relative_cycleClass_eq_zero_of_decomposition S n c hc e s hs h.symm

theorem mem_range_sup_of_push_val {X : Type} [TopologicalSpace X] [T1Space X] {U : Set X}
    (hU : IsOpen U) (u : U) (n : ℕ) (c : Chains ℤ U (n + 1))
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({u}ᶜ : Set U) n)
    (h : push ℤ ⟨Subtype.val, continuous_subtype_val⟩ (n + 1) c ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({u.1}ᶜ : Set X) (n + 1)) :
    c ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({u}ᶜ : Set U) (n + 1) := by
  let val : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmaps : MapsTo val ({u}ᶜ : Set U) ({u.1}ᶜ : Set X) := fun _ hy h => hy (Subtype.ext h)
  have hq : (Relative.inducedMap ℤ ({u}ᶜ : Set U) ({u.1}ᶜ : Set X) val hmaps).QuasiIso := by
    refine relativeExcision_of_preimage val ?_ hmaps isOpen_compl_singleton
      hU.isOpenEmbedding_subtypeVal ?_
    · exact Set.ext fun y => ⟨fun hy h => hy (Subtype.ext h), fun hy h => hy (congrArg Subtype.val h)⟩
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x = u.1
      · exact Or.inl ⟨u, hx.symm⟩
      · exact Or.inr hx
  have hcyc : (Chains.supportedComplex ℤ ({u}ᶜ : Set U)).projection.f (n + 1) c ∈
      (Relative.complex ℤ ({u}ᶜ : Set U)).cycles (n + 1) :=
    (Chains.supportedComplex ℤ ({u}ᶜ : Set U)).projection_mem_cycles.mpr hc
  refine mem_range_sup_of_cycleClass_eq_zero _ _ _ hcyc ((hq (n + 1)).1 ?_)
  rw [map_zero]
  refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
  have hcyc' : (Chains.supportedComplex ℤ ({u.1}ᶜ : Set X)).projection.f (n + 1)
      (push ℤ val (n + 1) c) ∈ (Relative.complex ℤ ({u.1}ᶜ : Set X)).cycles (n + 1) :=
    ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ val hmaps) hcyc
  exact cycleClass_eq_zero_of_mem_range_sup _ _ _ hcyc' h

theorem exists_boundary_above_dimension {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin r → ℝ) M] (n : ℕ) (hn : r < n) (v : Chains ℤ M n)
    (hv : v ∈ (singularComplex ℤ M).cycles n) : ∃ e, v = boundary ℤ n e := by
  let U : Set M := (univ : Set M)ᶜ
  have zero : Limits.IsZero (HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) univ n) :=
    ManifoldCompactSupport.Cycles.isZero_realManifold_compactSupport r univ isCompact_univ n hn
  have : Subsingleton (HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) univ n) :=
    ModuleCat.isZero_iff_subsingleton.mp zero
  have : Subsingleton (Relative.Homology ℤ U n) :=
    ((relativeEquivChains (TopCat.of M) U n).symm.injective.comp (fun _ _ h => h)).subsingleton
  have hcyc : (Chains.supportedComplex ℤ U).projection.f n v ∈ (Relative.complex ℤ U).cycles n :=
    ChainMap.maps_cycles _ hv
  obtain ⟨e, he⟩ := decomposition_of_relative_cycleClass_eq_zero U n v hcyc (Subsingleton.elim _ _)
  have hbot : supportedIn ℤ U n = ⊥ := by
    have hs : {f : SingularSimplex M n | ∀ t, f t ∈ U} = ∅ :=
      eq_empty_of_forall_notMem fun f hf => hf (vertex 0) (mem_univ _)
    change Finsupp.supported ℤ ℤ {f : SingularSimplex M n | ∀ t, f t ∈ U} = ⊥
    rw [hs, Finsupp.supported_empty]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at he
  exact ⟨e, he⟩

theorem exists_boundary_torusBox (n : ℕ) (hn : r < n + 1)
    (t : Chains ℤ (Torus r × EuclideanSpace ℝ (Fin q)) (n + 1))
    (ht : boundary ℤ n t = 0) : ∃ e, t = boundary ℤ (n + 1) e := by
  let pr : C(Torus r × EuclideanSpace ℝ (Fin q), Torus r) := ⟨Prod.fst, continuous_fst⟩
  let incl : C(Torus r, Torus r × EuclideanSpace ℝ (Fin q)) :=
    ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
  have H : ContinuousMap.Homotopy (ContinuousMap.id (Torus r × EuclideanSpace ℝ (Fin q)))
      (incl.comp pr) :=
    { toFun := fun x => (x.2.1, (1 - (x.1 : ℝ)) • x.2.2)
      continuous_toFun := ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_snd.comp continuous_snd)))
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [pr, incl] }
  have h := prismHomotopy_boundary_cycle H (n + 1) t (by
    change boundary ℤ n t = 0
    exact ht)
  have hpr : push ℤ pr (n + 1) t ∈ (singularComplex ℤ (Torus r)).cycles (n + 1) := by
    change boundary ℤ n (push ℤ pr (n + 1) t) = 0
    rw [← push_boundary, ht, map_zero]
  obtain ⟨e, he⟩ := exists_boundary_above_dimension (r := r) (n + 1) hn _ hpr
  refine ⟨prismOperator H (n + 1) t + push ℤ incl (n + 1 + 1) e, ?_⟩
  rw [map_add, h, ← push_boundary, ← he, push_comp, push_id, sub_add_cancel]

theorem mem_range_sup_of_cycleClass_eq {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (a b : Chains ℤ X n) (k : ℤ)
    (ha : (Chains.supportedComplex ℤ S).projection.f n a ∈ (Relative.complex ℤ S).cycles n)
    (hb : (Chains.supportedComplex ℤ S).projection.f n b ∈ (Relative.complex ℤ S).cycles n)
    (h : (Relative.complex ℤ S).cycleClass ((Chains.supportedComplex ℤ S).projection.f n a) ha =
      k • (Relative.complex ℤ S).cycleClass ((Chains.supportedComplex ℤ S).projection.f n b) hb) :
    a - k • b ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ S n := by
  have e : (Chains.supportedComplex ℤ S).projection.f n (a - k • b) =
      (Chains.supportedComplex ℤ S).projection.f n a -
        k • (Chains.supportedComplex ℤ S).projection.f n b :=
    (map_sub ((Chains.supportedComplex ℤ S).projection.f n) a (k • b)).trans
      (congrArg _ (map_zsmul ((Chains.supportedComplex ℤ S).projection.f n) k b))
  have hd := Submodule.sub_mem ((Relative.complex ℤ S).cycles n) ha
    (Submodule.smul_of_tower_mem _ k hb)
  have hc := (congrArg (· ∈ (Relative.complex ℤ S).cycles n) e).mpr hd
  refine mem_range_sup_of_cycleClass_eq_zero S n _ hc ?_
  have key : ∀ x (hx : x ∈ (Relative.complex ℤ S).cycles n),
      x = (Chains.supportedComplex ℤ S).projection.f n a -
        k • (Chains.supportedComplex ℤ S).projection.f n b →
      (Relative.complex ℤ S).cycleClass x hx =
        (Relative.complex ℤ S).cycleClass ((Chains.supportedComplex ℤ S).projection.f n a) ha -
          k • (Relative.complex ℤ S).cycleClass
            ((Chains.supportedComplex ℤ S).projection.f n b) hb := by
    rintro x hx rfl
    rfl
  rw [key _ hc e, h, sub_self]

theorem push_sub_mem_of_preservesPointClass {m : ℕ} (M Y : ClosedOrientedManifold.{0} (m + 1))
    {U : Set M.space} (hU : IsOpen U) (f : C(U, Y.space)) (hf : Injective f) (ε : ℤ) (u : U)
    (o : PreservesPointClass M Y f hf u ε)
    (z : Chains ℤ M.space (m + 1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m + 1))
    (hzc : (singularComplex ℤ M.space).cycleClass z hz =
      integralAbsoluteHomologyEquiv M.space (m + 1) M.fundamentalClass)
    (y : Chains ℤ Y.space (m + 1)) (hy : y ∈ (singularComplex ℤ Y.space).cycles (m + 1))
    (hyc : (singularComplex ℤ Y.space).cycleClass y hy =
      integralAbsoluteHomologyEquiv Y.space (m + 1) Y.fundamentalClass)
    (s : Chains ℤ U (m + 1)) (hsb : boundary ℤ m s ∈ supportedIn ℤ ({u}ᶜ : Set U) m)
    (hsz : push ℤ ⟨Subtype.val, continuous_subtype_val⟩ (m + 1) s - z ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ ({u.1}ᶜ : Set M.space) (m + 1)) :
    push ℤ f (m + 1) s - ε • y ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({f u}ᶜ : Set Y.space) (m + 1) := by
  have := M.hausdorff
  let val : C(U, M.space) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨κ, hκ₁, hκ₂⟩ := o
  obtain ⟨σ, hσ, hσκ⟩ := exists_relative_chain ({u}ᶜ : Set U) (m + 1) κ
  have hσb : boundary ℤ m σ ∈ supportedIn ℤ ({u}ᶜ : Set U) m :=
    (Chains.supportedComplex ℤ ({u}ᶜ : Set U)).projection_mem_cycles.mp hσ
  have hσz : push ℤ val (m + 1) σ - z ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({u.1}ᶜ : Set M.space) (m + 1) := by
    have hmaps : MapsTo val ({u}ᶜ : Set U) ({u.1}ᶜ : Set M.space) :=
      fun _ hy h => hy (Subtype.ext h)
    have h₁ : (Chains.supportedComplex ℤ ({u.1}ᶜ : Set M.space)).projection.f (m + 1)
        (push ℤ val (m + 1) σ) ∈ (Relative.complex ℤ ({u.1}ᶜ : Set M.space)).cycles (m + 1) :=
      ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ val hmaps) hσ
    have h₂ : (Chains.supportedComplex ℤ ({u.1}ᶜ : Set M.space)).projection.f (m + 1) z ∈
        (Relative.complex ℤ ({u.1}ᶜ : Set M.space)).cycles (m + 1) := ChainMap.maps_cycles _ hz
    have e : (Relative.complex ℤ ({u.1}ᶜ : Set M.space)).cycleClass _ h₁ =
        (Relative.complex ℤ ({u.1}ᶜ : Set M.space)).cycleClass _ h₂ := by
      have l : (Relative.inducedMap ℤ ({u}ᶜ : Set U) ({u.1}ᶜ : Set M.space) val hmaps).homologyMap
          (m + 1) κ = (Relative.complex ℤ ({u.1}ᶜ : Set M.space)).cycleClass _ h₁ := by
        rw [← hσκ]
        exact ChainMap.homologyMap_cycleClass _ _
      have r : pointClassOf M u.1 =
          (Relative.complex ℤ ({u.1}ᶜ : Set M.space)).cycleClass _ h₂ := by
        unfold pointClassOf
        rw [← hzc]
        exact ChainMap.homologyMap_cycleClass _ _
      exact l.symm.trans (hκ₁.trans r)
    have h := mem_range_sup_of_cycleClass_eq ({u.1}ᶜ : Set M.space) (m + 1) _ _ 1 h₁ h₂
      (e.trans (one_zsmul _).symm)
    rwa [one_zsmul] at h
  have hdiff : σ - s ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({u}ᶜ : Set U) (m + 1) := by
    refine mem_range_sup_of_push_val hU u m _ ?_ ?_
    · rw [map_sub]
      exact Submodule.sub_mem _ hσb hsb
    · have e : push ℤ val (m + 1) (σ - s) =
          (push ℤ val (m + 1) σ - z) - (push ℤ val (m + 1) s - z) := by
        rw [map_sub]
        abel
      exact e ▸ Submodule.sub_mem _ hσz hsz
  have hfmaps : MapsTo f ({u}ᶜ : Set U) ({f u}ᶜ : Set Y.space) := fun _ hy h => hy (hf h)
  have hfσ : push ℤ f (m + 1) σ - ε • y ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({f u}ᶜ : Set Y.space) (m + 1) := by
    have h₁ : (Chains.supportedComplex ℤ ({f u}ᶜ : Set Y.space)).projection.f (m + 1)
        (push ℤ f (m + 1) σ) ∈ (Relative.complex ℤ ({f u}ᶜ : Set Y.space)).cycles (m + 1) :=
      ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ f hfmaps) hσ
    have h₂ : (Chains.supportedComplex ℤ ({f u}ᶜ : Set Y.space)).projection.f (m + 1) y ∈
        (Relative.complex ℤ ({f u}ᶜ : Set Y.space)).cycles (m + 1) := ChainMap.maps_cycles _ hy
    have e : (Relative.complex ℤ ({f u}ᶜ : Set Y.space)).cycleClass _ h₁ =
        ε • (Relative.complex ℤ ({f u}ᶜ : Set Y.space)).cycleClass _ h₂ := by
      have l : (Relative.inducedMap ℤ ({u}ᶜ : Set U) ({f u}ᶜ : Set Y.space) f hfmaps).homologyMap
          (m + 1) κ = (Relative.complex ℤ ({f u}ᶜ : Set Y.space)).cycleClass _ h₁ := by
        rw [← hσκ]
        exact ChainMap.homologyMap_cycleClass _ _
      have r : pointClassOf Y (f u) =
          (Relative.complex ℤ ({f u}ᶜ : Set Y.space)).cycleClass _ h₂ := by
        unfold pointClassOf
        rw [← hyc]
        exact ChainMap.homologyMap_cycleClass _ _
      exact l.symm.trans (hκ₂.trans (congrArg (ε • ·) r))
    exact mem_range_sup_of_cycleClass_eq ({f u}ᶜ : Set Y.space) (m + 1) _ _ ε h₁ h₂ e
  have hpush : push ℤ f (m + 1) (σ - s) ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({f u}ᶜ : Set Y.space) (m + 1) := by
    obtain ⟨_, ⟨e, rfl⟩, w, hw, h⟩ := Submodule.mem_sup.mp hdiff
    rw [← h, map_add, push_boundary]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right (push_supportedIn ℤ f hfmaps _ hw))
  have e : push ℤ f (m + 1) s - ε • y =
      (push ℤ f (m + 1) σ - ε • y) - push ℤ f (m + 1) (σ - s) := by
    rw [map_sub]
    abel
  rw [e]
  exact Submodule.sub_mem _ hfσ hpush

end Novikov.WallSurgery.Tori
