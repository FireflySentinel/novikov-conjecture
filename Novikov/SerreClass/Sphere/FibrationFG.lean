module

public import Novikov.SerreClass.Sphere.FirstPage
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

noncomputable section

open Set

namespace Novikov.Serre

universe u

variable {R : Type} [CommRing R]

section Homology

variable (R) (X : Type u) [TopologicalSpace X]

def homologyCycles : (n : ℕ) → Submodule R (NChains R X n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (boundary R X n)

def HFG (n : ℕ) : Prop :=
  ((homologyCycles R X n).map (LinearMap.range (boundary R X n)).mkQ).FG

variable {R X}

def ReducedFG (R : Type) [CommRing R] (Rd : Reduction X) (n : ℕ) : Prop :=
  ((homologyCycles R X n ⊓ Rd.chains R n).map
    ((Rd.chains R (n + 1)).map (boundary R X n)).mkQ).FG

theorem hfg_iff_reduced (Rd : Reduction X) (n : ℕ) : HFG R X n ↔ ReducedFG R Rd n := by
  obtain ⟨r, P, h1, h2, h3, h4⟩ := Rd.exists_retraction (R := R)
  have comm : ∀ m (c : NChains R X (m + 1)), boundary R X m (r (m + 1) c) =
      r m (boundary R X m c) := by
    intro m c
    have bb : ∀ d : NChains R X (m + 1 + 1), boundary R X m (boundary R X (m + 1) d) = 0 :=
      fun d => LinearMap.congr_fun (boundary_boundary m) d
    have e : r (m + 1) c = c - boundary R X (m + 1) (P (m + 1) c) - P m (boundary R X m c) := by
      rw [h4]
      abel
    rw [e, map_sub, map_sub, bb, sub_zero]
    cases m with
    | zero => rw [h3]; abel
    | succ m =>
      have z : boundary R X m (boundary R X (m + 1) c) = 0 :=
        LinearMap.congr_fun (boundary_boundary m) c
      rw [h4, z, map_zero]
      abel
  have pres : ∀ z ∈ homologyCycles R X n, r n z ∈ homologyCycles R X n ∧
      z - r n z ∈ LinearMap.range (boundary R X n) := by
    intro z hz
    cases n with
    | zero => exact ⟨Submodule.mem_top, _, h3 z⟩
    | succ n =>
      have hz' : boundary R X n z = 0 := hz
      refine ⟨?_, P (n + 1) z, ?_⟩
      · change boundary R X n (r (n + 1) z) = 0
        rw [comm, hz', map_zero]
      · rw [h4, hz', map_zero, sub_zero]
  constructor
  · intro h
    have le : LinearMap.range (boundary R X n) ≤
        ((Rd.chains R (n + 1)).map (boundary R X n)).comap (r n) := by
      rintro _ ⟨c, rfl⟩
      exact ⟨r (n + 1) c, h1 _ _, comm n c⟩
    have e : (homologyCycles R X n ⊓ Rd.chains R n).map
        ((Rd.chains R (n + 1)).map (boundary R X n)).mkQ =
        ((homologyCycles R X n).map (LinearMap.range (boundary R X n)).mkQ).map
          ((LinearMap.range (boundary R X n)).mapQ _ (r n) le) := by
      rw [← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp]
      congr 1
      refine le_antisymm (fun z hz => ⟨z, hz.1, h2 n z hz.2⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(pres z hz).1, h1 n z⟩
    change Submodule.FG _
    rw [e]
    exact h.map _
  · intro h
    have le : (Rd.chains R (n + 1)).map (boundary R X n) ≤
        LinearMap.range (boundary R X n) := by
      rintro _ ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
    have e : (homologyCycles R X n).map (LinearMap.range (boundary R X n)).mkQ =
        ((homologyCycles R X n ⊓ Rd.chains R n).map
          ((Rd.chains R (n + 1)).map (boundary R X n)).mkQ).map
          (Submodule.mapQ _ (LinearMap.range (boundary R X n)) LinearMap.id
            (by rwa [Submodule.comap_id])) := by
      rw [← Submodule.map_comp, Submodule.mapQ_mkQ, LinearMap.comp_id]
      refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨r n z, ⟨(pres z hz).1, h1 n z⟩, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have := Submodule.neg_mem _ (pres z hz).2
      rwa [neg_sub] at this
    change Submodule.FG _
    rw [e]
    exact h.map _

end Homology

section Coefficients

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {x : E}

variable (R p x) in
def baseInclusion (k : ℕ) : (FlatIndex p x k →₀ R) →ₗ[R] NChains R B k :=
  Finsupp.linearCombination R fun v => cube v.1.1

theorem baseInclusion_single (k : ℕ) (w : Cube B k) (hw : IsBased (p x) w)
    (s : Skeletal (p x) 2 w) :
    baseInclusion R p x k (baseSingle R p x k w hw s (1 : R)) = cube w := by
  classical
  rw [baseSingle]
  by_cases hd : Degenerate w
  · rw [dite_eq_right (not_not_intro hd), LinearMap.zero_apply, map_zero]
    exact (cube_degenerate hd).symm
  · rw [dite_eq_left hd, Finsupp.lsingle_apply, baseInclusion, Finsupp.linearCombination_single,
      one_smul]

theorem baseInclusion_baseD (k : ℕ) (c : FlatIndex p x (k + 1) →₀ R) :
    baseInclusion R p x k (baseD R p x R k c) =
      boundary R B k (baseInclusion R p x (k + 1) c) := by
  have h : baseInclusion R p x k ∘ₗ baseD R p x R k =
      boundary R B k ∘ₗ baseInclusion R p x (k + 1) := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change baseInclusion R p x k (baseD R p x R k (Finsupp.single v 1)) =
      boundary R B k (baseInclusion R p x (k + 1) (Finsupp.single v 1))
    have e : baseInclusion R p x (k + 1) (Finsupp.single v 1) = cube v.1.1 := by
      rw [baseInclusion, Finsupp.linearCombination_single, one_smul]
    rw [e, baseD_single, boundary_cube, cubeBoundary_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sub, baseInclusion_single, baseInclusion_single]
  exact LinearMap.congr_fun h c

open Classical in
variable (R p x) in
def baseRetraction (k : ℕ) : NChains R B k →ₗ[R] (FlatIndex p x k →₀ R) :=
  NChains.lift (fun w => if h : (IsBased (p x) w ∧ ¬Degenerate w) ∧ Skeletal (p x) 2 w then
    Finsupp.single ⟨⟨w, h.1⟩, h.2⟩ 1 else 0) fun _ hw => dite_eq_right fun h => h.1.2 hw

theorem baseRetraction_inclusion (k : ℕ) (c : FlatIndex p x k →₀ R) :
    baseRetraction R p x k (baseInclusion R p x k c) = c := by
  have h : baseRetraction R p x k ∘ₗ baseInclusion R p x k = LinearMap.id := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change baseRetraction R p x k (baseInclusion R p x k (Finsupp.single v 1)) =
      Finsupp.single v 1
    rw [baseInclusion, Finsupp.linearCombination_single, one_smul, baseRetraction,
      NChains.lift_cube, dite_eq_left ⟨v.1.2, v.2⟩]
  exact LinearMap.congr_fun h c

theorem baseD_baseD {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ)
    (c : FlatIndex p x (k + 1 + 1) →₀ M) :
    baseD R p x M k (baseD R p x M (k + 1) c) = 0 := by
  have h : baseD R p x M k ∘ₗ baseD R p x M (k + 1) = 0 := by
    refine Finsupp.lhom_ext fun v m => ?_
    let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
    have e : Finsupp.single v m = Finsupp.mapRange.linearMap f (Finsupp.single v 1) := by
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
      exact congrArg _ (one_smul R m).symm
    have z : baseD R p x R k (baseD R p x R (k + 1) (Finsupp.single v 1)) = 0 := by
      have := congrArg (baseRetraction R p x k) (show baseInclusion R p x k
          (baseD R p x R k (baseD R p x R (k + 1) (Finsupp.single v 1))) = 0 by
        rw [baseInclusion_baseD, baseInclusion_baseD]
        exact LinearMap.congr_fun (boundary_boundary k) _)
      rwa [baseRetraction_inclusion, map_zero] at this
    rw [LinearMap.comp_apply, LinearMap.zero_apply, e, baseD_mapRange, baseD_mapRange, z,
      map_zero]
  exact LinearMap.congr_fun h c

theorem baseFG_of_equiv {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) {k : ℕ} (h : BaseFG R p x M k) : BaseFG R p x N k := by
  let E := fun n => (Finsupp.mapRange.linearEquiv e : (FlatIndex p x n →₀ M) ≃ₗ[R] _)
  have comm : ∀ n c, baseD R p x N n (E (n + 1) c) = E n (baseD R p x M n c) := fun n c =>
    baseD_mapRange e.toLinearMap n c
  have le : LinearMap.range (baseD R p x M k) ≤
      (LinearMap.range (baseD R p x N k)).comap (E k).toLinearMap := by
    rintro _ ⟨c, rfl⟩
    exact ⟨E (k + 1) c, comm k c⟩
  have cyc : baseCycles R p x N k = (baseCycles R p x M k).map (E k).toLinearMap := by
    cases k with
    | zero =>
      change ⊤ = Submodule.map _ ⊤
      rw [Submodule.map_top, LinearEquiv.range]
    | succ k =>
      refine le_antisymm (fun c hc => ?_) ?_
      · refine ⟨(E (k + 1)).symm c, ?_, (E (k + 1)).apply_symm_apply c⟩
        change (E (k + 1)).symm c ∈ LinearMap.ker (baseD R p x M k)
        refine LinearMap.mem_ker.mpr ((E k).injective ?_)
        rw [← comm, LinearEquiv.apply_symm_apply, map_zero]
        exact hc
      · rintro _ ⟨c, hc, rfl⟩
        refine LinearMap.mem_ker.mpr ?_
        change baseD R p x N k (E (k + 1) c) = 0
        rw [comm, LinearMap.mem_ker.mp hc, map_zero]
  have q : (baseCycles R p x N k).map (LinearMap.range (baseD R p x N k)).mkQ =
      ((baseCycles R p x M k).map (LinearMap.range (baseD R p x M k)).mkQ).map
        (Submodule.mapQ _ _ (E k).toLinearMap le) := by
    rw [cyc, ← Submodule.map_comp, ← Submodule.map_comp, Submodule.mapQ_mkQ]
  change Submodule.FG _
  rw [q]
  exact h.map _

theorem baseFG_pi [IsNoetherianRing R] {k n : ℕ} (h : BaseFG R p x R k) :
    BaseFG R p x (Fin n → R) k := by
  let pr : Fin n → (Fin n → R) →ₗ[R] R := fun i => LinearMap.proj i
  let inc : Fin n → R →ₗ[R] (Fin n → R) := fun i => LinearMap.single R (fun _ => R) i
  let P := fun (m : ℕ) (i : Fin n) =>
    (Finsupp.mapRange.linearMap (pr i) : (FlatIndex p x m →₀ (Fin n → R)) →ₗ[R] _)
  let J := fun (m : ℕ) (i : Fin n) =>
    (Finsupp.mapRange.linearMap (inc i) : (FlatIndex p x m →₀ R) →ₗ[R] _)
  have total : ∀ m (c : FlatIndex p x m →₀ (Fin n → R)), ∑ i, J m i (P m i c) = c := by
    intro m c
    refine Finsupp.ext fun v => ?_
    rw [Finsupp.finsetSum_apply]
    exact Finset.univ_sum_single (c v)
  have le : ∀ i, LinearMap.range (baseD R p x R k) ≤
      (LinearMap.range (baseD R p x (Fin n → R) k)).comap (J k i) := by
    rintro i _ ⟨c, rfl⟩
    exact ⟨J (k + 1) i c, baseD_mapRange (inc i) k c⟩
  let F := fun i => Submodule.mapQ (LinearMap.range (baseD R p x R k))
    (LinearMap.range (baseD R p x (Fin n → R) k)) (J k i) (le i)
  have sup : (⨆ i, ((baseCycles R p x R k).map (LinearMap.range (baseD R p x R k)).mkQ).map
      (F i)).FG := by
    have e : (⨆ i, ((baseCycles R p x R k).map (LinearMap.range (baseD R p x R k)).mkQ).map
        (F i)) = Finset.univ.sup fun i =>
          ((baseCycles R p x R k).map (LinearMap.range (baseD R p x R k)).mkQ).map (F i) := by
      rw [Finset.sup_univ_eq_iSup]
    rw [e]
    exact Submodule.fg_finset_sup _ _ fun i _ => h.map _
  have pcyc : ∀ i, ∀ c ∈ baseCycles R p x (Fin n → R) k, P k i c ∈ baseCycles R p x R k := by
    intro i c hc
    cases k with
    | zero => exact Submodule.mem_top
    | succ k =>
      refine LinearMap.mem_ker.mpr ?_
      have e := baseD_mapRange (p := p) (x := x) (pr i) k c
      rw [LinearMap.mem_ker.mp hc, map_zero] at e
      exact e
  have jcyc : ∀ i, ∀ c ∈ baseCycles R p x R k, J k i c ∈ baseCycles R p x (Fin n → R) k := by
    intro i c hc
    cases k with
    | zero => exact Submodule.mem_top
    | succ k =>
      refine LinearMap.mem_ker.mpr ?_
      have e := baseD_mapRange (p := p) (x := x) (inc i) k c
      rw [LinearMap.mem_ker.mp hc, map_zero] at e
      exact e
  have eq : (baseCycles R p x (Fin n → R) k).map
      (LinearMap.range (baseD R p x (Fin n → R) k)).mkQ =
      ⨆ i, ((baseCycles R p x R k).map (LinearMap.range (baseD R p x R k)).mkQ).map (F i) := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rintro _ ⟨c, hc, rfl⟩
      rw [← total k c, map_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
      exact ⟨_, ⟨P k i c, pcyc i c hc, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨J k i c, jcyc i c hc, rfl⟩
  change Submodule.FG _
  rw [eq]
  exact sup

theorem baseFG_of_fg [IsDomain R] [IsPrincipalIdealRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {k : ℕ} (h : BaseFG R p x R k)
    (h' : ∀ j, k = j + 1 → BaseFG R p x R j) : BaseFG R p x M k := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) (LinearMap.ker π)
  let i : (Fin m → R) →ₗ[R] (Fin n → R) :=
    (LinearMap.ker π).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have iinj : Function.Injective i :=
    (LinearMap.ker π).injective_subtype.comp b.equivFun.symm.injective
  have irange : LinearMap.range i = LinearMap.ker π := by
    change LinearMap.range ((LinearMap.ker π).subtype ∘ₗ b.equivFun.symm.toLinearMap) = _
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let P := fun t => (Finsupp.mapRange.linearMap π :
    (FlatIndex p x t →₀ (Fin n → R)) →ₗ[R] (FlatIndex p x t →₀ M))
  let I := fun t => (Finsupp.mapRange.linearMap i :
    (FlatIndex p x t →₀ (Fin m → R)) →ₗ[R] (FlatIndex p x t →₀ (Fin n → R)))
  have Iinj : ∀ t, Function.Injective (I t) := fun t =>
    Finsupp.mapRange_injective _ (map_zero _) iinj
  have Psurj : ∀ t, Function.Surjective (P t) := fun t =>
    Finsupp.mapRange_surjective _ (map_zero _) hπ
  have exact : ∀ t (c : FlatIndex p x t →₀ (Fin n → R)), P t c = 0 → ∃ d, I t d = c := by
    intro t c hc
    have mem : ∀ v, c v ∈ LinearMap.range i := fun v => by
      rw [irange]
      exact DFunLike.congr_fun hc v
    choose d hd using mem
    refine ⟨Finsupp.onFinset c.support d (fun v hv => Finsupp.mem_support_iff.mpr fun e => hv ?_),
      Finsupp.ext hd⟩
    exact iinj (by rw [hd, e, map_zero])
  have PI : ∀ t d, P t (I t d) = 0 := by
    intro t d
    refine Finsupp.ext fun v => ?_
    have : i (d v) ∈ LinearMap.ker π := irange ▸ ⟨_, rfl⟩
    exact this
  have nP : ∀ t c, baseD R p x M t (P (t + 1) c) = P t (baseD R p x (Fin n → R) t c) :=
    fun t c => baseD_mapRange π t c
  have nI : ∀ t c, baseD R p x (Fin n → R) t (I (t + 1) c) =
      I t (baseD R p x (Fin m → R) t c) := fun t c => baseD_mapRange i t c
  have hn := baseFG_pi (p := p) (x := x) (n := n) h
  let B := LinearMap.range (baseD R p x M k)
  have img : (((baseCycles R p x (Fin n → R) k).map (P k)).map B.mkQ).FG := by
    have le : LinearMap.range (baseD R p x (Fin n → R) k) ≤ B.comap (P k) := by
      rintro _ ⟨c, rfl⟩
      exact ⟨P (k + 1) c, nP k c⟩
    have e : ((baseCycles R p x (Fin n → R) k).map (P k)).map B.mkQ =
        ((baseCycles R p x (Fin n → R) k).map
          (LinearMap.range (baseD R p x (Fin n → R) k)).mkQ).map
          (Submodule.mapQ _ B (P k) le) := by
      rw [← Submodule.map_comp, ← Submodule.map_comp, Submodule.mapQ_mkQ]
    rw [e]
    exact hn.map _
  cases k with
  | zero =>
    have e : (baseCycles R p x (Fin n → R) 0).map (P 0) = baseCycles R p x M 0 := by
      change Submodule.map _ ⊤ = ⊤
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact Psurj 0
    rw [e] at img
    exact img
  | succ j =>
    have hm : ((baseCycles R p x (Fin m → R) j).map
        (LinearMap.range (baseD R p x (Fin m → R) j)).mkQ).FG :=
      baseFG_pi (p := p) (x := x) (n := m) (h' j rfl)
    let Q : Submodule R (FlatIndex p x (j + 1) →₀ (Fin n → R)) :=
      (LinearMap.range (I j)).comap (baseD R p x (Fin n → R) j)
    let lift : Q →ₗ[R] (FlatIndex p x j →₀ (Fin m → R)) :=
      (LinearEquiv.ofInjective (I j) (Iinj j)).symm.toLinearMap ∘ₗ
        (baseD R p x (Fin n → R) j).restrict (fun _ hc => hc)
    have Ilift : ∀ q : Q, I j (lift q) = baseD R p x (Fin n → R) j q.1 := fun q =>
      congrArg Subtype.val ((LinearEquiv.ofInjective (I j) (Iinj j)).apply_symm_apply
        ⟨baseD R p x (Fin n → R) j q.1, q.2⟩)
    let g : Q →ₗ[R] (FlatIndex p x (j + 1) →₀ M) ⧸ B := B.mkQ ∘ₗ P (j + 1) ∘ₗ Q.subtype
    let f : Q →ₗ[R] (FlatIndex p x j →₀ (Fin m → R)) ⧸
        LinearMap.range (baseD R p x (Fin m → R) j) :=
      (LinearMap.range (baseD R p x (Fin m → R) j)).mkQ ∘ₗ lift
    refine fg_of_fg_ker_range (R := R) (M := Q) g f
      (A := (baseCycles R p x M (j + 1)).map B.mkQ)
      (B := (((baseCycles R p x (Fin n → R) (j + 1)).map (P (j + 1))).map B.mkQ))
      (E := (baseCycles R p x (Fin m → R) j).map
        (LinearMap.range (baseD R p x (Fin m → R) j)).mkQ) hm ?_ img ?_ ?_ fun q hq => ?_
    · rintro _ ⟨q, rfl⟩
      refine ⟨lift q, ?_, rfl⟩
      cases j with
      | zero => exact Submodule.mem_top
      | succ j =>
        refine LinearMap.mem_ker.mpr (Iinj j ?_)
        rw [← nI, Ilift, map_zero]
        exact baseD_baseD j q.1
    · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have cQ : c ∈ Q := by
        change baseD R p x (Fin n → R) j c ∈ LinearMap.range (I j)
        rw [LinearMap.mem_ker.mp hc]
        exact Submodule.zero_mem _
      exact ⟨⟨c, cQ⟩, rfl⟩
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        obtain ⟨c', hc'⟩ := Psurj (j + 1) c
        have d0 : P j (baseD R p x (Fin n → R) j c') = 0 := by
          rw [← nP, hc']
          exact hc
        obtain ⟨d, hd⟩ := exact j _ d0
        refine ⟨⟨c', d, hd⟩, ?_⟩
        change B.mkQ (P (j + 1) c') = B.mkQ c
        rw [hc']
      · rintro _ ⟨q, rfl⟩
        refine ⟨P (j + 1) q.1, ?_, rfl⟩
        refine LinearMap.mem_ker.mpr ?_
        rw [nP, ← Ilift, PI]
    · change (LinearMap.range (baseD R p x (Fin m → R) j)).mkQ (lift q) = 0 at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨t, ht⟩ := hq
      refine ⟨P (j + 1) (q.1 - I (j + 1) t), ⟨_, ?_, rfl⟩, ?_⟩
      · refine LinearMap.mem_ker.mpr ?_
        rw [map_sub, nI, ht, Ilift, sub_self]
      · change B.mkQ (P (j + 1) (q.1 - I (j + 1) t)) = B.mkQ (P (j + 1) q.1)
        rw [map_sub, PI, sub_zero]

end Coefficients

end Novikov.Serre
