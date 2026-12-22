module

public import Novikov.SerreClass.FibreAcyclic
public import Novikov.SerreClass.CubeSingular
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u

theorem homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ w : K.X (n + 1), K.d (n + 1) n w = K.iCycles n z := by
  have hi : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  have ex : (ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ (n + 1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n + 1) n hi)
  rw [ShortComplex.moduleCat_exact_iff] at ex
  have mono : Function.Injective (K.iCycles n) := (ModuleCat.mono_iff_injective _).mp inferInstance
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

theorem bijective_homologyMap_of_cycles {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (n j : ℕ) (hj : (ComplexShape.down ℕ).next n = j)
    (surj : ∀ c : L.X n, L.d n j c = 0 → ∃ z : K.X n, K.d n j z = 0 ∧
      ∃ w : L.X (n + 1), c - f.f n z = L.d (n + 1) n w)
    (inj : ∀ z : K.X n, K.d n j z = 0 → (∃ w : L.X (n + 1), f.f n z = L.d (n + 1) n w) →
      ∃ w' : K.X (n + 1), z = K.d (n + 1) n w') :
    Function.Bijective (homologyMap f n) := by
  have πK : Function.Surjective (K.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have πL : Function.Surjective (L.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have πn : ∀ z, homologyMap f n (K.homologyπ n z) = L.homologyπ n (cyclesMap f n z) :=
    fun z => ConcreteCategory.congr_hom (homologyπ_naturality f n) z
  have iK : ∀ z, K.d n j (K.iCycles n z) = 0 := fun z =>
    ConcreteCategory.congr_hom (K.iCycles_d n j) z
  have iL : ∀ z, L.d n j (L.iCycles n z) = 0 := fun z =>
    ConcreteCategory.congr_hom (L.iCycles_d n j) z
  have im : ∀ z, L.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) := fun z =>
    ConcreteCategory.congr_hom (cyclesMap_i f n) z
  have mk : ∀ z : K.X n, K.d n j z = 0 → ∃ Z : K.cycles n, K.iCycles n Z = z := fun z hz =>
    ⟨K.cyclesMk z j hj hz, K.i_cyclesMk z j hj hz⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, rfl⟩ := πK a
    rw [πn, homologyπ_eq_zero_iff] at ha
    obtain ⟨w, hw⟩ := ha
    rw [im] at hw
    obtain ⟨w', hw'⟩ := inj _ (iK z) ⟨w, hw.symm⟩
    exact (homologyπ_eq_zero_iff K n z).mpr ⟨w', hw'.symm⟩
  · intro b
    obtain ⟨c, rfl⟩ := πL b
    obtain ⟨z, hz, w, hw⟩ := surj _ (iL c)
    obtain ⟨Z, hZ⟩ := mk z hz
    refine ⟨K.homologyπ n Z, ?_⟩
    rw [πn]
    have d0 : L.homologyπ n (c - cyclesMap f n Z) = 0 := by
      refine (homologyπ_eq_zero_iff L n _).mpr ⟨w, ?_⟩
      rw [map_sub, im, hZ]
      exact hw.symm
    rw [map_sub, sub_eq_zero] at d0
    exact d0.symm

theorem eq_zero_of_smul_cube_zero {X : Type*} [TopologicalSpace X] (u : Cube X 0) {a : R}
    (h : a • (cube u : NChains R X 0) = 0) : a = 0 := by
  have z : {u : Cube X 0 | Degenerate u} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h
  rwa [cube, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, degenerateChains, z,
    Finsupp.supported_empty, Submodule.mem_bot, Finsupp.smul_single_one,
    Finsupp.single_eq_zero] at h

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {x : E}

theorem bijective_cube_zero (f : C(E, B))
    (surj : ∀ c : NChains R B 0, ∃ z : NChains R E 0, ∃ w : NChains R B 1,
      c - pushChains f 0 z = boundary R B 0 w)
    (inj : ∀ z : NChains R E 0, (∃ w : NChains R B 1, pushChains f 0 z = boundary R B 0 w) →
      ∃ w' : NChains R E 1, z = boundary R E 0 w') :
    Function.Bijective (homologyMap ((cubeFunctor R).map (TopCat.ofHom f)) 0) := by
  have dz : ∀ (X : TopCat.{u}) (c : ((cubeFunctor R).obj X).X 0), ((cubeFunctor R).obj X).d 0 0 c = 0 := by
    intro X c
    rw [HomologicalComplex.shape _ 0 0 (by simp)]
    rfl
  refine bijective_homologyMap_of_cycles ((cubeFunctor R).map (TopCat.ofHom f)) 0 0
    ChainComplex.next_nat_zero (fun c _ => ?_) (fun z _ hz => ?_)
  · obtain ⟨z, w, h⟩ := surj c
    exact ⟨z, dz (TopCat.of E) z, w, h.trans (cubeFunctor_d (TopCat.of B) 0 w).symm⟩
  · obtain ⟨w, hw⟩ := hz
    obtain ⟨w', h⟩ := inj z ⟨w, hw.trans (cubeFunctor_d (TopCat.of B) 0 w)⟩
    exact ⟨w', h.trans (cubeFunctor_d (TopCat.of E) 0 w').symm⟩

theorem bijective_cube_succ (f : C(E, B)) (n : ℕ)
    (surj : ∀ c : NChains R B (n + 1), boundary R B n c = 0 →
      ∃ z : NChains R E (n + 1), boundary R E n z = 0 ∧ ∃ w : NChains R B (n + 2),
        c - pushChains f (n + 1) z = boundary R B (n + 1) w)
    (inj : ∀ z : NChains R E (n + 1), boundary R E n z = 0 →
      (∃ w : NChains R B (n + 2), pushChains f (n + 1) z = boundary R B (n + 1) w) →
      ∃ w' : NChains R E (n + 2), z = boundary R E (n + 1) w') :
    Function.Bijective (homologyMap ((cubeFunctor R).map (TopCat.ofHom f)) (n + 1)) := by
  refine bijective_homologyMap_of_cycles ((cubeFunctor R).map (TopCat.ofHom f)) (n + 1) n
    (ChainComplex.next_nat_succ n) (fun c hc => ?_) (fun z hz hw => ?_)
  · obtain ⟨z, hz, w, h⟩ := surj c ((cubeFunctor_d (TopCat.of B) n c).symm.trans hc)
    exact ⟨z, (cubeFunctor_d (TopCat.of E) n z).trans hz, w,
      h.trans (cubeFunctor_d (TopCat.of B) (n + 1) w).symm⟩
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨w', h⟩ := inj z ((cubeFunctor_d (TopCat.of E) n z).symm.trans hz)
      ⟨w, hw.trans (cubeFunctor_d (TopCat.of B) (n + 1) w)⟩
    exact ⟨w', h.trans (cubeFunctor_d (TopCat.of E) (n + 1) w').symm⟩

theorem kernel_acyclic (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x)
    {N : ℕ} (hF : FibreAcyclicity R p x N) (m : ℕ) (hm : m < N) (z : NChains R E (m + 1))
    (hz : z ∈ basedChains R x (m + 1))
    (hd : boundary R E m z = 0) (hpz : pushChains p (m + 1) z = 0) :
    ∃ y ∈ basedChains R x (m + 2), pushChains p (m + 2) y = 0 ∧ boundary R E (m + 1) y = z := by
  have key : ∀ k, k ≤ m + 1 → ∀ z ∈ filtChains p x R k (m + 1), boundary R E m z = 0 →
      pushChains p (m + 1) z = 0 →
      ∃ y ∈ basedChains R x (m + 2), pushChains p (m + 2) y = 0 ∧ boundary R E (m + 1) y = z := by
    intro k
    induction k with
    | zero =>
      intro _ z hz hd _
      obtain ⟨d, d1, d2⟩ := hF m hm z (filtChains_zero_le_fiberChains _ hz) hd
      refine ⟨d, ?_, pushChains_fiberChains d1, d2⟩
      exact fiberChains_induction (fun w hw => cube_mem_basedChains hw.1) d1
    | succ j ih =>
      intro hj z hz hd hpz
      have finish : ∀ y ∈ filtChains p x R (j + 1) (m + 2),
          z - boundary R E (m + 1) y ∈ filtChains p x R j (m + 1) →
          ∃ y ∈ basedChains R x (m + 2), pushChains p (m + 2) y = 0 ∧ boundary R E (m + 1) y = z := by
        intro y hy hr
        have py : pushChains p (m + 2) y = 0 := pushChains_filtChains (by omega) hy
        have bb : boundary R E m (boundary R E (m + 1) y) = 0 :=
          LinearMap.congr_fun (boundary_boundary m) y
        have pb : pushChains p (m + 1) (boundary R E (m + 1) y) = 0 := by
          have h := LinearMap.congr_fun (boundary_pushChains p (m + 1)) y
          rw [LinearMap.comp_apply, LinearMap.comp_apply, py, map_zero] at h
          exact h.symm
        obtain ⟨y1, a1, a2, a3⟩ := ih (by omega) _ hr (by rw [map_sub, hd, bb, sub_zero])
          (by rw [map_sub, hpz, pb, sub_zero])
        refine ⟨y + y1, Submodule.add_mem _ (filtChains_le_basedChains _ _ hy) a1,
          by rw [map_add, py, a2, add_zero], ?_⟩
        rw [map_add, a3, add_sub_cancel]
      obtain ⟨q, hq⟩ : ∃ q, m + 1 = j + 1 + q := ⟨m + 1 - (j + 1), by omega⟩
      cases q with
      | zero =>
        obtain rfl : m = j := by omega
        obtain ⟨y, hy, hr⟩ := filtration_step_zero hp hpath (j := m) hz hpz
        exact finish y hy hr
      | succ q =>
        obtain rfl : m = j + 1 + q := by omega
        obtain ⟨y, hy, hr⟩ := filtration_step_succ hp hpath hF (by omega : q < N) hz hd
        exact finish y hy hr
  exact key (m + 1) le_rfl z (basedChains_le_filtChains _ hz) hd hpz

theorem exists_based_lift (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (n : ℕ) (c : NChains R B n)
    (hc : c ∈ basedChains R (p x) n) : ∃ z ∈ basedChains R x n, pushChains p n z = c := by
  obtain ⟨L⟩ := exists_lifting (p := p) (x := x) hp hpath n
  have : basedChains R (p x) n ≤ Submodule.map (pushChains p n) (basedChains R x n) := by
    refine basedChains_induction fun v hv => ?_
    have fib : IsFib p x (ContinuousMap.const (Fin 0 → unitInterval) x) :=
      ⟨isBased_const x 0, fun _ => rfl⟩
    let K := L.K v hv 0 _ fib
    refine ⟨cube (n := n) K.cube, cube_mem_basedChains (n := n) K.based, ?_⟩
    rw [pushChains_cube]
    refine congrArg cube (ContinuousMap.ext fun a => ?_)
    have e : Fin.append a (fun i : Fin 0 => i.elim0) = a :=
      funext fun i => append_apply_of_lt a _ i i.isLt
    have h := K.proj a fun i => i.elim0
    rw [e] at h
    exact h
  exact this hc

theorem bijective_pushHomology [PathConnectedSpace E] [PathConnectedSpace B]
    (hp : IsSerreFibration p) (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x)
    {N : ℕ} (hF : FibreAcyclicity R p x N) (n : ℕ) (hn : n ≤ N) :
    Function.Bijective (homologyMap ((cubeFunctor R).map (TopCat.ofHom p)) n) := by
  obtain ⟨rE, PE, r1, r2, r3, r4⟩ := exists_basedRetraction (R := R) x
  obtain ⟨rB, PB, s1, s2, s3, s4⟩ := exists_basedRetraction (R := R) (p x)
  have dB : ∀ (m : ℕ) (y : NChains R B (m + 2)), boundary R B m (boundary R B (m + 1) y) = 0 :=
    fun m y => LinearMap.congr_fun (boundary_boundary m) y
  have dE : ∀ (m : ℕ) (y : NChains R E (m + 2)), boundary R E m (boundary R E (m + 1) y) = 0 :=
    fun m y => LinearMap.congr_fun (boundary_boundary m) y
  have pd : ∀ (m : ℕ) (y : NChains R E (m + 1)),
      boundary R B m (pushChains p (m + 1) y) = pushChains p m (boundary R E m y) :=
    fun m y => LinearMap.congr_fun (boundary_pushChains p m) y
  cases n with
  | zero =>
    refine bijective_cube_zero p (fun c => ?_) (fun z hz => ?_)
    · obtain ⟨z, _, hz⟩ := exists_based_lift hp hpath 0 (rB 0 c) (s1 0 c)
      refine ⟨z, PB 0 c, ?_⟩
      rw [hz]
      exact (s3 c).symm
    · obtain ⟨w, hw⟩ := hz
      have e1 : z - rE 0 z = boundary R E 0 (PE 0 z) := (r3 z).symm
      have pz0 : pushChains p 0 (rE 0 z) =
          boundary R B 0 (w - pushChains p 1 (PE 0 z)) := by
        rw [map_sub, pd, ← e1, map_sub, ← hw]
        abel
      obtain ⟨b, b1, b2⟩ := exists_based_boundary (p x) 0 _
        (pushChains_mem_basedChains p (r1 0 z)) _ pz0.symm
      obtain ⟨y, y1, y2⟩ := exists_based_lift hp hpath 1 b b1
      have zero : rE 0 z - boundary R E 0 y = 0 := by
        have mem : rE 0 z - boundary R E 0 y ∈ basedChains R x 0 :=
          Submodule.sub_mem _ (r1 0 z) (boundary_mem_basedChains y1)
        have pzero : pushChains p 0 (rE 0 z - boundary R E 0 y) = 0 := by
          rw [map_sub, ← pd, y2, b2, sub_self]
        have span : basedChains R x 0 ≤ Submodule.span R
            {cube (ContinuousMap.const (Fin 0 → unitInterval) x)} := by
          refine basedChains_induction fun u hu => Submodule.subset_span ?_
          refine congrArg cube (ContinuousMap.ext fun t => ?_)
          have : t = vertexPoint fun i => i.elim0 := funext fun i => i.elim0
          rw [this]
          exact hu _
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (span mem)
        rw [← ha] at pzero ⊢
        rw [map_smul, pushChains_cube] at pzero
        rw [eq_zero_of_smul_cube_zero _ pzero, zero_smul]
      refine ⟨PE 0 z + y, ?_⟩
      rw [map_add, ← e1, ← sub_eq_zero.mp zero, sub_add_cancel]
  | succ n =>
    refine bijective_cube_succ p n (fun c hc => ?_) (fun z hz hw => ?_)
    · obtain ⟨c0, c01, c02, b, hb⟩ := exists_based_cycle (p x) n c hc
      obtain ⟨z, z1, z2⟩ := exists_based_lift hp hpath (n + 1) c0 c01
      have bz : boundary R E n z ∈ basedChains R x n := boundary_mem_basedChains z1
      have pbz : pushChains p n (boundary R E n z) = 0 := by rw [← pd, z2, c02]
      have fix : ∃ y ∈ basedChains R x (n + 1), pushChains p (n + 1) y = 0 ∧
          boundary R E n y = boundary R E n z := by
        cases n with
        | zero =>
          refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
          rw [map_zero]
          have span : basedChains R x 0 ≤ Submodule.span R
              {cube (ContinuousMap.const (Fin 0 → unitInterval) x)} := by
            refine basedChains_induction fun u hu => Submodule.subset_span ?_
            refine congrArg cube (ContinuousMap.ext fun t => ?_)
            have : t = vertexPoint fun i => i.elim0 := funext fun i => i.elim0
            rw [this]
            exact hu _
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (span bz)
          rw [← ha] at pbz ⊢
          rw [map_smul, pushChains_cube] at pbz
          rw [eq_zero_of_smul_cube_zero _ pbz, zero_smul]
        | succ n => exact kernel_acyclic hp hpath hF n (by omega) _ bz (dE n z) pbz
      obtain ⟨y, _, y2, y3⟩ := fix
      refine ⟨z - y, ?_, b, ?_⟩
      · rw [map_sub, y3, sub_self]
      · rw [map_sub, y2, sub_zero, z2]
        exact hb
    · obtain ⟨w, hw⟩ := hw
      obtain ⟨z0, z01, z02, a, ha⟩ := exists_based_cycle x n z hz
      have pz0 : pushChains p (n + 1) z0 =
          boundary R B (n + 1) (w - pushChains p (n + 2) a) := by
        rw [map_sub, pd, ← ha, map_sub, ← hw]
        abel
      obtain ⟨b, b1, b2⟩ := exists_based_boundary (p x) (n + 1) _
        (pushChains_mem_basedChains p z01) _ pz0.symm
      obtain ⟨y, y1, y2⟩ := exists_based_lift hp hpath (n + 2) b b1
      obtain ⟨t, _, _, t3⟩ := kernel_acyclic hp hpath hF n (by omega) (z0 - boundary R E (n + 1) y)
        (Submodule.sub_mem _ z01 (boundary_mem_basedChains y1)) (by rw [map_sub, z02, dE, sub_zero])
        (by rw [map_sub, ← pd, y2, b2, sub_self])
      refine ⟨a + y + t, ?_⟩
      rw [map_add, map_add, t3, ← ha]
      abel

theorem bijective_rationalHomologyMap_of_fibre [PathConnectedSpace E] [PathConnectedSpace B]
    (hp : IsSerreFibration p) (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x)
    {N : ℕ} (hF : FibreAcyclicity ℚ p x N) (n : ℕ) (hn : n ≤ N) :
    Function.Bijective (rationalHomologyMap (TopCat.ofHom p) n) := by
  have nat := cubeHomologyIso_natural (R := ℚ) (TopCat.ofHom p) n
  have h := bijective_pushHomology (R := ℚ) hp hpath hF n hn
  have : IsIso (homologyMap ((cubeFunctor ℚ).map (TopCat.ofHom p)) n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  have i : IsIso (homologyMap ((singularFunctor ℚ).map (TopCat.ofHom p)) n) := by
    have e : homologyMap ((singularFunctor ℚ).map (TopCat.ofHom p)) n =
        (cubeHomologyIso ℚ (TopCat.of E) n).inv ≫
          homologyMap ((cubeFunctor ℚ).map (TopCat.ofHom p)) n ≫
          (cubeHomologyIso ℚ (TopCat.of B) n).hom := by
      rw [nat, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mp i

end Novikov.Serre
