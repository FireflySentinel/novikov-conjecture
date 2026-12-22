module

public import Novikov.SerreClass.PropSix
public import Novikov.SerreClass.PathFibration
public import Novikov.SerreClass.Aspherical
public import Novikov.SerreClass.KillHomotopy

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

def AcyclicUpTo (T : Type u) [TopologicalSpace T] (N : ℕ) : Prop :=
  ∀ i < N, ∀ z : NChains ℚ T (i + 1), boundary ℚ T i z = 0 →
    ∃ b : NChains ℚ T (i + 2), boundary ℚ T (i + 1) b = z

theorem subsingleton_cubeHomology_iff (T : Type u) [TopologicalSpace T] (i : ℕ) :
    Subsingleton (((cubeFunctor ℚ).obj (TopCat.of T)).homology (i + 1)) ↔
      ∀ z : NChains ℚ T (i + 1), boundary ℚ T i z = 0 →
        ∃ b : NChains ℚ T (i + 2), boundary ℚ T (i + 1) b = z := by
  set K := (cubeFunctor ℚ).obj (TopCat.of T) with hK
  have πs : Function.Surjective (K.homologyπ (i + 1)) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have dz : ∀ z : K.cycles (i + 1), K.d (i + 1) i (K.iCycles (i + 1) z) = 0 := fun z =>
    ConcreteCategory.congr_hom (K.iCycles_d (i + 1) i) z
  constructor
  · intro h z hz
    have hz' : K.d (i + 1) i z = 0 := (cubeFunctor_d (TopCat.of T) i z).trans hz
    let Z := K.cyclesMk (i := i + 1) z i (ChainComplex.next_nat_succ i) hz'
    have iZ : K.iCycles (i + 1) Z = z := K.i_cyclesMk z i (ChainComplex.next_nat_succ i) hz'
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff K (i + 1) Z).mp (Subsingleton.elim _ _)
    exact ⟨w, (cubeFunctor_d (TopCat.of T) (i + 1) w).symm.trans (hw.trans iZ)⟩
  · intro h
    have zero : ∀ a : K.homology (i + 1), a = 0 := by
      intro a
      obtain ⟨Z, rfl⟩ := πs a
      obtain ⟨b, hb⟩ := h (K.iCycles (i + 1) Z)
        ((cubeFunctor_d (TopCat.of T) i _).symm.trans (dz Z))
      exact (homologyπ_eq_zero_iff K (i + 1) Z).mpr
        ⟨b, (cubeFunctor_d (TopCat.of T) (i + 1) b).trans hb⟩
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem acyclicUpTo_iff (T : Type u) [TopologicalSpace T] (N : ℕ) :
    AcyclicUpTo T N ↔ ∀ i < N, Subsingleton (rationalHomology (TopCat.of T) (i + 1)) := by
  have e : ∀ i, Subsingleton (rationalHomology (TopCat.of T) (i + 1)) ↔
      Subsingleton (((cubeFunctor ℚ).obj (TopCat.of T)).homology (i + 1)) := fun i =>
    (cubeHomologyIso ℚ (TopCat.of T) (i + 1)).toLinearEquiv.toEquiv.subsingleton_congr.symm
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [e, subsingleton_cubeHomology_iff]

theorem bijective_rationalHomologyMap_of_inverse {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (r : C(B, A)) (h1 : r.comp f = ContinuousMap.id A)
    (h2 : (f.comp r).Homotopic (ContinuousMap.id B)) (n : ℕ) :
    Function.Bijective (rationalHomologyMap (TopCat.ofHom f) n) := by
  have i : IsIso (homologyMap ((singularFunctor ℚ).map (TopCat.ofHom f)) n) := by
    refine ⟨homologyMap ((singularFunctor ℚ).map (TopCat.ofHom r)) n, ?_, ?_⟩
    · rw [← homologyMap_comp, ← (singularFunctor ℚ).map_comp,
        show TopCat.ofHom f ≫ TopCat.ofHom r = 𝟙 (TopCat.of A) from
          TopCat.hom_ext h1, (singularFunctor ℚ).map_id, homologyMap_id]
    · obtain ⟨H⟩ := h2
      have G : TopCat.Homotopy (TopCat.ofHom r ≫ TopCat.ofHom f) (𝟙 (TopCat.of B)) := H
      have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor G
        rationalCoefficient.{u} n
      change homologyMap ((singularFunctor ℚ).map (TopCat.ofHom r ≫ TopCat.ofHom f)) n =
        homologyMap ((singularFunctor ℚ).map (𝟙 (TopCat.of B))) n at e
      rw [← homologyMap_comp, ← (singularFunctor ℚ).map_comp, e, (singularFunctor ℚ).map_id,
        homologyMap_id]
  exact (ConcreteCategory.isIso_iff_bijective _).mp i

theorem bijective_homotopyGroupMap_of_inverse {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (r : C(B, A)) (a : A) (h1 : r.comp f = ContinuousMap.id A)
    (H : (f.comp r).HomotopyRel (ContinuousMap.id B) {f a}) (n : ℕ) :
    Function.Bijective (homotopyGroupMap f a n) := by
  have rf : ∀ x, r (f x) = x := fun x => DFunLike.congr_fun h1 x
  constructor
  · intro u v h
    induction u using Quotient.inductionOn with
    | h u =>
      induction v using Quotient.inductionOn with
      | h v =>
        refine Quotient.sound ?_
        obtain ⟨G⟩ := (Quotient.exact h : GenLoop.Homotopic (genLoopMap f a u) (genLoopMap f a v))
        refine ⟨{ toContinuousMap := r.comp G.toContinuousMap, map_zero_left := fun y => ?_
                  map_one_left := fun y => ?_, prop' := fun s y hy => ?_ }⟩
        · change r (G.toHomotopy (0, y)) = u.1 y
          rw [G.toHomotopy.apply_zero]
          exact rf _
        · change r (G.toHomotopy (1, y)) = v.1 y
          rw [G.toHomotopy.apply_one]
          exact rf _
        · change r (G.toHomotopy (s, y)) = u.1 y
          exact (congrArg r (G.eq_fst s hy)).trans (rf _)
  · intro c
    induction c using Quotient.inductionOn with
    | h c =>
      have bd : ∀ y ∈ Cube.boundary (Fin (n + 1)), r (c.1 y) = a := fun y hy =>
        (congrArg r (c.2 y hy)).trans (rf a)
      let g : GenLoop (Fin (n + 1)) A a := ⟨r.comp c.1, bd⟩
      refine ⟨⟦g⟧, ?_⟩
      change (⟦genLoopMap f a g⟧ : HomotopyGroup (Fin (n + 1)) B (f a)) = ⟦c⟧
      refine Quotient.sound ?_
      have mem : ∀ y ∈ Cube.boundary (Fin (n + 1)), c.1 y ∈ ({f a} : Set B) := fun y hy =>
        c.2 y hy
      refine ⟨{ toContinuousMap := H.toHomotopy.toContinuousMap.comp
                  ((ContinuousMap.id I).prodMap c.1)
                map_zero_left := fun y => H.toHomotopy.apply_zero _
                map_one_left := fun y => H.toHomotopy.apply_one _
                prop' := fun s y hy => ?_ }⟩
      change H.toHomotopy (s, c.1 y) = f (r (c.1 y))
      exact H.eq_fst s (mem y hy)

def pathShrinkRel {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    ((pathSection f).comp (pathRetraction f)).HomotopyRel
      (ContinuousMap.id (MappingPathSpace f)) {pathSection f x} where
  toHomotopy := pathShrink f
  prop' s z hz := by
    obtain rfl : z = pathSection f x := hz
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
    rfl

theorem bijective_homotopyGroupMap_pathSection {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) (n : ℕ) :
    Function.Bijective (homotopyGroupMap (pathSection f) x n) :=
  bijective_homotopyGroupMap_of_inverse (pathSection f) (pathRetraction f) x
    (pathRetraction_comp_pathSection f) (pathShrinkRel f x) n

theorem bijective_rationalHomologyMap_pathSection {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    Function.Bijective (rationalHomologyMap (TopCat.ofHom (pathSection f)) n) :=
  bijective_rationalHomologyMap_of_inverse (pathSection f) (pathRetraction f)
    (pathRetraction_comp_pathSection f) ⟨pathShrink f⟩ n

theorem pathConnectedSpace_mappingPathSpace {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) [PathConnectedSpace X] :
    PathConnectedSpace (MappingPathSpace f) := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  have join : ∀ z : MappingPathSpace f, Joined (pathSection f z.1.1) z := fun z =>
    ⟨{ toFun := fun t => pathShrink f (t, z)
       continuous_toFun := (pathShrink f).continuous.comp (continuous_id.prodMk continuous_const)
       source' := (pathShrink f).apply_zero z
       target' := (pathShrink f).apply_one z }⟩
  exact ⟨⟨pathSection f x0⟩, fun a b => ((join a).symm.trans
    ((PathConnectedSpace.joined a.1.1 b.1.1).map (pathSection f).continuous)).trans (join b)⟩

theorem homotopyGroupMap_pathEnd {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) (a : π_ (n + 1) X x) :
    homotopyGroupMap (pathEnd f) (pathSection f x) n
      (homotopyGroupMap (pathSection f) x n a) = homotopyGroupMap f x n a := by
  induction a using Quotient.inductionOn with
  | h a => rfl

theorem fibreAcyclicity_of_acyclic {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (e : E) [PathConnectedSpace (Fibre p e)] {N : ℕ}
    (h : AcyclicUpTo (Fibre p e) N) : FibreAcyclicity ℚ p e N := by
  classical
  let ι := fibreInclusion p e
  have ρ : ∀ n, ∃ ρ : NChains ℚ E n →ₗ[ℚ] NChains ℚ (Fibre p e) n,
      ∀ c, ρ (pushChains ι n c) = c := by
    intro n
    let back : Cube E n → NChains ℚ (Fibre p e) n := fun u =>
      if hu : ∀ y, p (u y) = p e then
        cube ⟨fun y => ⟨u y, hu y⟩, u.continuous.subtype_mk _⟩ else 0
    have deg : ∀ u : Cube E n, Degenerate u → back u = 0 := by
      intro u hu
      simp only [back]
      split_ifs with h
      swap
      · rfl
      cases n with
      | zero => exact hu.elim
      | succ n =>
        obtain ⟨v, rfl⟩ := hu
        have hv : ∀ y, p (v y) = p e := fun y => by
          have := h (faceInclusion (Fin.last n) false y)
          change p (v (Fin.init (faceInclusion (Fin.last n) false y))) = p e at this
          rwa [faceInclusion_apply, Fin.insertNth_last', Fin.init_snoc] at this
        refine cube_degenerate ⟨⟨fun y => ⟨v y, hv y⟩, v.continuous.subtype_mk _⟩, ?_⟩
        exact ContinuousMap.ext fun y => rfl
    refine ⟨NChains.lift back deg, fun c => ?_⟩
    have key : (NChains.lift back deg).comp (pushChains ι n) = LinearMap.id := by
      refine NChains.hom_ext fun w => ?_
      rw [LinearMap.comp_apply, pushChains_cube, NChains.lift_cube, LinearMap.id_apply]
      exact dite_eq_left fun y => (w y).2
    exact LinearMap.congr_fun key c
  intro q hq c hc hd
  have image : fiberChains p e ℚ (q + 1) ≤
      (basedChains ℚ (fibreBase p e) (q + 1)).map (pushChains ι (q + 1)) := by
    refine fiberChains_induction fun w hw => ?_
    let w' : Cube (Fibre p e) (q + 1) := ⟨fun y => ⟨w y, hw.2 y⟩, w.continuous.subtype_mk _⟩
    exact ⟨cube w', cube_mem_basedChains fun ω => Subtype.ext (hw.1 ω), pushChains_cube _ _⟩
  obtain ⟨c0, c0b, ec⟩ := image hc
  have d0 : boundary ℚ (Fibre p e) q c0 = 0 := by
    obtain ⟨r, hr⟩ := ρ q
    have h1 : pushChains ι q (boundary ℚ (Fibre p e) q c0) = 0 := by
      have h2 := LinearMap.congr_fun (boundary_pushChains ι q) c0
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ec, hd] at h2
      exact h2.symm
    rw [← hr (boundary ℚ (Fibre p e) q c0), h1, map_zero]
  obtain ⟨b, hb⟩ := h q hq c0 d0
  obtain ⟨b', b'b, hb'⟩ := exists_based_boundary (fibreBase p e) (q + 1) c0 c0b b hb
  refine ⟨pushChains ι (q + 2) b', ?_, ?_⟩
  · have : basedChains ℚ (fibreBase p e) (q + 2) ≤
        (fiberChains p e ℚ (q + 2)).comap (pushChains ι (q + 2)) := by
      refine basedChains_induction fun u hu => ?_
      rw [Submodule.mem_comap, pushChains_cube]
      exact cube_mem_fiberChains ⟨fun ω => congrArg Subtype.val (hu ω), fun y => (u y).2⟩
    exact this b'b
  · have h2 := LinearMap.congr_fun (boundary_pushChains ι (q + 1)) b'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hb', ec] at h2
    exact h2

theorem bijective_rationalHomologyMap_of_acyclicFibre {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] [PathConnectedSpace E] [PathConnectedSpace B] {p : C(E, B)} {e : E}
    (hp : IsSerreFibration p) [PathConnectedSpace (Fibre p e)] {N : ℕ}
    (h : AcyclicUpTo (Fibre p e) N) (n : ℕ) (hn : n ≤ N) :
    Function.Bijective (rationalHomologyMap (TopCat.ofHom p) n) := by
  refine bijective_rationalHomologyMap_of_fibre hp (x := e) (fun e' he' => ?_)
    (fibreAcyclicity_of_acyclic p e h) n hn
  let γ := PathConnectedSpace.somePath (⟨e', he'⟩ : Fibre p e) (fibreBase p e)
  refine ⟨(γ.map (fibreInclusion p e).continuous).cast rfl rfl, fun t => (γ t).2⟩

theorem acyclicUpTo_punit (N : ℕ) : AcyclicUpTo PUnit.{u + 1} N := by
  refine (acyclicUpTo_iff _ N).mpr fun i _ => ?_
  have : Limits.IsZero (rationalHomology (TopCat.of PUnit.{u + 1}) (i + 1)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℚ) (i + 1) rationalCoefficient.{u} (TopCat.of PUnit.{u + 1})
      (Nat.succ_ne_zero i)
  exact ModuleCat.subsingleton_of_isZero this

theorem acyclicUpTo_of_bijective {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {N : ℕ}
    (hf : ∀ n ≤ N, Function.Bijective (rationalHomologyMap (TopCat.ofHom f) n)) :
    (AcyclicUpTo A N → AcyclicUpTo B N) ∧ (AcyclicUpTo B N → AcyclicUpTo A N) := by
  simp only [acyclicUpTo_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i hi
    exact (Equiv.ofBijective _ (hf (i + 1) hi)).symm.subsingleton
  · have := h i hi
    exact (Equiv.ofBijective _ (hf (i + 1) hi)).subsingleton

theorem acyclic_of_single_homotopyGroup (m : ℕ) :
    ∀ (Y : Type u) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y),
      (∀ k, k ≠ m → Subsingleton (π_ (k + 1) Y y)) → Finite (π_ (m + 1) Y y) →
      ∀ N, AcyclicUpTo Y N := by
  induction m with
  | zero =>
    intro Y _ _ y triv fin N i _ z hz
    have : Finite (π_ 1 Y y) := fin
    exact exists_boundary_of_aspherical y (fun n => triv (n + 1) (Nat.succ_ne_zero n)) i z hz
  | succ m ih =>
    intro Y _ _ y triv fin N
    let c : C(PUnit.{u + 1}, Y) := ContinuousMap.const _ y
    let p := pathEnd c
    let e := pathSection c PUnit.unit
    have pc : PathConnectedSpace (MappingPathSpace c) := pathConnectedSpace_mappingPathSpace c
    have hp : IsSerreFibration p := isSerreFibration_pathEnd c
    have trivP : ∀ n, Subsingleton (π_ (n + 1) (MappingPathSpace c) e) := by
      intro n
      have : Subsingleton (π_ (n + 1) PUnit.{u + 1} PUnit.unit) := by
        refine ⟨fun a b => ?_⟩
        induction a using Quotient.inductionOn with
        | h a =>
          induction b using Quotient.inductionOn with
          | h b =>
            have : a = b := GenLoop.ext _ _ fun _ => rfl
            rw [this]
      exact (Equiv.ofBijective _ (bijective_homotopyGroupMap_pathSection c PUnit.unit
        n)).symm.subsingleton
    have pe : p e = y := rfl
    have t1 : Subsingleton (π_ 1 Y (p e)) := triv 0 (Nat.succ_ne_zero m).symm
    have fc : PathConnectedSpace (Fibre p e) := pathConnectedSpace_fibre hp
    have triv' : ∀ k, k ≠ m → Subsingleton (π_ (k + 1) (Fibre p e) (fibreBase p e)) := by
      intro k hk
      have := trivP k
      have : Subsingleton (π_ (k + 2) Y (p e)) := triv (k + 1) (by omega)
      exact subsingleton_homotopyGroup_fibre hp k (fun a b _ => Subsingleton.elim a b)
        fun b => ⟨1, Subsingleton.elim _ _⟩
    have fin' : Finite (π_ (m + 1) (Fibre p e) (fibreBase p e)) := by
      have := trivP m
      have : Finite (π_ (m + 2) Y (p e)) := fin
      refine finite_homotopyGroup_fibre hp m inferInstance ?_
      infer_instance
    have hF := ih (Fibre p e) (fibreBase p e) triv' fin' N
    have bij := bijective_rationalHomologyMap_of_acyclicFibre hp hF
    have aP : AcyclicUpTo (MappingPathSpace c) N :=
      (acyclicUpTo_of_bijective (pathSection c)
        fun n _ => bijective_rationalHomologyMap_pathSection c n).1 (acyclicUpTo_punit N)
    exact (acyclicUpTo_of_bijective p bij).1 aP

theorem acyclic_of_finite_homotopyGroups (N : ℕ) (T : Type u) [TopologicalSpace T]
    [PathConnectedSpace T] (x : T) (h1 : Subsingleton (π_ 1 T x))
    (fin : ∀ k, Finite (π_ (k + 1) T x)) : AcyclicUpTo T N := by
  have key : ∀ (d m : ℕ), 1 ≤ m → N ≤ m + d →
      ∀ (T : Type u) [TopologicalSpace T] [PathConnectedSpace T] (x : T),
        (∀ k < m, Subsingleton (π_ (k + 1) T x)) → (∀ k, Finite (π_ (k + 1) T x)) →
        AcyclicUpTo T N := by
    intro d
    induction d with
    | zero =>
      intro m _ hN T _ _ x triv _ i hi z hz
      exact exists_boundary_of_connected x (m + 1) (fun k hk => triv k (by omega)) i (by omega)
        z hz
    | succ d ih =>
      intro m hm hN T _ _ x triv fin
      let f := Killed.inclusion (m + 1) (TopCat.of T)
      let Y := Killed (m + 1) (TopCat.of T)
      have : PathConnectedSpace (TopCat.of T) := inferInstanceAs (PathConnectedSpace T)
      have pcY : PathConnectedSpace Y := Killed.pathConnectedSpace
      have iso : ∀ k, k ≤ m → Function.Bijective (homotopyGroupMap f x k) := fun k hk =>
        Killed.bijective_homotopyGroupMap (n := m + 1) (Z := TopCat.of T) x k (by omega)
      have high : ∀ k, m < k → Subsingleton (π_ (k + 1) Y (f x)) := by
        intro k hk
        have h := Killed.subsingleton_homotopyGroup (n := m + 1) (Z := TopCat.of T) x (k - m - 1)
        have e : m + 1 + 1 + (k - m - 1) = k + 1 := by omega
        rwa [e] at h
      have trivY : ∀ k, k ≠ m → Subsingleton (π_ (k + 1) Y (f x)) := by
        intro k hk
        rcases Nat.lt_or_gt_of_ne hk with h | h
        · have : Subsingleton (π_ (k + 1) T x) := triv k h
          exact (Equiv.ofBijective _ (iso k h.le)).symm.subsingleton
        · exact high k h
      have finY : Finite (π_ (m + 1) Y (f x)) := by
        have := fin m
        exact Finite.of_surjective _ (iso m le_rfl).2
      have aY : AcyclicUpTo Y N := acyclic_of_single_homotopyGroup m Y (f x) trivY finY N
      let p := pathEnd f
      let s := pathSection f
      let e := s x
      have hp : IsSerreFibration p := isSerreFibration_pathEnd f
      have pc : PathConnectedSpace (MappingPathSpace f) := pathConnectedSpace_mappingPathSpace f
      have sb : ∀ k, Function.Bijective (homotopyGroupMap s x k) := fun k =>
        bijective_homotopyGroupMap_pathSection f x k
      have comp : ∀ k a, homotopyGroupMap p e k (homotopyGroupMap s x k a) =
          homotopyGroupMap f x k a := fun k a => homotopyGroupMap_pathEnd f x k a
      have pinj : ∀ k, k ≤ m → Function.Injective (homotopyGroupMap p e k) := by
        intro k hk a b h
        obtain ⟨a', rfl⟩ := (sb k).2 a
        obtain ⟨b', rfl⟩ := (sb k).2 b
        rw [comp, comp] at h
        rw [(iso k hk).1 h]
      have psurj : ∀ k, k ≤ m + 1 → Function.Surjective (homotopyGroupMap p e k) := by
        intro k hk b
        by_cases h : k ≤ m
        · obtain ⟨a, ha⟩ := (iso k h).2 b
          exact ⟨homotopyGroupMap s x k a, (comp k a).trans ha⟩
        · have : Subsingleton (π_ (k + 1) Y (p e)) := high k (by omega)
          exact ⟨1, Subsingleton.elim _ _⟩
      have t1 : Subsingleton (π_ 1 Y (p e)) := trivY 0 (by omega)
      have fc : PathConnectedSpace (Fibre p e) := pathConnectedSpace_fibre hp
      have trivF : ∀ k < m + 1, Subsingleton (π_ (k + 1) (Fibre p e) (fibreBase p e)) :=
        fun k hk => subsingleton_homotopyGroup_fibre hp k (pinj k (by omega))
          (psurj (k + 1) (by omega))
      have finF : ∀ k, Finite (π_ (k + 1) (Fibre p e) (fibreBase p e)) := by
        intro k
        by_cases h : k < m + 1
        · have := trivF k h
          infer_instance
        have : Finite (π_ (k + 1) (MappingPathSpace f) e) := by
          have := fin k
          exact Finite.of_surjective _ (sb k).2
        have : Subsingleton (π_ (k + 2) Y (p e)) := high (k + 1) (by omega)
        refine finite_homotopyGroup_fibre hp k inferInstance ?_
        infer_instance
      have aF : AcyclicUpTo (Fibre p e) N :=
        ih (m + 1) (by omega) (by omega) (Fibre p e) (fibreBase p e) trivF finF
      have bij := bijective_rationalHomologyMap_of_acyclicFibre hp aF
      have aE : AcyclicUpTo (MappingPathSpace f) N := (acyclicUpTo_of_bijective p bij).2 aY
      exact (acyclicUpTo_of_bijective s
        fun n _ => bijective_rationalHomologyMap_pathSection f n).2 aE
  refine key N 1 le_rfl (by omega) T x (fun k hk => ?_) fin
  obtain rfl : k = 0 := by omega
  exact h1

theorem subsingleton_pi_one (T : Type u) [TopologicalSpace T] [SimplyConnectedSpace T] (x : T) :
    Subsingleton (π_ 1 T x) := by
  have : Subsingleton (Path.Homotopic.Quotient x x) := by
    refine ⟨fun a b => ?_⟩
    induction a using Path.Homotopic.Quotient.ind with
    | mk a =>
      induction b using Path.Homotopic.Quotient.ind with
      | mk b => exact Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic a b)
  exact ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
    CategoryTheory.End.homEquiv).subsingleton

theorem bijective_rationalHomologyMap {X Y : TopCat.{u}} [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] (f : X ⟶ Y) (x : X)
    (hker : ∀ n, Finite (homotopyGroupMap f.hom x (n + 1)).ker)
    (hcoker : ∀ n, (homotopyGroupMap f.hom x (n + 1)).range.FiniteIndex)
    (h₂ : Function.Surjective (homotopyGroupMap f.hom x 1)) (n : ℕ) :
    Function.Bijective (rationalHomologyMap f n) := by
  let g : C(X, Y) := f.hom
  let p := pathEnd g
  let s := pathSection g
  let e := s x
  have hp : IsSerreFibration p := isSerreFibration_pathEnd g
  have pc : PathConnectedSpace (MappingPathSpace g) := pathConnectedSpace_mappingPathSpace g
  have sb : ∀ k, Function.Bijective (homotopyGroupMap s x k) := fun k =>
    bijective_homotopyGroupMap_pathSection g x k
  have comp : ∀ k a, homotopyGroupMap p e k (homotopyGroupMap s x k a) =
      homotopyGroupMap g x k a := fun k a => homotopyGroupMap_pathEnd g x k a
  have t1 : Subsingleton (π_ 1 Y (p e)) := subsingleton_pi_one Y (p e)
  have fc : PathConnectedSpace (Fibre p e) := pathConnectedSpace_fibre hp
  have range : ∀ k, (homotopyGroupMap p e k).range = (homotopyGroupMap g x k).range := by
    intro k
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a', rfl⟩ := (sb k).2 a
      exact ⟨a', (comp k a').symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, comp k a⟩
  have simple : Subsingleton (π_ 1 (Fibre p e) (fibreBase p e)) := by
    have : Subsingleton (π_ 1 X x) := subsingleton_pi_one X x
    have : Subsingleton (π_ 1 (MappingPathSpace g) e) :=
      (Equiv.ofBijective _ (sb 0)).symm.subsingleton
    refine subsingleton_homotopyGroup_fibre hp 0 (fun a b _ => Subsingleton.elim a b) fun b => ?_
    obtain ⟨a, ha⟩ := h₂ b
    exact ⟨_, (comp 1 a).trans ha⟩
  have fin : ∀ k, Finite (π_ (k + 1) (Fibre p e) (fibreBase p e)) := by
    intro k
    cases k with
    | zero => infer_instance
    | succ k =>
      refine finite_homotopyGroup_fibre hp (k + 1) ?_ ?_
      · let φ : (homotopyGroupMap g x (k + 1)).ker → (homotopyGroupMap p e (k + 1)).ker := fun a =>
          ⟨homotopyGroupMap s x (k + 1) a.1, (comp (k + 1) a.1).trans a.2⟩
        have : Function.Surjective φ := by
          rintro ⟨b, hb⟩
          obtain ⟨a, rfl⟩ := (sb (k + 1)).2 b
          exact ⟨⟨a, (comp (k + 1) a).symm.trans hb⟩, rfl⟩
        have : Finite (homotopyGroupMap g x (k + 1)).ker := hker k
        exact Finite.of_surjective φ ‹_›
      · rw [range]
        exact hcoker (k + 1)
  have bij : ∀ m, Function.Bijective (rationalHomologyMap (TopCat.ofHom p) m) := fun m =>
    bijective_rationalHomologyMap_of_acyclicFibre hp
      (acyclic_of_finite_homotopyGroups m (Fibre p e) (fibreBase p e) simple fin) m le_rfl
  have e' : f = TopCat.ofHom s ≫ TopCat.ofHom p := rfl
  have h : ∀ a, rationalHomologyMap f n a = rationalHomologyMap (TopCat.ofHom p) n
      (rationalHomologyMap (TopCat.ofHom s) n a) := by
    intro a
    have c := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
      rationalCoefficient.{u}).map_comp (TopCat.ofHom s) (TopCat.ofHom p)
    exact ConcreteCategory.congr_hom (e' ▸ c) a
  rw [funext h]
  exact (bij n).comp (bijective_rationalHomologyMap_pathSection g n)

end Novikov.Serre
