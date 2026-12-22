module

public import Novikov.WallSurgery.Tori.Normal.GrassCover
public import Novikov.HomotopySphere.Framed.GrassmannHomotopy
public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.SerreClass.HomotopyMap
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Function Topology Novikov.ThomSpace
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Tori

variable {m K : ℕ}

instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)

instance : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

instance (k : ℕ) : ContractibleSpace (Fin k → I) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨0, ⟨?_⟩⟩
  exact
    { toFun := fun p i => unitInterval.symm p.1 * p.2 i
      continuous_toFun := continuous_pi fun i =>
        (unitInterval.continuous_symm.comp continuous_fst).mul
          ((continuous_apply i).comp continuous_snd)
      map_zero_left := fun t => funext fun i => by
        change unitInterval.symm 0 * t i = t i
        rw [unitInterval.symm_zero, one_mul]
      map_one_left := fun t => funext fun i => by
        change unitInterval.symm 1 * t i = 0
        rw [unitInterval.symm_one, zero_mul] }

theorem pathConnectedSpace_normalGrass {K m : ℕ} (h : K < m) :
    PathConnectedSpace (NormalGrass m K) := by
  have : PathConnectedSpace (Frame m K) := Novikov.PontryaginDef.frame_pathConnected m K h
  have : PathConnectedSpace (OrientedPlane m K) :=
    (Quotient.mk_surjective (s := frameSetoid m K)).pathConnectedSpace continuous_quotient_mk'
  exact planeForget_surjective.pathConnectedSpace (planeForget m K).continuous

theorem exists_mem_boundary_path {k : ℕ} (hk : 2 ≤ k) {t : Fin k → I} (ht : t ∈ Cube.boundary (Fin k)) :
    JoinedIn (Cube.boundary (Fin k)) 0 t := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have seg : ∀ (a b : Fin k → I) (i : Fin k), a i = b i → (a i = 0 ∨ a i = 1) →
      JoinedIn (Cube.boundary (Fin k)) a b := by
    intro a b i hab hi
    have hc : ∀ j, ∃ p : Path (a j) (b j), a j = b j → ∀ s, p s = a j := by
      intro j
      by_cases h : a j = b j
      · exact ⟨(Path.refl (a j)).cast rfl h.symm, fun _ _ => rfl⟩
      · exact ⟨PathConnectedSpace.somePath _ _, fun h' => absurd h' h⟩
    choose p hp using hc
    refine ⟨Path.pi p, fun s => ⟨i, ?_⟩⟩
    change p i s = 0 ∨ p i s = 1
    rw [hp i hab s]
    exact hi
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := exists_ne i
  set u : Fin k → I := Function.update 0 i (t i) with hu
  have h₁ : JoinedIn (Cube.boundary (Fin k)) u t :=
    seg u t i (by rw [hu, Function.update_self]) (by rw [hu, Function.update_self]; exact hi)
  have h₂ : JoinedIn (Cube.boundary (Fin k)) 0 u :=
    seg 0 u j (by rw [hu, Function.update_of_ne hj]) (Or.inl rfl)
  exact h₂.trans h₁

theorem exists_genLoop_lift (hK : 0 < K) {k : ℕ} (hk : 2 ≤ k) (e₀ : OrientedPlane m K)
    (a : GenLoop (Fin k) (NormalGrass m K) (planeForget m K e₀)) :
    ∃ b : GenLoop (Fin k) (OrientedPlane m K) e₀, Novikov.Serre.genLoopMap (planeForget m K) e₀ b
      = a := by
  have h0 : (0 : Fin k → I) ∈ Cube.boundary (Fin k) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := (isCoveringMap_planeForget (m := m) hK).existsUnique_continuousMap_lifts
    a.1 0 e₀ (a.2 0 h0).symm
  have hcov := isCoveringMap_planeForget (m := m) hK
  have hb : ∀ t ∈ Cube.boundary (Fin k), L t = e₀ := by
    intro t ht
    obtain ⟨γ, hγ⟩ := exists_mem_boundary_path hk ht
    have h := hcov.eq_of_comp_eq (g₁ := fun s => L (γ s)) (g₂ := fun _ : I => e₀)
      (L.continuous.comp γ.continuous) continuous_const
      (funext fun s => (congrFun hL (γ s)).trans (a.2 _ (hγ s))) 0
      (by rw [γ.source, hL0])
    have h1 := congrFun h 1
    rwa [γ.target] at h1
  refine ⟨⟨L, hb⟩, GenLoop.ext _ _ fun t => ?_⟩
  exact congrFun hL t

theorem finite_pi_one_normalGrass (hK : 0 < K) (h : K + 2 ≤ m) (x : NormalGrass m K) :
    Finite (HomotopyGroup (Fin 1) (NormalGrass m K) x) := by
  obtain ⟨e₀, rfl⟩ := planeForget_surjective x
  have : SimplyConnectedSpace (OrientedPlane m K) :=
    Novikov.HomotopySphere.simplyConnectedSpace_orientedPlane m K (m - K) hK (by omega) (by omega)
  have hcov := isCoveringMap_planeForget (m := m) hK
  have h0 : (0 : Fin 1 → I) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
  have h1 : (fun _ => 1 : Fin 1 → I) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inr rfl⟩
  have hl : ∀ a : GenLoop (Fin 1) (NormalGrass m K) (planeForget m K e₀),
      ∃ L : C(Fin 1 → I, OrientedPlane m K), L 0 = e₀ ∧ planeForget m K ∘ L = a.1 := by
    intro a
    obtain ⟨L, hL, -⟩ := hcov.existsUnique_continuousMap_lifts a.1 0 e₀ (a.2 0 h0).symm
    exact ⟨L, hL⟩
  choose L hL0 hL using hl
  have hfib : Finite {w : OrientedPlane m K // planeForget m K w = planeForget m K e₀} := by
    have hs : {w : OrientedPlane m K | planeForget m K w = planeForget m K e₀} ⊆
        {e₀, planeFlip m K e₀} := fun w hw => eq_or_eq_planeFlip hK (Eq.symm hw)
    exact (((finite_singleton _).insert _).subset hs).to_subtype
  set f : GenLoop (Fin 1) (NormalGrass m K) (planeForget m K e₀) →
      {w : OrientedPlane m K // planeForget m K w = planeForget m K e₀} :=
    fun a => ⟨L a fun _ => 1, (congrFun (hL a) _).trans (a.2 _ h1)⟩ with hf
  have hhom : ∀ a b, f a = f b → GenLoop.Homotopic a b := by
    intro a b hab
    have e : L a (fun _ => 1) = L b (fun _ => 1) := congrArg Subtype.val hab
    let P : ∀ c : GenLoop (Fin 1) (NormalGrass m K) (planeForget m K e₀),
        L c (fun _ => 1) = L a (fun _ => 1) → Path e₀ (L a fun _ => 1) := fun c hc =>
      { toFun := fun s => L c fun _ => s
        continuous_toFun := (L c).continuous.comp (continuous_pi fun _ => continuous_id)
        source' := hL0 c
        target' := hc }
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (P a rfl) (P b e.symm)
    have ha : ∀ (c : GenLoop (Fin 1) (NormalGrass m K) (planeForget m K e₀)) (y : Fin 1 → I),
        planeForget m K (L c fun _ => y 0) = c y := by
      intro c y
      have hy : (fun _ => y 0 : Fin 1 → I) = y := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hy]
      exact congrFun (hL c) y
    refine ⟨{ toContinuousMap := ⟨fun p => planeForget m K (H (p.1, p.2 0)),
                (planeForget m K).continuous.comp (H.continuous.comp
                  (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))⟩
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun s y hy => ?_ }⟩
    · change planeForget m K (H (0, y 0)) = a y
      rw [H.apply_zero]
      exact ha a y
    · change planeForget m K (H (1, y 0)) = b y
      rw [H.apply_one]
      exact ha b y
    · change planeForget m K (H (s, y 0)) = a y
      have hy0 : y 0 = 0 ∨ y 0 = 1 := by
        obtain ⟨i, hi⟩ := hy
        rwa [Subsingleton.elim i 0] at hi
      have hH : H (s, y 0) = (P a rfl) (y 0) := by
        rcases hy0 with hy0 | hy0
        · rw [hy0, H.source, (P a rfl).source]
        · rw [hy0, H.target, (P a rfl).target]
      rw [hH]
      exact ha a y
  have hinj : Injective fun q : HomotopyGroup (Fin 1) (NormalGrass m K) (planeForget m K e₀) =>
      f q.out := by
    intro a b hab
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound (hhom _ _ hab)
  exact Finite.of_injective _ hinj

theorem finite_setOf_isOfFinOrder (G : Type*) [CommGroup G] [Group.FG G] :
    Set.Finite {a : G | IsOfFinOrder a} := by
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have h : Finite (Submodule.torsion ℤ (Additive G)) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  refine (Set.toFinite ((Additive.toMul : Additive G → G) ''
    (Submodule.torsion ℤ (Additive G) : Set (Additive G)))).subset fun a ha => ?_
  refine ⟨Additive.ofMul a, ?_, rfl⟩
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
  refine (Submodule.mem_torsion_iff _).2
    ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
  change Additive.ofMul (a ^ (n : ℤ)) = 0
  rw [zpow_natCast, e]
  rfl

theorem finite_isOfFinOrder_normalGrass {k K m : ℕ} [NeZero k] (hk : k ≤ 4) (hK : 6 ≤ K)
    (hm : K + 6 ≤ m) (x : NormalGrass m K) :
    Set.Finite {a : HomotopyGroup (Fin k) (NormalGrass m K) x | IsOfFinOrder a} := by
  rcases eq_or_ne k 1 with rfl | h1
  · have := finite_pi_one_normalGrass (K := K) (m := m) (by omega) (by omega) x
    exact toFinite _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by
    have := NeZero.ne k
    omega⟩
  obtain ⟨e₀, rfl⟩ := planeForget_surjective x
  have hfg : Group.FG (HomotopyGroup.Pi (j + 2) (OrientedPlane m K) e₀) := by
    obtain ⟨d, rfl⟩ : ∃ d, m = K + d := ⟨m - K, by omega⟩
    exact Novikov.HomotopySphere.fg_homotopyGroup_orientedPlane (k := K) (d := d) (n := j + 2)
      (by omega) (by omega) (by omega) e₀
  set φ := Novikov.Serre.homotopyGroupMap (planeForget m K) e₀ (j + 1) with hφ
  have hsurj : Surjective φ := by
    intro a
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨b, hb⟩ := exists_genLoop_lift (by omega : 0 < K) (by omega : 2 ≤ j + 2) e₀ a
    exact ⟨⟦b⟧, congrArg (fun c => (⟦c⟧ : HomotopyGroup (Fin (j + 2)) (NormalGrass m K)
      (planeForget m K e₀))) hb⟩
  have : Group.FG (π_ (j + 2) (NormalGrass m K) (planeForget m K e₀)) := Group.fg_of_surjective hsurj
  exact finite_setOf_isOfFinOrder _

end Novikov.WallSurgery.Tori
