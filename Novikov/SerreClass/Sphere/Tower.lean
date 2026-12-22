module

public import Novikov.SerreClass.SerreTheorem
public import Novikov.SerreClass.Sphere.TotalFG
public import Novikov.SerreClass.Sphere.AsphericalFG
public import Novikov.SerreClass.Sphere.Exact
public import Mathlib.Topology.CompactOpen

@[expose] public section

noncomputable section

open Set CategoryTheory HomologicalComplex
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

variable {X : Type u} [TopologicalSpace X]

theorem homotopic_square {X : Type u} [TopologicalSpace X] (H : C(I × I, X)) {a b c d : X}
    (p : Path a b) (q : Path b d) (r : Path a c) (s : Path c d)
    (hp : ∀ t, H (t, 0) = p t) (hq : ∀ t, H (1, t) = q t) (hr : ∀ t, H (0, t) = r t)
    (hs : ∀ t, H (t, 1) = s t) : (p.trans q).Homotopic (r.trans s) := by
  have : SimplyConnectedSpace (I × I) := by
    have : ContractibleSpace I :=
      Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
    infer_instance
  let i : Path (0 : I) 1 :=
    { toFun := id, continuous_toFun := continuous_id, source' := rfl, target' := rfl }
  let e0 : Path ((0 : I), (0 : I)) (1, 0) := i.prod (Path.refl 0)
  let e1 : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod i
  let e2 : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod i
  let e3 : Path ((0 : I), (1 : I)) (1, 1) := i.prod (Path.refl 1)
  have sq : (e0.trans e1).Homotopic (e2.trans e3) := SimplyConnectedSpace.paths_homotopic _ _
  have h00 : H (0, 0) = a := (hp 0).trans p.source
  have h11 : H (1, 1) = d := (hq 1).trans q.target
  have m := sq.map H
  rw [Path.map_trans, Path.map_trans] at m
  have m' := m.pathCast h00.symm h11.symm
  have c1 : ((e0.map H.continuous).trans (e1.map H.continuous)).cast h00.symm h11.symm =
      p.trans q := by
    refine Path.ext (funext fun t => ?_)
    change ((e0.map H.continuous).trans (e1.map H.continuous)) t = (p.trans q) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hp _, hq _]
  have c2 : ((e2.map H.continuous).trans (e3.map H.continuous)).cast h00.symm h11.symm =
      r.trans s := by
    refine Path.ext (funext fun t => ?_)
    change ((e2.map H.continuous).trans (e3.map H.continuous)) t = (r.trans s) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hr _, hs _]
  rwa [c1, c2] at m'

theorem hfg_iff_cube (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    HFG R X n ↔ Module.Finite R (((cubeFunctor R).obj (TopCat.of X)).homology n) := by
  change HFG R X n ↔ Module.Finite R ((cubeComplex R X).homology n)
  let K := cubeComplex R X
  have dK : ∀ (m : ℕ) (z : NChains R X (m + 1)), K.d (m + 1) m z = boundary R X m z := fun m z =>
    cubeFunctor_d (TopCat.of X) m z
  change HFG R X n ↔ Module.Finite R (K.homology n)
  let ι : (K.cycles n : Type u) →ₗ[R] NChains R X n := (K.iCycles n).hom
  have iC : Function.Injective ι := (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  have πs : Function.Surjective (K.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have range : LinearMap.range ι = homologyCycles R X n := by
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨c, rfl⟩
      cases n with
      | zero => exact Submodule.mem_top
      | succ m =>
        refine LinearMap.mem_ker.mpr ((dK m _).symm.trans ?_)
        exact ConcreteCategory.congr_hom (K.iCycles_d (m + 1) m) c
    · cases n with
      | zero =>
        have d0 : K.d 0 0 z = 0 := by
          rw [HomologicalComplex.shape _ 0 0 (by simp)]
          rfl
        exact ⟨K.cyclesMk (i := 0) z 0 ChainComplex.next_nat_zero d0,
          K.i_cyclesMk z 0 ChainComplex.next_nat_zero d0⟩
      | succ m =>
        have d0 : K.d (m + 1) m z = 0 := (dK m z).trans (show boundary R X m z = 0 from hz)
        exact ⟨K.cyclesMk (i := m + 1) z m (ChainComplex.next_nat_succ m) d0,
          K.i_cyclesMk z m (ChainComplex.next_nat_succ m) d0⟩
  let e := (LinearEquiv.ofInjective ι iC).trans (LinearEquiv.ofEq _ _ range)
  let φ : homologyCycles R X n →ₗ[R] K.homology n := (K.homologyπ n).hom ∘ₗ e.symm.toLinearMap
  have φs : Function.Surjective φ := πs.comp e.symm.surjective
  have ker : LinearMap.ker φ = (LinearMap.range (boundary R X n)).comap
      (homologyCycles R X n).subtype := by
    ext z
    have val : K.iCycles n (e.symm z) = z.1 :=
      congrArg Subtype.val (e.apply_symm_apply z)
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change K.homologyπ n (e.symm z) = 0 ↔ z.1 ∈ LinearMap.range (boundary R X n)
    rw [homologyπ_eq_zero_iff, val]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, (dK n w).symm.trans hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (dK n w).trans hw⟩
  have equiv : K.homology n ≃ₗ[R] (homologyCycles R X n).map
      (LinearMap.range (boundary R X n)).mkQ := by
    let ψ := (LinearMap.range (boundary R X n)).mkQ ∘ₗ (homologyCycles R X n).subtype
    have kψ : LinearMap.ker ψ = LinearMap.ker φ := by
      rw [ker, LinearMap.ker_comp, Submodule.ker_mkQ]
    have rψ : LinearMap.range ψ = (homologyCycles R X n).map
        (LinearMap.range (boundary R X n)).mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    exact (φ.quotKerEquivOfSurjective φs).symm.trans
      ((Submodule.quotEquivOfEq _ _ kψ.symm).trans
        (ψ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ rψ)))
  unfold HFG
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.Finite.equiv equiv.symm, fun _ => Module.Finite.equiv equiv⟩

theorem hfg_iff_integralHomology (X : Type u) [TopologicalSpace X] (n : ℕ) :
    HFG ℤ X n ↔ Module.Finite ℤ (((singularFunctor ℤ).obj (TopCat.of X)).homology n) := by
  rw [hfg_iff_cube]
  have e := (cubeHomologyIso ℤ (TopCat.of X) n).toLinearEquiv
  exact ⟨fun _ => Module.Finite.equiv e, fun _ => Module.Finite.equiv e.symm⟩

theorem hfg_of_homotopyRetract {A E : Type u} [TopologicalSpace A] [TopologicalSpace E]
    (i : C(A, E)) (r : C(E, A)) (h : (i.comp r).Homotopic (ContinuousMap.id E)) (n : ℕ)
    (hA : HFG ℤ A n) : HFG ℤ E n := by
  rw [hfg_iff_integralHomology] at hA ⊢
  let F := singularFunctor.{u} ℤ
  refine Module.Finite.of_surjective (homologyMap (F.map (TopCat.ofHom i)) n).hom fun a => ?_
  refine ⟨homologyMap (F.map (TopCat.ofHom r)) n a, ?_⟩
  obtain ⟨H⟩ := h
  have G : TopCat.Homotopy (TopCat.ofHom r ≫ TopCat.ofHom i) (𝟙 (TopCat.of E)) := H
  have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor G
    (coefficientModule.{u} ℤ) n
  change homologyMap (F.map (TopCat.ofHom r ≫ TopCat.ofHom i)) n =
    homologyMap (F.map (𝟙 (TopCat.of E))) n at e
  rw [F.map_comp, homologyMap_comp, F.map_id, homologyMap_id] at e
  exact ConcreteCategory.congr_hom e a

theorem hfg_zero [PathConnectedSpace X] (x : X) : HFG ℤ X 0 := by
  refine hfg_of_based x 0 ?_
  have := finite_basedCube_zero (x := x)
  exact Module.Finite.fg_top.map _

abbrev LoopFibre (x : X) := Fibre (pathEnd (ContinuousMap.const PUnit.{u + 1} x))
  (pathSection (ContinuousMap.const PUnit.{u + 1} x) PUnit.unit)

abbrev loopBase (x : X) : LoopFibre x :=
  fibreBase (pathEnd (ContinuousMap.const PUnit.{u + 1} x))
    (pathSection (ContinuousMap.const PUnit.{u + 1} x) PUnit.unit)

variable {x : X}

def curryCube {n : ℕ} (u : Cube X (n + 1)) : Cube C(I, X) n :=
  (u.comp ⟨fun q : (Fin n → I) × I => Fin.cons q.2 q.1, by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_snd
    | succ i => exact (continuous_apply i).comp continuous_fst⟩).curry

def curryLoop (n : ℕ) (c : GenLoop (Fin (n + 1)) X x) :
    GenLoop (Fin n) (LoopFibre x) (loopBase x) :=
  let path : C(Fin n → I, C(I, X)) := curryCube c.1
  have zero : ∀ t : Fin n → I, path t 0 = x := fun t => by
    refine c.2 _ ⟨0, Or.inl ?_⟩
    change (0 : I) = 0
    rfl
  have one : ∀ t : Fin n → I, path t 1 = x := fun t => by
    refine c.2 _ ⟨0, Or.inr ?_⟩
    change (1 : I) = 1
    rfl
  ⟨⟨fun t => ⟨⟨(PUnit.unit, path t), zero t⟩, one t⟩,
    ((continuous_const.prodMk path.continuous).subtype_mk _).subtype_mk _⟩, fun t ht => by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_)))
    obtain ⟨i, hi⟩ := ht
    refine c.2 _ ⟨i.succ, ?_⟩
    change (Fin.cons (α := fun _ => I) s t) i.succ = 0 ∨ (Fin.cons (α := fun _ => I) s t) i.succ = 1
    rwa [Fin.cons_succ]⟩

def uncurryLoop (n : ℕ) (d : GenLoop (Fin n) (LoopFibre x) (loopBase x)) :
    GenLoop (Fin (n + 1)) X x :=
  ⟨⟨fun z => (d.1 (Fin.tail z)).1.1.2 (z 0), continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (d.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ))))).prodMk
      (continuous_apply 0))⟩, fun z hz => by
    obtain ⟨i, hi⟩ := hz
    induction i using Fin.cases with
    | zero =>
      change (d.1 (Fin.tail z)).1.1.2 (z 0) = x
      rcases hi with h | h
      · rw [h]
        exact (d.1 (Fin.tail z)).1.2
      · rw [h]
        exact (d.1 (Fin.tail z)).2
    | succ i =>
      change (d.1 (Fin.tail z)).1.1.2 (z 0) = x
      rw [d.2 (Fin.tail z) ⟨i, hi⟩]
      rfl⟩

theorem uncurry_curryLoop (n : ℕ) (c : GenLoop (Fin (n + 1)) X x) :
    uncurryLoop n (curryLoop n c) = c :=
  GenLoop.ext _ _ fun z => by
    change c.1 (Fin.cons (z 0) (Fin.tail z)) = c.1 z
    rw [Fin.cons_self_tail]

theorem curry_uncurryLoop (n : ℕ) (d : GenLoop (Fin n) (LoopFibre x) (loopBase x)) :
    curryLoop n (uncurryLoop n d) = d :=
  GenLoop.ext _ _ fun t => by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_)))
    change (d.1 (Fin.tail (Fin.cons (α := fun _ => I) s t))).1.1.2
      ((Fin.cons (α := fun _ => I) s t) 0) = (d.1 t).1.1.2 s
    rw [Fin.tail_cons, Fin.cons_zero]

theorem curryLoop_homotopic (n : ℕ) {c c' : GenLoop (Fin (n + 1)) X x}
    (h : GenLoop.Homotopic c c') : GenLoop.Homotopic (curryLoop n c) (curryLoop n c') := by
  obtain ⟨H⟩ := h
  let G : C((I × (Fin n → I)) × I, X) :=
    ⟨fun q => H (q.1.1, Fin.cons q.2 q.1.2), H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (by
        refine continuous_pi fun i => ?_
        induction i using Fin.cases with
        | zero => exact continuous_snd
        | succ i => exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)))⟩
  have g0 : ∀ q : I × (Fin n → I), G.curry q 0 = x := fun q => by
    change H (q.1, Fin.cons 0 q.2) = x
    rw [H.eq_fst _ (show Fin.cons (α := fun _ => I) 0 q.2 ∈ Cube.boundary (Fin (n + 1)) from
      ⟨0, Or.inl (Fin.cons_zero _ _)⟩)]
    exact c.2 _ ⟨0, Or.inl (Fin.cons_zero _ _)⟩
  have g1 : ∀ q : I × (Fin n → I), G.curry q 1 = x := fun q => by
    change H (q.1, Fin.cons 1 q.2) = x
    rw [H.eq_fst _ (show Fin.cons (α := fun _ => I) 1 q.2 ∈ Cube.boundary (Fin (n + 1)) from
      ⟨0, Or.inr (Fin.cons_zero _ _)⟩)]
    exact c.2 _ ⟨0, Or.inr (Fin.cons_zero _ _)⟩
  refine ⟨{ toFun := fun q => ⟨⟨(PUnit.unit, G.curry q), g0 q⟩, g1 q⟩
            continuous_toFun :=
              ((continuous_const.prodMk G.curry.continuous).subtype_mk _).subtype_mk _
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun u t ht => ?_ }⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_)))
    change H (0, Fin.cons s t) = c.1 (Fin.cons s t)
    rw [H.apply_zero]
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_)))
    change H (1, Fin.cons s t) = c'.1 (Fin.cons s t)
    rw [H.apply_one]
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_)))
    change H (u, Fin.cons s t) = c.1 (Fin.cons s t)
    obtain ⟨i, hi⟩ := ht
    exact H.eq_fst _ (show Fin.cons (α := fun _ => I) s t ∈ Cube.boundary (Fin (n + 1)) from
      ⟨i.succ, by rwa [Fin.cons_succ]⟩)

theorem uncurryLoop_homotopic (n : ℕ) {d d' : GenLoop (Fin n) (LoopFibre x) (loopBase x)}
    (h : GenLoop.Homotopic d d') : GenLoop.Homotopic (uncurryLoop n d) (uncurryLoop n d') := by
  obtain ⟨H⟩ := h
  have cont : Continuous fun q : I × (Fin (n + 1) → I) =>
      (H (q.1, Fin.tail q.2)).1.1.2 (q.2 0) := by
    have a : Continuous fun q : I × (Fin (n + 1) → I) => (q.1, Fin.tail q.2) :=
      continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)
    exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (H.continuous.comp a)))).prodMk
        ((continuous_apply 0).comp continuous_snd))
  refine ⟨{ toFun := fun q => (H (q.1, Fin.tail q.2)).1.1.2 (q.2 0)
            continuous_toFun := cont
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun u z hz => ?_ }⟩
  · change (H (0, Fin.tail z)).1.1.2 (z 0) = _
    rw [H.apply_zero]
    rfl
  · change (H (1, Fin.tail z)).1.1.2 (z 0) = _
    rw [H.apply_one]
    rfl
  · change (H (u, Fin.tail z)).1.1.2 (z 0) = (d.1 (Fin.tail z)).1.1.2 (z 0)
    obtain ⟨i, hi⟩ := hz
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h
      · rw [h]
        exact (H (u, Fin.tail z)).1.2.trans (d.1 (Fin.tail z)).1.2.symm
      · rw [h]
        exact (H (u, Fin.tail z)).2.trans (d.1 (Fin.tail z)).2.symm
    | succ i =>
      rw [H.eq_fst u (show Fin.tail z ∈ Cube.boundary (Fin n) from ⟨i, hi⟩)]

def loopEquiv (x : X) (n : ℕ) :
    π_ (n + 1 + 1) X x ≃* π_ (n + 1) (LoopFibre x) (loopBase x) := by
  let f : π_ (n + 1 + 1) X x → π_ (n + 1) (LoopFibre x) (loopBase x) :=
    Quotient.map (curryLoop (n + 1)) fun _ _ h => curryLoop_homotopic _ h
  let g : π_ (n + 1) (LoopFibre x) (loopBase x) → π_ (n + 1 + 1) X x :=
    Quotient.map (uncurryLoop (n + 1)) fun _ _ h => uncurryLoop_homotopic _ h
  refine
    { toFun := f
      invFun := g
      left_inv := fun a => ?_
      right_inv := fun a => ?_
      map_mul' := fun a b => ?_ }
  · induction a using Quotient.inductionOn with
    | h c => exact congrArg (Quotient.mk _) (uncurry_curryLoop _ c)
  · induction a using Quotient.inductionOn with
    | h d => exact congrArg (Quotient.mk _) (curry_uncurryLoop _ d)
  · refine Quotient.inductionOn₂ a b fun c c' => ?_
    have m1 : (show π_ (n + 1 + 1) X x from ⟦c⟧) * (show π_ (n + 1 + 1) X x from ⟦c'⟧) =
        ⟦GenLoop.transAt (Fin.succ 0) c' c⟧ := HomotopyGroup.mul_spec
    have m2 : (show π_ (n + 1) (LoopFibre x) (loopBase x) from ⟦curryLoop (n + 1) c⟧) *
        (show π_ (n + 1) (LoopFibre x) (loopBase x) from ⟦curryLoop (n + 1) c'⟧) =
        ⟦GenLoop.transAt 0 (curryLoop (n + 1) c') (curryLoop (n + 1) c)⟧ :=
      HomotopyGroup.mul_spec
    change f ((show π_ (n + 1 + 1) X x from ⟦c⟧) * (show π_ (n + 1 + 1) X x from ⟦c'⟧)) =
      (show π_ (n + 1) (LoopFibre x) (loopBase x) from ⟦curryLoop (n + 1) c⟧) *
        (show π_ (n + 1) (LoopFibre x) (loopBase x) from ⟦curryLoop (n + 1) c'⟧)
    rw [m1, m2]
    refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_)
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_)))
    · exact Subsingleton.elim _ _
    change ite _ _ _ = _
    have upd : ∀ v : I, Function.update (Fin.cons (α := fun _ => I) s t) (Fin.succ 0) v =
        Fin.cons s (Function.update t 0 v) := fun v => (Fin.cons_update _ _ _ _).symm
    have val : (Fin.cons (α := fun _ => I) s t) (Fin.succ 0) = t 0 := Fin.cons_succ _ _ _
    have rhs : ((GenLoop.transAt 0 (curryLoop (n + 1) c') (curryLoop (n + 1) c)).1 t).1.1.2 s =
        if (t 0 : ℝ) ≤ 1 / 2 then
          c'.1 (Fin.cons s (Function.update t 0 (Set.projIcc 0 1 zero_le_one (2 * (t 0 : ℝ)))))
        else
          c.1 (Fin.cons s (Function.update t 0
            (Set.projIcc 0 1 zero_le_one (2 * (t 0 : ℝ) - 1)))) := by
      change (ite ((t 0 : ℝ) ≤ 1 / 2) _ _ : LoopFibre x).1.1.2 s = _
      split_ifs <;> rfl
    refine Eq.trans ?_ rhs.symm
    change (if ((Fin.cons (α := fun _ => I) s t) (Fin.succ 0) : ℝ) ≤ 1 / 2 then
        c'.1 (Function.update (Fin.cons (α := fun _ => I) s t) (Fin.succ 0)
          (Set.projIcc 0 1 zero_le_one
            (2 * ((Fin.cons (α := fun _ => I) s t) (Fin.succ 0) : ℝ))))
      else
        c.1 (Function.update (Fin.cons (α := fun _ => I) s t) (Fin.succ 0)
          (Set.projIcc 0 1 zero_le_one
            (2 * ((Fin.cons (α := fun _ => I) s t) (Fin.succ 0) : ℝ) - 1)))) = _
    rw [val, upd, upd]

theorem fg_pi_one [PathConnectedSpace X] (x : X) (comm : ∀ a b : π_ 1 X x, a * b = b * a)
    (h : HFG ℤ X 1) : Group.FG (π_ 1 X x) := by
  classical
  let : CommGroup (π_ 1 X x) := { (inferInstance : Group (π_ 1 X x)) with mul_comm := comm }
  let e := HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x)
  have mem : ∀ (w : Cube X 1), IsBased x w → ∀ t ∈ Cube.boundary (Fin 1), w t = x := by
    rintro w hw t ⟨i, hi⟩
    have key : ∀ ε : Bool, t i = endPoint ε → w t = x := by
      intro ε he
      have v : t = vertexPoint fun _ => ε := funext fun k => by
        rw [Fin.fin_one_eq_zero k, ← Fin.fin_one_eq_zero i]
        exact he
      rw [v]
      exact hw _
    rcases hi with h | h
    · exact key false h
    · exact key true h
  let cls : (w : Cube X 1) → IsBased x w → Additive (π_ 1 X x) := fun w hw =>
    Additive.ofMul (⟦⟨w, mem w hw⟩⟧ : π_ 1 X x)
  have constant : ∀ (hw : IsBased x (ContinuousMap.const (Fin 1 → I) x)),
      cls (ContinuousMap.const _ x) hw = 0 := fun _ => rfl
  let val : Cube X 1 → Additive (π_ 1 X x) := fun w => if hw : IsBased x w then cls w hw else 0
  have deg : ∀ w : Cube X 1, Degenerate w → val w = 0 := by
    rintro w ⟨v, rfl⟩
    by_cases hw : IsBased x (degen v)
    · have vx : v = ContinuousMap.const _ x := by
        refine ContinuousMap.ext fun t => ?_
        have h := hw fun _ => false
        have t0 : t = Fin.init (vertexPoint fun _ : Fin 1 => false) := funext fun i => i.elim0
        rw [t0]
        exact h
      have c : degen v = ContinuousMap.const (Fin 1 → I) x := by
        rw [vx]
        rfl
      refine (dite_eq_left hw).trans ?_
      have : ∀ (w : Cube X 1) (hw : IsBased x w), w = ContinuousMap.const _ x → cls w hw = 0 := by
        rintro w hw rfl
        exact constant hw
      exact this _ hw c
    · exact dite_eq_right hw
  let Φ : NChains ℤ X 1 →ₗ[ℤ] Additive (π_ 1 X x) := NChains.lift val deg
  have Φc : ∀ (w : Cube X 1) (hw : IsBased x w), Φ (cube w) = cls w hw := fun w hw => by
    rw [NChains.lift_cube]
    exact dite_eq_left hw
  have square : ∀ c ∈ basedChains ℤ x 2, Φ (boundary ℤ X 1 c) = 0 := by
    intro c hc
    refine basedChains_induction (M := LinearMap.ker (Φ ∘ₗ boundary ℤ X 1)) (fun w hw => ?_) hc
    refine LinearMap.mem_ker.mpr ?_
    rw [LinearMap.comp_apply, boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_two]
    have b := fun (i : Fin 2) (ε : Bool) => hw.face i ε
    have z : ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ)) = 1 := rfl
    have o : ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ)) = -1 := rfl
    rw [z, o, one_smul, neg_one_smul, map_add, map_neg, map_sub, map_sub,
      Φc _ (b 0 false), Φc _ (b 0 true), Φc _ (b 1 false), Φc _ (b 1 true)]
    let path : ∀ (i : Fin 2) (ε : Bool), Path x x := fun i ε =>
      genLoopEquivOfUnique (Fin 1) ⟨face i ε w, mem _ (b i ε)⟩
    have image : ∀ (i : Fin 2) (ε : Bool), e (⟦⟨face i ε w, mem _ (b i ε)⟩⟧ : π_ 1 X x) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (path i ε)) := fun _ _ => rfl
    let H : C(I × I, X) := w.comp ⟨fun q => ![q.1, q.2], by
      refine continuous_pi fun i => ?_
      fin_cases i
      exacts [continuous_fst, continuous_snd]⟩
    have edge : ∀ (ε : Bool) (t : I),
        H (endPoint ε, t) = face 0 ε w (fun _ => t) ∧
        H (t, endPoint ε) = face 1 ε w (fun _ => t) := by
      intro ε t
      constructor
      · refine congrArg w (funext fun i => ?_)
        fin_cases i <;> rfl
      · refine congrArg w (funext fun i => ?_)
        fin_cases i <;> rfl
    have sq : ((path 1 false).trans (path 0 true)).Homotopic
        ((path 0 false).trans (path 1 true)) :=
      homotopic_square H _ _ _ _ (fun t => (edge false t).2) (fun t => (edge true t).1)
        (fun t => (edge false t).1) (fun t => (edge true t).2)
    let lp : Fin 2 → Bool → π_ 1 X x := fun i ε =>
      ⟦(⟨face i ε w, mem _ (b i ε)⟩ : GenLoop (Fin 1) X x)⟧
    have img : ∀ (i : Fin 2) (ε : Bool), e (lp i ε) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (path i ε)) := image
    have rel : lp 0 true * lp 1 false = lp 1 true * lp 0 false := by
      refine e.injective ?_
      rw [map_mul, map_mul, img, img, img, img]
      exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr sq)
    have add : cls _ (b 0 true) + cls _ (b 1 false) = cls _ (b 1 true) + cls _ (b 0 false) :=
      congrArg Additive.ofMul rel
    have : cls _ (b 0 false) - cls _ (b 0 true) + -(cls _ (b 1 false) - cls _ (b 1 true)) =
        (cls _ (b 1 true) + cls _ (b 0 false)) - (cls _ (b 0 true) + cls _ (b 1 false)) := by
      abel
    rw [this, add, sub_self]
  have red := (hfg_iff_reduced (basedReduction x) 1).mp h
  have chains : ∀ n, (basedReduction x).chains ℤ n = basedChains ℤ x n := fun _ => rfl
  have le : (((basedReduction x).chains ℤ 2).map (boundary ℤ X 1)) ≤ LinearMap.ker Φ := by
    rintro _ ⟨c, hc, rfl⟩
    exact LinearMap.mem_ker.mpr (square c hc)
  let Ψ := (((basedReduction x).chains ℤ 2).map (boundary ℤ X 1)).liftQ Φ le
  have fg : ((((homologyCycles ℤ X 1 ⊓ (basedReduction x).chains ℤ 1).map
      (((basedReduction x).chains ℤ 2).map (boundary ℤ X 1)).mkQ)).map Ψ).FG := red.map _
  have top : (((homologyCycles ℤ X 1 ⊓ (basedReduction x).chains ℤ 1).map
      (((basedReduction x).chains ℤ 2).map (boundary ℤ X 1)).mkQ)).map Ψ = ⊤ := by
    refine eq_top_iff.mpr fun a _ => ?_
    obtain ⟨g, hg⟩ := Quotient.exists_rep (Additive.toMul a)
    have based : IsBased x (g.1 : Cube X 1) := fun τ => g.2 _ ⟨0, by
      cases h : τ 0
      · exact Or.inl (by change endPoint (τ 0) = 0; rw [h]; rfl)
      · exact Or.inr (by change endPoint (τ 0) = 1; rw [h]; rfl)⟩
    have cyc : (cube (g.1 : Cube X 1) : NChains ℤ X 1) ∈
        homologyCycles ℤ X 1 ⊓ (basedReduction x).chains ℤ 1 := by
      refine ⟨LinearMap.mem_ker.mpr ?_, cube_mem_basedChains based⟩
      rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one]
      have f : face 0 false (g.1 : Cube X 1) = face 0 true (g.1 : Cube X 1) := by
        refine ContinuousMap.ext fun t => ?_
        have v : ∀ ε : Bool, face 0 ε (g.1 : Cube X 1) t = x := fun ε => by
          refine g.2 _ ⟨0, ?_⟩
          have : faceInclusion 0 ε t 0 = endPoint ε := by
            rw [faceInclusion_apply, Fin.insertNth_apply_same]
          rw [this]
          cases ε
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [v, v]
      rw [f, sub_self, smul_zero]
    refine ⟨_, ⟨cube (g.1 : Cube X 1), cyc, rfl⟩, ?_⟩
    change Φ (cube (g.1 : Cube X 1)) = a
    rw [Φc _ based]
    exact congrArg Additive.ofMul hg
  rw [top] at fg
  have : Module.Finite ℤ (Additive (π_ 1 X x)) := ⟨fg⟩
  have : AddGroup.FG (Additive (π_ 1 X x)) := Module.Finite.iff_addGroup_fg.mp this
  exact GroupFG.iff_add_fg.mpr this

theorem contractiblePaths_trivial (x : X) (n : ℕ) :
    Subsingleton (π_ (n + 1) (MappingPathSpace (ContinuousMap.const PUnit.{u + 1} x))
      (pathSection (ContinuousMap.const PUnit.{u + 1} x) PUnit.unit)) := by
  have : Subsingleton (π_ (n + 1) PUnit.{u + 1} PUnit.unit) := by
    refine ⟨fun a b => ?_⟩
    induction a, b using Quotient.inductionOn₂ with
    | h a b => exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)
  exact (Equiv.ofBijective _ (bijective_homotopyGroupMap_pathSection
    (ContinuousMap.const PUnit.{u + 1} x) PUnit.unit n)).symm.subsingleton

theorem hfg_contractiblePaths (x : X) (n : ℕ) :
    HFG ℤ (MappingPathSpace (ContinuousMap.const PUnit.{u + 1} x)) n := by
  let c := ContinuousMap.const PUnit.{u + 1} x
  have pc : PathConnectedSpace (MappingPathSpace c) := pathConnectedSpace_mappingPathSpace c
  let e := pathSection c PUnit.unit
  have trivial1 : Subsingleton (Loops e) := by
    have := contractiblePaths_trivial x 0
    refine ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
      CategoryTheory.End.homEquiv).symm.subsingleton
  let φ : Loops e ≃ PUnit.{u + 1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => Path.Homotopic.Quotient.refl e
      left_inv := fun a => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact hfg_of_aspherical e (G := PUnit.{u + 1}) φ (fun _ _ => Subsingleton.elim _ _)
    (fun n => contractiblePaths_trivial x (n + 1)) n

theorem hfg_loops [PathConnectedSpace X] (x : X) [Subsingleton (π_ 1 X x)]
    (hX : ∀ n, HFG ℤ X n) (n : ℕ) : HFG ℤ (LoopFibre x) n := by
  let c := ContinuousMap.const PUnit.{u + 1} x
  let p := pathEnd c
  let e := pathSection c PUnit.unit
  have : PathConnectedSpace (MappingPathSpace c) := pathConnectedSpace_mappingPathSpace c
  have hp : IsSerreFibration p := isSerreFibration_pathEnd c
  have : Subsingleton (π_ 1 X (p e)) := inferInstanceAs (Subsingleton (π_ 1 X x))
  have : SimplyConnectedSpace X := by
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun y γ => ?_⟩
    have triv : Subsingleton (Path.Homotopic.Quotient x x) := by
      have : Subsingleton (π_ 1 X x) := inferInstance
      exact ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
        CategoryTheory.End.homEquiv).symm.subsingleton
    obtain ⟨α⟩ := PathConnectedSpace.joined x y
    have h : ((α.trans γ).trans α.symm).Homotopic (Path.refl x) :=
      Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
    have q := Path.Homotopic.Quotient.eq.mpr h
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at q
    refine Path.Homotopic.Quotient.eq.mp ?_
    rw [Path.Homotopic.Quotient.mk_refl]
    have q' := congrArg (fun c => (Path.Homotopic.Quotient.mk α).symm.trans
      (c.trans (Path.Homotopic.Quotient.mk α))) q
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α).symm
        (Path.Homotopic.Quotient.mk α)] using q'
  have fc : PathConnectedSpace (Fibre p e) := pathConnectedSpace_fibre hp
  have hpath : ∀ z, p z = p e → ∃ γ : Path z e, ∀ t, p (γ t) = p e := by
    intro z hz
    obtain ⟨γ⟩ := fc.joined ⟨z, hz⟩ (fibreBase p e)
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
  exact hfg_fibre hp hpath (hfg_contractiblePaths x) hX n

theorem fg_pi_of_connected (j : ℕ) : ∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (x : X), (∀ i < j, Subsingleton (π_ (i + 1) X x)) → (∀ n, HFG ℤ X n) →
    (∀ a b : π_ (j + 1) X x, a * b = b * a) → Group.FG (π_ (j + 1) X x) := by
  induction j with
  | zero => exact fun X _ _ x _ hX comm => fg_pi_one x comm (hX 1)
  | succ j ih =>
    intro X _ _ x triv hX comm
    have : Subsingleton (π_ 1 X x) := triv 0 (Nat.succ_pos j)
    have pc : PathConnectedSpace (LoopFibre x) := by
      let c := ContinuousMap.const PUnit.{u + 1} x
      have : PathConnectedSpace (MappingPathSpace c) := pathConnectedSpace_mappingPathSpace c
      have : SimplyConnectedSpace X := by
        refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun y γ => ?_⟩
        have triv : Subsingleton (Path.Homotopic.Quotient x x) := by
          have : Subsingleton (π_ 1 X x) := inferInstance
          exact ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
            CategoryTheory.End.homEquiv).symm.subsingleton
        obtain ⟨α⟩ := PathConnectedSpace.joined x y
        have h : ((α.trans γ).trans α.symm).Homotopic (Path.refl x) :=
          Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
        have q := Path.Homotopic.Quotient.eq.mpr h
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.mk_refl] at q
        refine Path.Homotopic.Quotient.eq.mp ?_
        rw [Path.Homotopic.Quotient.mk_refl]
        have q' := congrArg (fun c => (Path.Homotopic.Quotient.mk α).symm.trans
          (c.trans (Path.Homotopic.Quotient.mk α))) q
        simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
          ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α).symm
            (Path.Homotopic.Quotient.mk α)] using q'
      have : Subsingleton (π_ 1 X (pathEnd c (pathSection c PUnit.unit))) :=
        ‹Subsingleton (π_ 1 X x)›
      exact pathConnectedSpace_fibre (isSerreFibration_pathEnd c)
    have trivL : ∀ i < j, Subsingleton (π_ (i + 1) (LoopFibre x) (loopBase x)) := by
      intro i hi
      have := triv (i + 1) (by omega)
      exact (loopEquiv x i).symm.toEquiv.subsingleton
    have commL : ∀ a b : π_ (j + 1) (LoopFibre x) (loopBase x), a * b = b * a := by
      intro a b
      obtain ⟨a', rfl⟩ := (loopEquiv x j).surjective a
      obtain ⟨b', rfl⟩ := (loopEquiv x j).surjective b
      rw [← map_mul, ← map_mul, comm]
    have fg := ih (LoopFibre x) (loopBase x) trivL (hfg_loops x hX) commL
    exact Group.fg_of_surjective (f := (loopEquiv x j).symm.toMonoidHom) (loopEquiv x j).symm.surjective

theorem hfg_of_single_homotopyGroup (m : ℕ) :
    ∀ (Y : Type u) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y),
      (∀ k, k ≠ m → Subsingleton (π_ (k + 1) Y y)) → Group.FG (π_ (m + 1) Y y) →
      (∀ a b : π_ (m + 1) Y y, a * b = b * a) → ∀ n, HFG ℤ Y n := by
  induction m with
  | zero =>
    intro Y _ _ y triv fin comm n
    let : CommGroup (π_ 1 Y y) := { (inferInstance : Group (π_ 1 Y y)) with mul_comm := comm }
    have : Group.FG (π_ 1 Y y) := fin
    let e := HomotopyGroup.pi1MulEquivFundamentalGroup (X := Y) (x := y)
    let φ : Loops y ≃ π_ 1 Y y :=
      { toFun := fun a => e.symm (FundamentalGroup.fromPath a)
        invFun := fun g => (e g).toPath
        left_inv := fun a => by
          change (e (e.symm (FundamentalGroup.fromPath a))).toPath = a
          rw [e.apply_symm_apply]
        right_inv := fun g => by
          change e.symm (FundamentalGroup.fromPath (e g).toPath) = g
          exact (congrArg e.symm rfl).trans (e.symm_apply_apply g) }
    refine hfg_of_aspherical y φ (fun a b => ?_) (fun k => triv (k + 1) (Nat.succ_ne_zero k)) n
    change e.symm (FundamentalGroup.fromPath (a.trans b)) =
      e.symm (FundamentalGroup.fromPath a) * e.symm (FundamentalGroup.fromPath b)
    rw [comm, ← map_mul]
    rfl
  | succ m ih =>
    intro Y _ _ y triv fin comm n
    let c := ContinuousMap.const PUnit.{u + 1} y
    let p := pathEnd c
    let e := pathSection c PUnit.unit
    have : PathConnectedSpace (MappingPathSpace c) := pathConnectedSpace_mappingPathSpace c
    have hp : IsSerreFibration p := isSerreFibration_pathEnd c
    have t1 : Subsingleton (π_ 1 Y y) := triv 0 (Nat.succ_ne_zero m).symm
    have : Subsingleton (π_ 1 Y (p e)) := t1
    have : SimplyConnectedSpace Y := by
      refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun z γ => ?_⟩
      have triv : Subsingleton (Path.Homotopic.Quotient y y) :=
        ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
          CategoryTheory.End.homEquiv).symm.subsingleton
      obtain ⟨α⟩ := PathConnectedSpace.joined y z
      have h : ((α.trans γ).trans α.symm).Homotopic (Path.refl y) :=
        Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
      have q := Path.Homotopic.Quotient.eq.mpr h
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl] at q
      refine Path.Homotopic.Quotient.eq.mp ?_
      rw [Path.Homotopic.Quotient.mk_refl]
      have q' := congrArg (fun c => (Path.Homotopic.Quotient.mk α).symm.trans
        (c.trans (Path.Homotopic.Quotient.mk α))) q
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α).symm
          (Path.Homotopic.Quotient.mk α)] using q'
    have fc : PathConnectedSpace (Fibre p e) := pathConnectedSpace_fibre hp
    have trivL : ∀ k, k ≠ m → Subsingleton (π_ (k + 1) (LoopFibre y) (loopBase y)) := by
      intro k hk
      have := triv (k + 1) (by omega)
      exact (loopEquiv y k).symm.toEquiv.subsingleton
    have finL : Group.FG (π_ (m + 1) (LoopFibre y) (loopBase y)) := by
      have := fin
      exact Group.fg_of_surjective (f := (loopEquiv y m).toMonoidHom) (loopEquiv y m).surjective
    have commL : ∀ a b : π_ (m + 1) (LoopFibre y) (loopBase y), a * b = b * a := by
      intro a b
      obtain ⟨a', rfl⟩ := (loopEquiv y m).surjective a
      obtain ⟨b', rfl⟩ := (loopEquiv y m).surjective b
      rw [← map_mul, ← map_mul, comm]
    have hF := ih (LoopFibre y) (loopBase y) trivL finL commL
    have hpath : ∀ z, p z = p e → ∃ γ : Path z e, ∀ t, p (γ t) = p e := by
      intro z hz
      obtain ⟨γ⟩ := fc.joined ⟨z, hz⟩ (fibreBase p e)
      exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
    exact hfg_base hp hpath (hfg_contractiblePaths y) hF n

end Novikov.Serre
