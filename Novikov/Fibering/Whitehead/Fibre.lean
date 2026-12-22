module

public import Novikov.SerreClass.PathFibration
public import Novikov.SerreClass.HomotopyTorsion
public import OAI.Topology.HomologySphere.NeighborhoodExtension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set ContinuousMap
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Fibering.Whitehead

open Novikov.Serre

universe u

section Commutativity

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {e : E}

def concatNull {f g : GenLoop (Fin 1) (Fibre p e) (fibreBase p e)} (α : NullInTotal p e f)
    (β : NullInTotal p e g) : NullInTotal p e (GenLoop.transAt 0 f g) where
  map := ⟨fun z => if (z.2 0 : ℝ) ≤ 1 / 2
      then α.map (z.1, fun _ => projIcc 0 1 zero_le_one (2 * (z.2 0 : ℝ)))
      else β.map (z.1, fun _ => projIcc 0 1 zero_le_one (2 * (z.2 0 : ℝ) - 1)), by
    have h : Continuous fun z : I × (Fin 1 → I) => (z.2 0 : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
    refine Continuous.if_le ?_ ?_ h continuous_const fun z hz => ?_
    · exact α.map.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ =>
        continuous_projIcc.comp (continuous_const.mul h)))
    · exact β.map.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ =>
        continuous_projIcc.comp ((continuous_const.mul h).sub continuous_const)))
    · have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 0 : ℝ)) = 1 := by
        rw [hz, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
        rfl
      have h0 : projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 0 : ℝ) - 1) = 0 := by
        rw [hz, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
        rfl
      rw [h1, h0, α.side _ (fun _ => 1) ⟨0, Or.inr rfl⟩,
        β.side _ (fun _ => 0) ⟨0, Or.inl rfl⟩]⟩
  zero y := by
    have u : ∀ v : I, Function.update y 0 v = fun _ => v := fun v => funext fun j => by
      rw [Subsingleton.elim j 0, Function.update_self]
    change (if (y 0 : ℝ) ≤ 1 / 2 then α.map (0, fun _ => _) else β.map (0, fun _ => _)) =
      (if (y 0 : ℝ) ≤ 1 / 2 then f (Function.update y 0 _) else g (Function.update y 0 _)).1
    split_ifs
    · rw [α.zero, u]
      rfl
    · rw [β.zero, u]
      rfl
  one y := by
    change (if (y 0 : ℝ) ≤ 1 / 2 then α.map (1, fun _ => _) else β.map (1, fun _ => _)) = e
    split_ifs
    · exact α.one _
    · exact β.one _
  side s y hy := by
    obtain ⟨i, hi⟩ := hy
    rw [Subsingleton.elim i 0] at hi
    change (if (y 0 : ℝ) ≤ 1 / 2 then α.map (s, fun _ => _) else β.map (s, fun _ => _)) = e
    split_ifs
    · exact α.side _ _ ⟨0, by
        rcases hi with h | h
        · left
          change projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ)) = 0
          rw [h]
          change projIcc (0 : ℝ) 1 zero_le_one (2 * 0) = 0
          rw [mul_zero, projIcc_left]
          rfl
        · right
          change projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ)) = 1
          rw [h]
          change projIcc (0 : ℝ) 1 zero_le_one (2 * 1) = 1
          rw [projIcc_of_right_le zero_le_one (by norm_num)]
          rfl⟩
    · rename_i hn
      refine β.side _ _ ⟨0, ?_⟩
      rcases hi with h | h
      · exact absurd (show (y 0 : ℝ) ≤ 1 / 2 by rw [h]; norm_num) hn
      · right
        change projIcc (0 : ℝ) 1 zero_le_one (2 * (y 0 : ℝ) - 1) = 1
        rw [h]
        change projIcc (0 : ℝ) 1 zero_le_one (2 * 1 - 1) = 1
        rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
        rfl

theorem concatNull_loop {f g : GenLoop (Fin 1) (Fibre p e) (fibreBase p e)}
    (α : NullInTotal p e f) (β : NullInTotal p e g) :
    (concatNull α β).loop = GenLoop.transAt 1 α.loop β.loop := by
  refine GenLoop.ext _ _ fun t => ?_
  have tl : ∀ v : I, Fin.tail (Function.update t 1 v) = fun _ => v := fun v => funext fun j => by
    rw [Subsingleton.elim j 0]
    change Function.update t 1 v 1 = v
    rw [Function.update_self]
  have hd : ∀ v : I, Function.update t 1 v 0 = t 0 := fun v =>
    Function.update_of_ne (by decide) _ _
  change p (if (t 1 : ℝ) ≤ 1 / 2 then α.map (t 0, fun _ => _) else β.map (t 0, fun _ => _)) =
    if (t 1 : ℝ) ≤ 1 / 2
      then p (α.map (Function.update t 1 _ 0, Fin.tail (Function.update t 1 _)))
      else p (β.map (Function.update t 1 _ 0, Fin.tail (Function.update t 1 _)))
  split_ifs
  · rw [tl, hd]
    rfl
  · rw [tl, hd]
    rfl

theorem fibre_mul_comm (hp : IsSerreFibration p) [Subsingleton (π_ 1 E e)]
    (a b : π_ 1 (Fibre p e) (fibreBase p e)) : a * b = b * a := by
  induction a, b using Quotient.inductionOn₂ with
  | h f g =>
    have null : ∀ h : GenLoop (Fin 1) (Fibre p e) (fibreBase p e),
        Nonempty (NullInTotal p e h) := fun h =>
      exists_nullInTotal h (Quotient.exact (Subsingleton.elim (α := π_ 1 E e)
        (Quotient.mk _ (genLoopMap (fibreInclusion p e) (fibreBase p e) h))
        (Quotient.mk _ GenLoop.const)))
    obtain ⟨α⟩ := null f
    obtain ⟨β⟩ := null g
    have l : GenLoop.Homotopic (concatNull α β).loop (concatNull β α).loop := by
      rw [concatNull_loop, concatNull_loop]
      refine Quotient.exact (s := GenLoop.Homotopic.setoid (Fin 2) (p e)) ?_
      have h1 := HomotopyGroup.mul_spec (i := (1 : Fin 2)) (p := β.loop) (q := α.loop)
      have h2 := HomotopyGroup.mul_spec (i := (1 : Fin 2)) (p := α.loop) (q := β.loop)
      exact h1.symm.trans ((mul_comm (G := π_ 2 B (p e)) _ _).trans h2)
    have h := homotopic_of_loop_homotopic hp (concatNull α β) (concatNull β α) l
    have h1 := HomotopyGroup.mul_spec (i := (0 : Fin 1)) (p := f) (q := g)
    have h2 := HomotopyGroup.mul_spec (i := (0 : Fin 1)) (p := g) (q := f)
    exact h1.trans ((Quotient.sound h).symm.trans h2.symm)

end Commutativity

section FirstHomology

variable {F : Type u} [TopologicalSpace F]

def edgeOfCube (w : Cube F 1) : Path (w fun _ => 0) (w fun _ => 1) :=
  ⟨⟨fun t => w fun _ => t, w.continuous.comp (continuous_pi fun _ => continuous_id)⟩, rfl, rfl⟩

theorem simplyConnectedSpace_of_firstHomology [PathConnectedSpace F] (x : F)
    (comm : ∀ a b : FundamentalGroup F x, a * b = b * a)
    (H1 : ∀ z : NChains ℤ F 1, boundary ℤ F 0 z = 0 → ∃ w, boundary ℤ F 1 w = z) :
    SimplyConnectedSpace F := by
  let c : ∀ z : F, Path x z := fun z => PathConnectedSpace.somePath x z
  let : CommGroup (FundamentalGroup F x) :=
    { (inferInstance : Group (FundamentalGroup F x)) with mul_comm := comm }
  let κ : ∀ {a b : F}, Path a b → FundamentalGroup F x := fun {a b} p =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c a).trans (p.trans (c b).symm)))
  have κtrans : ∀ {a b d : F} (p : Path a b) (q : Path b d), κ (p.trans q) = κ q * κ p := by
    intro a b d p q
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk ((c a).trans (p.trans (c b).symm)))
        (Path.Homotopic.Quotient.mk ((c b).trans (q.trans (c d).symm))))
    have cancel : ∀ r : Path.Homotopic.Quotient x d,
        (Path.Homotopic.Quotient.mk (c b)).symm.trans
          ((Path.Homotopic.Quotient.mk (c b)).trans
            ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (c d)).symm)) =
          (Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (c d)).symm :=
      fun _ => by
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    refine congrArg FundamentalGroup.fromPath ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [cancel (Path.Homotopic.Quotient.mk (c d))]
  have κconst : ∀ {a b : F} (p : Path a b), (∀ t, p t = a) → κ p = 1 := by
    intro a b p hp
    obtain rfl : b = a := p.target.symm.trans (hp 1)
    have e : p = Path.refl _ := Path.ext (funext hp)
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x)
    rw [e]
    refine congrArg FundamentalGroup.fromPath ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
  have κedge : ∀ {a b : F} (p : Path a b) (w : Cube F 1), (∀ t, p t = w fun _ => t) →
      κ (edgeOfCube w) = κ p := by
    intro a b p w h
    obtain rfl : a = w fun _ => 0 := p.source.symm.trans (h 0)
    obtain rfl : b = w fun _ => 1 := p.target.symm.trans (h 1)
    have e : p = edgeOfCube w := Path.ext (funext h)
    rw [e]
  have deg : ∀ w : Cube F 1, Degenerate w → Additive.ofMul (κ (edgeOfCube w)) = 0 := by
    rintro w ⟨v, rfl⟩
    exact congrArg Additive.ofMul
      (κconst _ fun t => congrArg v (funext fun i : Fin 0 => i.elim0))
  let Φ : NChains ℤ F 1 →ₗ[ℤ] Additive (FundamentalGroup F x) :=
    NChains.lift (fun w => Additive.ofMul (κ (edgeOfCube w))) deg
  have Φcube : ∀ w : Cube F 1, Φ (cube w) = Additive.ofMul (κ (edgeOfCube w)) := fun w =>
    NChains.lift_cube _ _ w
  have Φbd : Φ ∘ₗ boundary ℤ F 1 = 0 := by
    refine NChains.hom_ext fun S => ?_
    let Q : C(I × I, F) := S.comp ⟨fun z => ![z.1, z.2], continuous_pi fun i => by
      induction i using Fin.cases with
      | zero => exact continuous_fst
      | succ i =>
        rw [Subsingleton.elim i 0]
        exact continuous_snd⟩
    let bot : Path ((0 : I), (0 : I)) (1, 0) := (Path.id.prod (Path.refl (0 : I)) :)
    let rig : Path ((1 : I), (0 : I)) (1, 1) := ((Path.refl (1 : I)).prod Path.id :)
    let lef : Path ((0 : I), (0 : I)) (0, 1) := ((Path.refl (0 : I)).prod Path.id :)
    let tp : Path ((0 : I), (1 : I)) (1, 1) := (Path.id.prod (Path.refl (1 : I)) :)
    have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
    have h := (SimplyConnectedSpace.paths_homotopic (bot.trans rig) (lef.trans tp)).map Q
    rw [Path.map_trans, Path.map_trans] at h
    have sq : κ ((bot.map Q.continuous).trans (rig.map Q.continuous)) =
        κ ((lef.map Q.continuous).trans (tp.map Q.continuous)) := by
      refine congrArg FundamentalGroup.fromPath ?_
      simp only [Path.Homotopic.Quotient.mk_trans _ (Path.symm _),
        Path.Homotopic.Quotient.mk_trans (c _)]
      rw [Path.Homotopic.Quotient.eq.mpr h]
    rw [κtrans, κtrans] at sq
    have f0 : ∀ (ε : Bool) (t : I), face 0 ε S (fun _ => t) = Q (endPoint ε, t) := by
      intro ε t
      refine congrArg S (funext fun i => ?_)
      rw [faceInclusion_apply]
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [Subsingleton.elim i 0]
        rfl
    have f1 : ∀ (ε : Bool) (t : I), face 1 ε S (fun _ => t) = Q (t, endPoint ε) := by
      intro ε t
      refine congrArg S (funext fun i => ?_)
      rw [faceInclusion_apply]
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [Subsingleton.elim i 0]
        rfl
    have e00 := κedge (lef.map Q.continuous) (face 0 false S) fun t => (f0 false t).symm
    have e01 := κedge (rig.map Q.continuous) (face 0 true S) fun t => (f0 true t).symm
    have e10 := κedge (bot.map Q.continuous) (face 1 false S) fun t => (f1 false t).symm
    have e11 := κedge (tp.map Q.continuous) (face 1 true S) fun t => (f1 true t).symm
    rw [← e00, ← e01, ← e10, ← e11] at sq
    have sq' := congrArg Additive.ofMul sq
    rw [ofMul_mul, ofMul_mul] at sq'
    rw [LinearMap.comp_apply, boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_two,
      LinearMap.zero_apply]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, map_add,
      map_neg, map_sub, Φcube]
    rw [← sub_eq_zero.mpr sq'.symm]
    abel
  have null : ∀ l : Path x x, Path.Homotopic l (Path.refl x) := by
    intro l
    let w : Cube F 1 := l.toContinuousMap.comp ⟨fun z => z 0, continuous_apply 0⟩
    have cyc : boundary ℤ F 0 (cube w) = 0 := by
      have e : face 0 false w = face 0 true w := by
        refine ContinuousMap.ext fun t => ?_
        change l (faceInclusion 0 false t 0) = l (faceInclusion 0 true t 0)
        rw [faceInclusion_apply, faceInclusion_apply, Fin.insertNth_apply_same,
          Fin.insertNth_apply_same]
        exact l.source.trans l.target.symm
      rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one, e, sub_self, smul_zero]
    obtain ⟨d, hd⟩ := H1 _ cyc
    have z : Φ (cube w) = 0 := by
      rw [← hd]
      exact LinearMap.congr_fun Φbd d
    rw [Φcube, κedge l w fun _ => rfl] at z
    have one : κ l = 1 := Additive.ofMul.injective z
    have q : (Path.Homotopic.Quotient.mk (c x)).trans
        ((Path.Homotopic.Quotient.mk l).trans (Path.Homotopic.Quotient.mk (c x)).symm) =
        Path.Homotopic.Quotient.refl x := by
      have := congrArg FundamentalGroup.toPath one
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.refl x at this
      simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] using this
    have r := congrArg (fun a => (Path.Homotopic.Quotient.mk (c x)).symm.trans
      (a.trans (Path.Homotopic.Quotient.mk (c x)))) q
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at r
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at r
    exact Path.Homotopic.Quotient.eq.mp (r.trans (Path.Homotopic.Quotient.mk_refl x).symm)
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun y γ => ?_⟩
  have h := Path.Homotopic.Quotient.eq.mpr (null ((c y).trans (γ.trans (c y).symm)))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h
  have r := congrArg (fun a => (Path.Homotopic.Quotient.mk (c y)).symm.trans
    (a.trans (Path.Homotopic.Quotient.mk (c y)))) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at r
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at r
  exact Path.Homotopic.Quotient.eq.mp (r.trans (Path.Homotopic.Quotient.mk_refl y).symm)

end FirstHomology

section Contraction

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Topology.HomotopyGroup OAI.Topology.HomologySphere

variable {X : Type} [TopologicalSpace X]

theorem subsingleton_homology_of_cubical
    (h : ∀ n (z : NChains ℤ X (n + 1)), Novikov.Serre.boundary ℤ X n z = 0 →
      ∃ w, Novikov.Serre.boundary ℤ X (n + 1) w = z) (i : ℕ) :
    Subsingleton (Homology ℤ X (i + 1)) := by
  have zero : ∀ a : Homology ℤ X (i + 1), a = 0 := by
    intro a
    obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ X).exists_representative _ a
    rw [(singularComplex ℤ X).cycleClass_eq_zero_iff]
    exact chains_acyclic_of_cubical i (h i) c hc
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem homotopic_const_of_faceUnion [SimplyConnectedSpace X]
    (h : ∀ i, Subsingleton (Homology ℤ X (i + 1))) {n : ℕ} {A : Set (Simplex n)}
    (hA : SimplexFace.IsFaceUnion A) (v : C(A, X)) (x : X) :
    v.Homotopic (ContinuousMap.const _ x) :=
  SimplexFace.nullhomotopic (Hurewicz.contractions_of_acyclic x h n).some v
    (fun _ _ => trivial) hA

end Contraction

end Novikov.Fibering.Whitehead
