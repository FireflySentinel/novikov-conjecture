module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs
public import Novikov.Fibering.Whitehead.Theorem
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.Fibering.Finiteness.Model

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

open Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Even (UniversalCover Cover)

universe u

theorem joined_of_isConnectedMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {g : C(A, B)} {k : ℕ} (hg : IsConnectedMap k g) (b : B) : ∃ a, Joined (g a) b := by
  have he : IsEmpty (HandleSphere 0) := inferInstance
  let α : SphereDatum g 0 :=
    { sphere := ⟨fun z => (he.false z).elim, continuous_of_const fun z => (he.false z).elim⟩
      disc := ContinuousMap.const _ b
      disc_sphere := fun z => (he.false z).elim }
  obtain ⟨h, -, ⟨H⟩⟩ := hg 0 (Nat.zero_le _) α
  exact ⟨h ⟨0, mem_closedBall_self zero_le_one⟩,
    ⟨H.toHomotopy.evalAt ⟨0, mem_closedBall_self zero_le_one⟩⟩⟩

theorem exists_path_of_isConnectedMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {g : C(A, B)} (hg : IsConnectedMap 1 g) {a₀ a₁ : A} (γ : Path (g a₀) (g a₁)) :
    ∃ δ : Path a₀ a₁, (δ.map g.continuous).Homotopic γ := by
  let coord : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ := fun v => v.1 0
  have ccoord : Continuous coord :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
  have unit : ∀ z : HandleSphere 1, z.1 0 = 1 ∨ z.1 0 = -1 := by
    intro z
    have h : ‖z.1‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 z.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at h
    exact sq_eq_one_iff.1 h
  have cz : Continuous fun z : HandleSphere 1 => z.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
  have clopen : IsClopen {z : HandleSphere 1 | z.1 0 = 1} := by
    refine ⟨isClosed_eq cz continuous_const, ?_⟩
    have e : {z : HandleSphere 1 | z.1 0 = 1} = {z : HandleSphere 1 | 0 < z.1 0} := by
      ext z
      rcases unit z with h | h <;> norm_num [h]
    rw [e]
    exact isOpen_lt continuous_const cz
  classical
  let s : C(HandleSphere 1, A) :=
    ⟨fun z => if z.1 0 = 1 then a₁ else a₀,
      continuous_if (fun z hz => by
        rw [clopen.frontier_eq] at hz
        exact hz.elim) continuousOn_const continuousOn_const⟩
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, B) :=
    γ.toContinuousMap.comp ⟨fun v => projIcc 0 1 zero_le_one ((coord v + 1) / 2),
      continuous_projIcc.comp ((ccoord.add continuous_const).div_const 2)⟩
  have Ds : ∀ z : HandleSphere 1, D (sphereToBall z) = g (s z) := by
    intro z
    change γ (projIcc 0 1 zero_le_one ((z.1 0 + 1) / 2)) = g (if z.1 0 = 1 then a₁ else a₀)
    rcases unit z with h | h
    · rw [ite_eq_left h, h, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, projIcc_right]
      exact γ.target
    · rw [ite_eq_right (by rw [h]; norm_num), h, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num,
        projIcc_left]
      exact γ.source
  obtain ⟨h, hs, ⟨H⟩⟩ := hg 1 le_rfl { sphere := s, disc := D, disc_sphere := Ds }
  have mem : ∀ t : I, EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun t => by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  let ℓ : C(I, closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    ⟨fun t => ⟨_, mem t⟩, Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        ((continuous_single (0 : Fin 1)).comp
          ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _⟩
  have pt : ∀ (t : I) (c : ℝ) (hc : c = 1 ∨ c = -1), 2 * (t : ℝ) - 1 = c →
      ∃ z : HandleSphere 1, sphereToBall z = ℓ t ∧ z.1 0 = c := by
    intro t c hc e
    refine ⟨⟨(ℓ t).1, ?_⟩, rfl, ?_⟩
    · change EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1) ∈ sphere _ 1
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, e, Real.norm_eq_abs]
      rcases hc with rfl | rfl <;> norm_num
    · change EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1) 0 = c
      rw [PiLp.single_apply, ite_eq_left rfl, e]
  obtain ⟨z₀, hz₀, v₀⟩ := pt 0 (-1) (Or.inr rfl) (by rw [Set.Icc.coe_zero]; ring)
  obtain ⟨z₁, hz₁, v₁⟩ := pt 1 1 (Or.inl rfl) (by rw [Set.Icc.coe_one]; ring)
  have e₀ : h (ℓ 0) = a₀ := by
    rw [← hz₀, hs]
    change (if z₀.1 0 = 1 then a₁ else a₀) = a₀
    rw [ite_eq_right (by rw [v₀]; norm_num)]
  have e₁ : h (ℓ 1) = a₁ := by
    rw [← hz₁, hs]
    change (if z₁.1 0 = 1 then a₁ else a₀) = a₁
    rw [ite_eq_left v₁]
  let δ : Path a₀ a₁ := ⟨h.comp ℓ, e₀, e₁⟩
  have Dℓ : ∀ t, D (ℓ t) = γ t := fun t => by
    change γ (projIcc 0 1 zero_le_one
      ((EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1) 0 + 1) / 2)) = γ t
    rw [PiLp.single_apply, ite_eq_left rfl,
      show (2 * (t : ℝ) - 1 + 1) / 2 = t by ring, projIcc_val]
  refine ⟨δ, ⟨⟨⟨⟨fun q => H (q.1, ℓ q.2), H.continuous.comp
    (continuous_fst.prodMk (ℓ.continuous.comp continuous_snd))⟩, fun t => ?_, fun t => ?_⟩,
    fun q t ht => ?_⟩⟩⟩
  · exact H.apply_zero (ℓ t)
  · exact (H.apply_one (ℓ t)).trans (Dℓ t)
  · have : ℓ t ∈ range (sphereToBall (q := 1)) := by
      rcases ht with rfl | ht
      · exact ⟨z₀, hz₀⟩
      · rw [mem_singleton_iff] at ht
        subst ht
        exact ⟨z₁, hz₁⟩
    exact H.eq_fst q this

theorem homotopic_refl_of_injective {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A, B)) {a : A} (inj : Injective (FundamentalGroup.map g a)) (l : Path a a)
    (h : (l.map g.continuous).Homotopic (Path.refl (g a))) : l.Homotopic (Path.refl a) := by
  have e : FundamentalGroup.map g a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      FundamentalGroup.map g a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl a))) :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h)
  exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (inj e))

theorem injective_fundamentalGroup_of_loops {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (g : C(A, B)) (a : A)
    (h : ∀ l : Path a a, (l.map g.continuous).Homotopic (Path.refl (g a)) →
      l.Homotopic (Path.refl a)) : Injective (FundamentalGroup.map g a) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨l, hl⟩ := Quotient.exists_rep (FundamentalGroup.toPath x)
  have ex : x = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) :=
    (congrArg FundamentalGroup.fromPath hl).symm
  rw [ex] at hx ⊢
  have hm : (l.map g.continuous).Homotopic (Path.refl (g a)) :=
    Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath hx)
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 (h l hm))

section Lifted

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {π : Type} [Group π]
  (U : UniversalCover π B) (g : C(A, B))

theorem pathConnectedSpace_cover_of_isConnectedMap [PathConnectedSpace A]
    (hg : IsConnectedMap 1 g) : PathConnectedSpace (Cover U g) := by
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have ne : Nonempty (Cover U g) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    obtain ⟨e, he⟩ := U.isQuotientCoveringMap.surjective (g a)
    exact ⟨⟨(a, e), he.symm⟩⟩
  refine ⟨ne, fun x y => ?_⟩
  let γ := PathConnectedSpace.somePath x.1.2 y.1.2
  let γ' : Path (g x.1.1) (g y.1.1) := (γ.map U.proj.continuous).cast x.2 y.2
  obtain ⟨δ, hδ⟩ := exists_path_of_isConnectedMap hg γ'
  have s₁ : (δ.map g.continuous) 0 = U.proj x.1.2 := (δ.map g.continuous).source.trans x.2
  have s₂ : γ' 0 = U.proj x.1.2 := γ'.source.trans x.2
  let Γ := hp.liftPath (δ.map g.continuous).toContinuousMap x.1.2 s₁
  have pΓ : ∀ t, U.proj (Γ t) = g (δ t) := fun t =>
    congrFun (hp.liftPath_lifts (δ.map g.continuous).toContinuousMap x.1.2 s₁) t
  have γlift : γ.toContinuousMap = hp.liftPath γ'.toContinuousMap x.1.2 s₂ :=
    (hp.eq_liftPath_iff' s₂).mpr ⟨funext fun _ => rfl, γ.source⟩
  have Γ1 : Γ 1 = y.1.2 := by
    have h := hp.liftPath_apply_one_eq_of_homotopicRel
      (show (δ.map g.continuous).toContinuousMap.HomotopicRel γ'.toContinuousMap {0, 1}
        from hδ) x.1.2 s₁ s₂
    refine h.trans ?_
    rw [← γlift]
    exact γ.target
  exact ⟨{
    toFun := fun t => ⟨(δ t, Γ t), (pΓ t).symm⟩
    continuous_toFun := (δ.continuous.prodMk Γ.continuous).subtype_mk _
    source' := Subtype.ext (Prod.ext δ.source (hp.liftPath_zero _ _ s₁))
    target' := Subtype.ext (Prod.ext δ.target Γ1) }⟩

theorem simplyConnectedSpace_cover_of_injective [PathConnectedSpace (Cover U g)]
    (inj : ∀ a, Injective (FundamentalGroup.map g a)) : SimplyConnectedSpace (Cover U g) := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x ℓ => ?_⟩
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have hq : IsCoveringMap (pullbackFst g U.proj) := isCoveringMap_pullbackFst g U.proj hp
  let bs : C(Cover U g, A) := pullbackFst g U.proj
  let fs : C(Cover U g, U.space) := pullbackSnd g U.proj
  have low : (ℓ.map bs.continuous).Homotopic (Path.refl (bs x)) := by
    refine homotopic_refl_of_injective g (inj _) _ ?_
    have h : (ℓ.map fs.continuous).Homotopic (Path.refl (fs x)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h' := h.map U.proj
    have c : U.proj (fs x) = g (bs x) := x.2.symm
    have e₁ : (ℓ.map bs.continuous).map g.continuous =
        ((ℓ.map fs.continuous).map U.proj.continuous).cast c.symm c.symm :=
      Path.ext (funext fun t => (ℓ t).2)
    have e₂ : Path.refl (g (bs x)) =
        ((Path.refl (fs x)).map U.proj.continuous).cast c.symm c.symm :=
      Path.ext (funext fun _ => c.symm)
    rw [e₁, e₂]
    exact Nonempty.map (fun H => H.pathCast c.symm c.symm) h'
  have e : (Path.Homotopic.Quotient.mk ℓ).map bs =
      (Path.Homotopic.Quotient.mk (Path.refl x)).map bs :=
    Path.Homotopic.Quotient.eq.2 low
  exact Path.Homotopic.Quotient.eq.1 (hq.injective_path_homotopic_map x x e)

end Lifted

theorem injective_fundamentalGroup_of_comp {M D X : Type u} [TopologicalSpace M]
    [TopologicalSpace D] [TopologicalSpace X] [PathConnectedSpace M] {a : C(M, D)} {Φ : C(D, X)}
    {φ : C(M, X)} (h : Φ.comp a = φ) (ha : IsConnectedMap 1 a)
    (inj : ∀ m, Injective (FundamentalGroup.map φ m)) (d : D) :
    Injective (FundamentalGroup.map Φ d) := by
  subst h
  refine injective_fundamentalGroup_of_loops Φ d fun l hl => ?_
  obtain ⟨m, ⟨δ⟩⟩ := joined_of_isConnectedMap ha d
  let l' : Path (a m) (a m) := (δ.trans l).trans δ.symm
  obtain ⟨lm, hlm⟩ := exists_path_of_isConnectedMap ha l'
  have hl' : Path.Homotopic.Quotient.mk (l'.map Φ.continuous) =
      Path.Homotopic.Quotient.refl (Φ (a m)) := by
    have e : Path.Homotopic.Quotient.mk (l.map Φ.continuous) =
        Path.Homotopic.Quotient.refl (Φ d) := Path.Homotopic.Quotient.eq.2 hl
    change Path.Homotopic.Quotient.mk (((δ.trans l).trans δ.symm).map Φ.continuous) = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, e,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  have low : lm.Homotopic (Path.refl m) := by
    refine homotopic_refl_of_injective (Φ.comp a) (inj m) lm ?_
    have h₁ : ((lm.map a.continuous).map Φ.continuous).Homotopic (l'.map Φ.continuous) :=
      hlm.map Φ
    exact h₁.trans (Path.Homotopic.Quotient.eq.1 hl')
  have hl'' : Path.Homotopic.Quotient.mk l' = Path.Homotopic.Quotient.refl (a m) := by
    rw [← Path.Homotopic.Quotient.eq.2 hlm]
    exact Path.Homotopic.Quotient.eq.2 (low.map a)
  have q : (Path.Homotopic.Quotient.mk δ).trans
      ((Path.Homotopic.Quotient.mk l).trans (Path.Homotopic.Quotient.mk δ).symm) =
      Path.Homotopic.Quotient.refl (a m) := by
    have e : Path.Homotopic.Quotient.mk l' = (Path.Homotopic.Quotient.mk δ).trans
        ((Path.Homotopic.Quotient.mk l).trans (Path.Homotopic.Quotient.mk δ).symm) := by
      change Path.Homotopic.Quotient.mk ((δ.trans l).trans δ.symm) = _
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← e]
    exact hl''
  have r := congrArg (fun w => (Path.Homotopic.Quotient.mk δ).symm.trans
    (w.trans (Path.Homotopic.Quotient.mk δ))) q
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at r
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at r
  exact Path.Homotopic.Quotient.eq.1 (r.trans (Path.Homotopic.Quotient.mk_refl d).symm)

end Novikov.WallSurgery.Normal
