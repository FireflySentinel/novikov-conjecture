module

public import Novikov.WallSurgery.Odd.SphereSurgery
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.Fibering.CircleCover
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereCover

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite ContinuousMap
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality OAI.Topology.HomotopyGroup
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u v

section Connectivity

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]

theorem bijective_fundamentalGroup_map_of_isConnectedMap (U : UniversalCover π Y)
    {M : Type u} [TopologicalSpace M]
    (φ : C(M, Y)) (hφ : IsConnectedMap 2 φ) (x : M) :
    Bijective (FundamentalGroup.map φ x) := by
  have : SimplyConnectedSpace (Cover U φ) :=
    simplyConnectedSpace_cover_of_isConnectedMap U φ le_rfl hφ
  have cov : IsCoveringMap (Cover.base U φ) :=
    (Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U φ).isCoveringMap
  have ucov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  obtain ⟨e, he⟩ := U.isQuotientCoveringMap.surjective (φ x)
  let a₀ : Cover U φ := ⟨(x, e), he.symm⟩
  have proj_map : ∀ a : Cover U φ, U.proj (Cover.map U φ a) = φ (Cover.base U φ a) :=
    fun a => a.2.symm
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain rfl : a = FundamentalGroup.fromPath (.mk γ) := by
      rw [hγ]
    have h : (γ.map φ.continuous).Homotopic (Path.refl (φ x)) :=
      Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath ha)
    have h₀ : γ.toContinuousMap 0 = Cover.base U φ a₀ := γ.source
    let Γ := cov.liftPath γ.toContinuousMap a₀ h₀
    have lifts : ∀ t, Cover.base U φ (Γ t) = γ t := fun t =>
      congrFun (cov.liftPath_lifts γ.toContinuousMap a₀ h₀) t
    have start : Γ 0 = a₀ := cov.liftPath_zero γ.toContinuousMap a₀ h₀
    have s₀ : (γ.map φ.continuous).toContinuousMap 0 = U.proj e :=
      (γ.map φ.continuous).source.trans he.symm
    have s₁ : (Path.refl (φ x)).toContinuousMap 0 = U.proj e := he.symm
    have low : (Cover.map U φ).comp Γ =
        ucov.liftPath (γ.map φ.continuous).toContinuousMap e s₀ := by
      refine (ucov.eq_liftPath_iff' (γ_0 := s₀)).2 ⟨funext fun t => ?_, ?_⟩
      · change U.proj (Cover.map U φ (Γ t)) = φ (γ t)
        rw [proj_map, lifts]
      · change Cover.map U φ (Γ 0) = e
        rw [start]
        rfl
    have const : ucov.liftPath (Path.refl (φ x)).toContinuousMap e s₁ =
        ContinuousMap.const I e := by
      refine ((ucov.eq_liftPath_iff' (γ_0 := s₁)).2
        ⟨funext fun _ => ?_, rfl⟩).symm
      exact he
    have last : Cover.map U φ (Γ 1) = e := by
      have h₁ := ucov.liftPath_apply_one_eq_of_homotopicRel
        (γ₀ := (γ.map φ.continuous).toContinuousMap)
        (γ₁ := (Path.refl (φ x)).toContinuousMap) h e s₀ s₁
      rw [const] at h₁
      exact (DFunLike.congr_fun low 1).trans h₁
    have close : Γ 1 = a₀ := by
      refine Subtype.ext (Prod.ext ?_ last)
      exact (lifts 1).trans γ.target
    let loop : Path a₀ a₀ :=
      { toContinuousMap := Γ
        source' := start
        target' := close }
    obtain ⟨H⟩ : loop.Homotopic (Path.refl a₀) := SimplyConnectedSpace.paths_homotopic _ _
    have null : γ.Homotopic (Path.refl x) := by
      have g := Path.Homotopic.map (show loop.Homotopic (Path.refl a₀) from ⟨H⟩) (Cover.base U φ)
      have e₁ : (loop.map (Cover.base U φ).continuous) = γ.cast rfl rfl :=
        Path.ext (funext lifts)
      rw [e₁] at g
      exact g
    change FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk (Path.refl x))
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 null)
  · obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b)
    obtain rfl : b = FundamentalGroup.fromPath (.mk δ) := by
      rw [hδ]
    have s₀ : δ.toContinuousMap 0 = U.proj e := δ.source.trans he.symm
    let Δ := ucov.liftPath δ.toContinuousMap e s₀
    have lifts : ∀ t, U.proj (Δ t) = δ t := fun t =>
      congrFun (ucov.liftPath_lifts δ.toContinuousMap e s₀) t
    have he₁ : U.proj (Δ 1) = φ x := (lifts 1).trans δ.target
    let a₁ : Cover U φ := ⟨(x, Δ 1), he₁.symm⟩
    let Γ : Path a₀ a₁ := PathConnectedSpace.somePath a₀ a₁
    refine ⟨FundamentalGroup.fromPath (.mk (Γ.map (Cover.base U φ).continuous)), ?_⟩
    change FundamentalGroup.fromPath
      (.mk ((Γ.map (Cover.base U φ).continuous).map φ.continuous)) =
        FundamentalGroup.fromPath (.mk δ)
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
    let lift : Path e (Δ 1) :=
      { toContinuousMap := Δ
        source' := ucov.liftPath_zero δ.toContinuousMap e s₀
        target' := rfl }
    have h : (Γ.map (Cover.map U φ).continuous).Homotopic lift :=
      SimplyConnectedSpace.paths_homotopic _ _
    obtain ⟨H⟩ := Path.Homotopic.map h U.proj
    exact ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun t => (H.apply_zero t).trans (proj_map (Γ t))
      map_one_left := fun t => (H.apply_one t).trans (lifts t)
      prop' := fun s t ht => (H.prop' s t ht).trans (proj_map (Γ t)) }⟩

end Connectivity

section RelativeLift

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
  {E N M : Type u} [TopologicalSpace E] [TopologicalSpace N] [TopologicalSpace M]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

theorem exists_relative_lift_preimage (U : UniversalCover π Y) (p : C(E, N)) (hp : IsCoveringMap p) (ι : C(M, N))
    (hι : IsEmbedding ι) (G : C(N, Y)) {k m : ℕ} (hG : IsConnectedMap (k + 1) G)
    (hP : IsConnectedMap k (G.comp ι)) (hm : m ≤ k)
    (a : C(SimplexBoundary.boundary m, ↥(p ⁻¹' range ι))) (D : C(Simplex m, E))
    (hD : ∀ s : SimplexBoundary.boundary m, D s.1 = (a s).1) :
    ∃ h : C(Simplex m, ↥(p ⁻¹' range ι)),
      (∀ s : SimplexBoundary.boundary m, h s.1 = a s) ∧
        ((ContinuousMap.mk (Subtype.val : ↥(p ⁻¹' range ι) → E)
          continuous_subtype_val).comp h).HomotopicRel D (SimplexBoundary.boundary m) := by
  have ucov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  obtain ⟨b⟩ : Nonempty E := inferInstance
  obtain ⟨e₀, he₀⟩ := U.isQuotientCoveringMap.surjective (G (p b))
  obtain ⟨Gt, ⟨-, hGt⟩, -⟩ :=
    ucov.existsUnique_continuousMap_lifts (G.comp p) b e₀ he₀
  have proj_map : ∀ y, U.proj (Gt y) = G (p y) := fun y => congrFun hGt y
  let j : M ≃ₜ range ι := hι.toHomeomorph
  let a₀ : C(SimplexBoundary.boundary m, M) :=
    ⟨fun s => j.symm ⟨p (a s).1, (a s).2⟩, j.symm.continuous.comp
      ((p.continuous.comp (continuous_subtype_val.comp a.continuous)).subtype_mk _)⟩
  have ha₀ : ∀ s, ι (a₀ s) = p (a s).1 := fun s =>
    congrArg Subtype.val (j.apply_symm_apply ⟨p (a s).1, (a s).2⟩)
  let a' : C(SimplexBoundary.boundary m, Cover U (G.comp ι)) :=
    ⟨fun s => ⟨(a₀ s, Gt (a s).1), by
        change G (ι (a₀ s)) = U.proj (Gt (a s).1)
        rw [proj_map, ha₀]⟩,
      (a₀.continuous.prodMk (Gt.continuous.comp
        (continuous_subtype_val.comp a.continuous))).subtype_mk fun s =>
          show G (ι (a₀ s)) = U.proj (Gt (a s).1) by rw [proj_map, ha₀]⟩
  obtain ⟨h', hbd, ⟨H⟩⟩ := Novikov.Fibering.Whitehead.exists_relative_lift U (G.comp ι) hP hm a'
    (Gt.comp D) fun s => by
      change Gt (D s.1) = Gt (a s).1
      rw [hD]
  let h₀ : C(Simplex m, M) := (Cover.base U (G.comp ι)).comp h'
  have h₀over : ∀ y, G (ι (h₀ y)) = U.proj (Cover.map U (G.comp ι) (h' y)) := fun y => (h' y).2
  have h₀bd : ∀ s : SimplexBoundary.boundary m, ι (h₀ s.1) = p (D s.1) := fun s => by
    change ι (h' s.1).1.1 = _
    rw [hbd, hD]
    exact ha₀ s
  have maps : ∀ s : SimplexBoundary.boundary m,
      Cover.map U (G.comp ι) (h' s.1) = Gt (D s.1) := fun s => by
    rw [hbd, hD]
    rfl
  obtain ⟨c, hc⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph m
  obtain ⟨c₁, hc₁⟩ :=
    Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph (m + 1)
  let split : (Fin (m + 1) → I) ≃ₜ I × (Fin m → I) :=
    { toFun := fun v => (v 0, Fin.tail v)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := Fin.cons_self_tail
      right_inv := fun z => by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
      continuous_toFun := (continuous_apply 0).prodMk
        (continuous_pi fun i => continuous_apply i.succ)
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact continuous_fst
        | succ j =>
          simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_snd }
  let q : Simplex (m + 1) ≃ₜ I × Simplex m :=
    c₁.trans (split.trans ((Homeomorph.refl I).prodCongr c.symm))
  have hq : ∀ s, s ∈ SimplexBoundary.boundary (m + 1) ↔
      ((q s).1 = 0 ∨ (q s).1 = 1) ∨ (q s).2 ∈ SimplexBoundary.boundary m := by
    intro s
    have e₂ : c (q s).2 = Fin.tail (c₁ s) := c.apply_symm_apply _
    have e₁ : (q s).1 = c₁ s 0 := rfl
    rw [hc₁, hc, e₂, e₁]
    change (∃ i, c₁ s i = 0 ∨ c₁ s i = 1) ↔
      (c₁ s 0 = 0 ∨ c₁ s 0 = 1) ∨ ∃ i : Fin m, c₁ s i.succ = 0 ∨ c₁ s i.succ = 1
    exact Fin.exists_fin_succ
  let α : C(Simplex m, Cover U G) :=
    ⟨fun y => ⟨(ι (h₀ y), Cover.map U (G.comp ι) (h' y)), h₀over y⟩,
      ((ι.continuous.comp h₀.continuous).prodMk
        ((Cover.map U (G.comp ι)).continuous.comp h'.continuous)).subtype_mk _⟩
  let β : C(Simplex m, Cover U G) :=
    ⟨fun y => ⟨(p (D y), Gt (D y)), (proj_map _).symm⟩,
      ((p.continuous.comp D.continuous).prodMk (Gt.continuous.comp D.continuous)).subtype_mk _⟩
  have αβ : ∀ s : SimplexBoundary.boundary m, α s.1 = β s.1 := fun s =>
    Subtype.ext (Prod.ext (h₀bd s) (maps s))
  let F : I × Simplex m → Cover U G := fun z => if z.1 = 0 then α z.2 else β z.2
  let B : Set (I × Simplex m) := {z | (z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ SimplexBoundary.boundary m}
  have hF : ContinuousOn F B := by
    let S : Set (I × Simplex m) := {z | z.1 = 0}
    let T : Set (I × Simplex m) := {z | z.1 = 1 ∨ z.2 ∈ SimplexBoundary.boundary m}
    have hS : IsClosed S := isClosed_eq continuous_fst continuous_const
    have hT : IsClosed T := (isClosed_eq continuous_fst continuous_const).union
      ((Novikov.Fibering.Whitehead.isClosed_boundary m).preimage continuous_snd)
    have h₁ : ContinuousOn F S :=
      (α.continuous.comp continuous_snd).continuousOn.congr fun z (hz : z.1 = 0) => ite_eq_left hz
    have h₂ : ContinuousOn F T := by
      refine (β.continuous.comp continuous_snd).continuousOn.congr
        fun z (hz : z.1 = 1 ∨ z.2 ∈ SimplexBoundary.boundary m) => ?_
      by_cases h0 : z.1 = 0
      · change (if z.1 = 0 then α z.2 else β z.2) = β z.2
        rw [ite_eq_left h0]
        rcases hz with h1 | h1
        · exact (zero_ne_one (h0.symm.trans h1)).elim
        · exact αβ ⟨z.2, h1⟩
      · exact ite_eq_right h0
    refine (h₁.union_of_isClosed h₂ hS hT).mono fun z hz => ?_
    rcases hz with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let g : C(SimplexBoundary.boundary (m + 1), Cover U G) :=
    ⟨fun s => F (q s.1), hF.comp_continuous (q.continuous.comp continuous_subtype_val)
      fun s => (hq s.1).1 s.2⟩
  let Dt : C(Simplex (m + 1), U.space) := ⟨fun s => H (q s), H.continuous.comp q.continuous⟩
  obtain ⟨K, hK, -⟩ := Novikov.Fibering.Whitehead.exists_relative_lift U G hG
    (Nat.succ_le_succ hm) g Dt fun s => by
      change H (q s.1) = Cover.map U G (F (q s.1))
      obtain ⟨t, y, e⟩ : ∃ t y, q s.1 = (t, y) := ⟨_, _, rfl⟩
      have hs := (hq s.1).1 s.2
      rw [e] at hs ⊢
      by_cases h0 : t = 0
      · subst h0
        change H (0, y) = Cover.map U G (if (0 : I) = 0 then α y else β y)
        rw [ite_eq_left rfl, H.apply_zero]
        rfl
      · change H (t, y) = Cover.map U G (if t = 0 then α y else β y)
        rw [ite_eq_right h0]
        rcases hs with (h | h) | h
        · exact (h0 h).elim
        · change t = 1 at h
          subst h
          rw [H.apply_one]
          rfl
        · change y ∈ SimplexBoundary.boundary m at h
          rw [H.eq_snd t h]
          rfl
  have Kbd : ∀ t y, ((t = 0 ∨ t = 1) ∨ y ∈ SimplexBoundary.boundary m) →
      K (q.symm (t, y)) = F (t, y) := by
    intro t y h
    have mem : q.symm (t, y) ∈ SimplexBoundary.boundary (m + 1) := by
      rw [hq, q.apply_symm_apply]
      exact h
    refine (hK ⟨_, mem⟩).trans ?_
    change F (q (q.symm (t, y))) = _
    rw [q.apply_symm_apply]
  let H' : C(I × Simplex m, N) :=
    ⟨fun z => Cover.base U G (K (q.symm (σ z.1, z.2))),
      (Cover.base U G).continuous.comp (K.continuous.comp (q.symm.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)))⟩
  have H0 : ∀ y, H' (0, y) = p (D y) := fun y => by
    change Cover.base U G (K (q.symm (σ 0, y))) = _
    rw [unitInterval.symm_zero, Kbd 1 y (Or.inl (Or.inr rfl))]
    change Cover.base U G (if (1 : I) = 0 then α y else β y) = _
    rw [ite_eq_right one_ne_zero]
    rfl
  let Γ := hp.liftHomotopy H' D H0
  have pΓ : ∀ z, p (Γ z) = H' z := fun z => congrFun (hp.liftHomotopy_lifts H' D H0) z
  have Γ0 : ∀ y, Γ (0, y) = D y := fun y => hp.liftHomotopy_zero H' D H0 y
  have end₁ : ∀ y, p (Γ (1, y)) = ι (h₀ y) := fun y => by
    rw [pΓ]
    change Cover.base U G (K (q.symm (σ 1, y))) = _
    rw [unitInterval.symm_one, Kbd 0 y (Or.inl (Or.inl rfl))]
    change Cover.base U G (if (0 : I) = 0 then α y else β y) = _
    rw [ite_eq_left rfl]
    rfl
  have const : ∀ (s : SimplexBoundary.boundary m) (t : I), Γ (t, s.1) = D s.1 := by
    intro s t
    have stat : ∀ t, H' (t, s.1) = p (D s.1) := by
      intro t
      change Cover.base U G (K (q.symm (σ t, s.1))) = _
      rw [Kbd _ _ (Or.inr s.2)]
      change Cover.base U G (if σ t = 0 then α s.1 else β s.1) = _
      split_ifs
      · exact h₀bd s
      · rfl
    have c : (fun t => Γ (t, s.1)) = fun _ => D s.1 :=
      hp.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun t => (pΓ _).trans (stat t)) 0 (Γ0 s.1)
    exact congrFun c t
  let h : C(Simplex m, ↥(p ⁻¹' range ι)) :=
    ⟨fun y => ⟨Γ (1, y), h₀ y, (end₁ y).symm⟩,
      (Γ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨h, fun s => Subtype.ext ((const s 1).trans (hD s)), ⟨?_⟩⟩
  exact
    { toFun := fun z => Γ (σ z.1, z.2)
      continuous_toFun := Γ.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y => by
        change Γ (σ 0, y) = Γ (1, y)
        rw [unitInterval.symm_zero]
      map_one_left := fun y => by
        change Γ (σ 1, y) = D y
        rw [unitInterval.symm_one, Γ0]
      prop' := fun t y hy => by
        change Γ (σ t, y) = Γ (1, y)
        rw [const ⟨y, hy⟩, const ⟨y, hy⟩] }

end RelativeLift

section RelativeVanishing

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

theorem subsingleton_relative_of_relative_lift (A : Set X) (hA : A.Nonempty) (k : ℕ)
    (lift : ∀ m ≤ k, ∀ (a : C(SimplexBoundary.boundary m, ↥A)) (D : C(Simplex m, X)),
      (∀ s : SimplexBoundary.boundary m, D s.1 = (a s).1) → ∃ h : C(Simplex m, ↥A),
        (∀ s : SimplexBoundary.boundary m, h s.1 = a s) ∧
          ((ContinuousMap.mk (Subtype.val : ↥A → X) continuous_subtype_val).comp h).HomotopicRel
            D (SimplexBoundary.boundary m))
    (n : ℕ) (hn : n ≤ k) : Subsingleton (Relative.Homology ℤ A n) := by
  have : Nonempty ↥A := hA.to_subtype
  let f : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let e : C(↥A, PEmpty.{u + 1} → I) := ContinuousMap.const _ fun i => i.elim
  let ι := f.prodMk e
  have inj : Injective ι := fun a b h => Subtype.ext (congrArg Prod.fst h)
  obtain ⟨S⟩ := Novikov.Fibering.Whitehead.nonempty_compression inj k (fun m hm y v =>
    Novikov.Fibering.Whitehead.null_of_relative_lift f e m (lift m hm) y v) k le_rfl
  let τ' : ∀ m, C(Simplex m, X) → C(Simplex m, X × (PEmpty.{u + 1} → I)) := fun _ τ =>
    τ.prodMk (ContinuousMap.const _ fun i => i.elim)
  let H : ∀ m, C(Simplex m, X) → C(I × Simplex m, X) := fun m τ =>
    ⟨fun z => ((S.lift m (τ' m τ) z.2).1.2 z.1).1,
      continuous_fst.comp ((continuous_snd.comp (continuous_subtype_val.comp
        ((S.lift m (τ' m τ)).continuous.comp continuous_snd))).eval continuous_fst)⟩
  have start : ∀ m τ y, H m τ (0, y) ∈ A := fun m τ y => by
    have h := (S.lift m (τ' m τ) y).2
    change ((S.lift m (τ' m τ) y).1.2 0).1 ∈ A
    rw [h]
    exact (S.lift m (τ' m τ) y).1.1.2
  have finish : ∀ m ≤ k, ∀ τ y, H m τ (1, y) = τ y := fun m hm τ y =>
    congrArg Prod.fst (S.ends m hm (τ' m τ) y)
  have face : ∀ m, m + 1 ≤ k → ∀ (τ : C(Simplex (m + 1), X)) (i : Fin (m + 2)),
      (H (m + 1) τ).comp (Prism.prism.coface i) = H m (τ.comp (facet i)) := by
    intro m hm τ i
    refine ContinuousMap.ext fun z => ?_
    have h := DFunLike.congr_fun (S.face m hm (τ' (m + 1) τ) i) z.2
    change ((S.lift (m + 1) (τ' (m + 1) τ) (facet i z.2)).1.2 z.1).1 =
      ((S.lift m (τ' m (τ.comp (facet i))) z.2).1.2 z.1).1
    exact congrArg (fun w : Novikov.Serre.MappingPathSpace ι => (w.1.2 z.1).1) h
  have inside : ∀ m ≤ k, ∀ τ : C(Simplex m, X), (∀ y, τ y ∈ A) →
      ∀ z, H m τ z = τ z.2 := by
    intro m hm τ hτ z
    let α : C(Simplex m, ↥A) := ⟨fun y => ⟨τ y, hτ y⟩, τ.continuous.subtype_mk _⟩
    have e₁ : τ' m τ = ι.comp α :=
      ContinuousMap.ext fun y => Prod.ext rfl (funext fun i => i.elim)
    have h := DFunLike.congr_fun (S.base m hm α) z.2
    rw [← e₁] at h
    exact congrArg (fun w : Novikov.Serre.MappingPathSpace ι => (w.1.2 z.1).1) h
  let hom : ∀ m, Chains ℤ (I × Simplex m) (m + 1) := fun m =>
    Prism.contractions.homotopyChains (Prism.sliceChains ℤ 0) (Prism.sliceChains ℤ 1) m
  have aug : Chains.augment ℤ ((Prism.sliceChains ℤ 0).x 0) =
      Chains.augment ℤ ((Prism.sliceChains ℤ 1).x 0) := by
    rw [Prism.augment_slice, Prism.augment_slice]
  let P : ∀ m, Chains ℤ X m →ₗ[ℤ] Chains ℤ X (m + 1) := fun m =>
    linearExtend fun τ => push ℤ (H m τ) (m + 1) (hom m)
  let R : ∀ m, Chains ℤ X m →ₗ[ℤ] Chains ℤ X m := fun m =>
    linearExtend fun τ => push ℤ (H m τ) m ((Prism.sliceChains ℤ 0).x m)
  have Pgen : ∀ m (τ : C(Simplex m, X)), P m (generator τ) = push ℤ (H m τ) (m + 1) (hom m) :=
    fun m τ => linearExtend_generator _ _
  have Rgen : ∀ m (τ : C(Simplex m, X)),
      R m (generator τ) = push ℤ (H m τ) m ((Prism.sliceChains ℤ 0).x m) :=
    fun m τ => linearExtend_generator _ _
  have top : ∀ m ≤ k, ∀ τ : C(Simplex m, X),
      push ℤ (H m τ) m ((Prism.sliceChains ℤ 1).x m) = generator τ := by
    intro m hm τ
    change push ℤ (H m τ) m (generator (Prism.slice 1 m)) = _
    rw [push_generator]
    exact congrArg _ (ContinuousMap.ext fun y => finish m hm τ y)
  have range : ∀ m (c : Chains ℤ X m), R m c ∈ supportedIn ℤ A m := by
    intro m c
    have h : (supportedIn ℤ A m).mkQ ∘ₗ R m = 0 := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Rgen]
      change push ℤ (H m τ) m (generator (Prism.slice 0 m)) ∈ _
      rw [push_generator]
      exact generator_mem_supported fun y => start m τ y
    have g := LinearMap.congr_fun h c
    rwa [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at g
  have below : ∀ m ≤ k, ∀ c ∈ supportedIn ℤ A m, P m c ∈ supportedIn ℤ A (m + 1) := by
    intro m hm c hc
    refine (supported_le (M := (supportedIn ℤ A (m + 1)).comap (P m)) fun τ hτ => ?_) hc
    refine Submodule.mem_comap.2 ?_
    rw [Pgen]
    have e₁ : H m τ = τ.comp ContinuousMap.snd :=
      ContinuousMap.ext fun z => inside m hm τ hτ z
    rw [e₁, ← push_comp]
    have mt : MapsTo τ univ A := fun y _ => hτ y
    exact push_supportedIn ℤ τ mt _ (mem_supportedIn_univ _)
  have zero : ∀ c : Chains ℤ X 0, 0 ≤ k →
      boundary ℤ 0 (P 0 c) = R 0 c - c := by
    intro c h0
    have h : (boundary ℤ 0).comp (P 0) = R 0 - LinearMap.id := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Pgen, Rgen,
        ← push_boundary]
      have hb : boundary ℤ 0 (hom 0) =
          (Prism.sliceChains ℤ 0).x 0 - (Prism.sliceChains ℤ 1).x 0 :=
        Prism.contractions.boundary_homotopyChains_zero _ _ aug
      refine (congrArg (push ℤ (H 0 τ) 0) hb).trans
        ((map_sub (push ℤ (H 0 τ) 0) _ _).trans ?_)
      rw [top 0 h0]
    exact LinearMap.congr_fun h c
  have succ : ∀ m, m + 1 ≤ k → ∀ c : Chains ℤ X (m + 1),
      boundary ℤ (m + 1) (P (m + 1) c) = R (m + 1) c - c - P m (boundary ℤ m c) := by
    intro m hm c
    have h : (boundary ℤ (m + 1)).comp (P (m + 1)) =
        R (m + 1) - LinearMap.id - (P m).comp (boundary ℤ m) := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, Pgen, Rgen, ← push_boundary]
      have hb : boundary ℤ (m + 1) (hom (m + 1)) =
          (Prism.sliceChains ℤ 0).x (m + 1) - (Prism.sliceChains ℤ 1).x (m + 1) -
            ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val •
              push ℤ (Prism.prism.coface i) (m + 1) (hom m) :=
        (Prism.contractions.boundary_homotopyChains_succ _ _ aug m).trans
          (congrArg _ (CosemisimplicialSpace.coboundary_apply _ _ _))
      refine (congrArg (push ℤ (H (m + 1) τ) (m + 1)) hb).trans
        ((map_sub (push ℤ (H (m + 1) τ) (m + 1)) _ _).trans ?_)
      refine congrArg₂ (· - ·) ((map_sub (push ℤ (H (m + 1) τ) (m + 1)) _ _).trans
        (congrArg₂ (· - ·) rfl (top (m + 1) hm τ))) ?_
      refine (map_sum (push ℤ (H (m + 1) τ) (m + 1)) _ _).trans
        (Eq.trans ?_ ((congrArg (P m) (boundary_generator ℤ τ)).trans (map_sum (P m) _ _)).symm)
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (map_zsmul (push ℤ (H (m + 1) τ) (m + 1)) _ _).trans
        (Eq.trans ?_ (map_zsmul (P m) _ _).symm)
      refine congrArg _ ?_
      erw [push_comp, face m hm, Pgen]
      rfl
    exact LinearMap.congr_fun h c
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ A).exists_representative n z
  rw [(Relative.complex ℤ A).cycleClass_eq_zero_iff]
  obtain ⟨c, rfl⟩ := (supportedComplex ℤ A).shortExact.surjective n y
  have kills : ∀ (m : ℕ) (a : Chains ℤ X m), a ∈ supportedIn ℤ A m →
      (supportedComplex ℤ A).projection.f m a = 0 := fun m a ha =>
    (Submodule.Quotient.mk_eq_zero _).2 ha
  have rest : ∀ (m : ℕ), m ≤ k → ∀ c : Chains ℤ X m,
      (∃ r ∈ supportedIn ℤ A m, boundary ℤ m (-(P m c)) = c + r) →
      (supportedComplex ℤ A).projection.f m c ∈ (Relative.complex ℤ A).boundaries m := by
    rintro m - c ⟨r, hr, e₁⟩
    refine ⟨(supportedComplex ℤ A).projection.f (m + 1) (-(P m c)), ?_⟩
    refine ((supportedComplex ℤ A).projection.comm m _).symm.trans ?_
    change (supportedComplex ℤ A).projection.f m (boundary ℤ m (-(P m c))) = _
    rw [e₁]
    refine (map_add ((supportedComplex ℤ A).projection.f m) c r).trans ?_
    exact (congrArg _ (kills m r hr)).trans (add_zero _)
  refine rest n hn c ?_
  cases n with
  | zero =>
    refine ⟨-(R 0 c), neg_mem (range 0 c), ?_⟩
    exact (map_neg (boundary ℤ 0) _).trans ((congrArg Neg.neg (zero c hn)).trans
      ((neg_sub _ _).trans (sub_eq_add_neg _ _)))
  | succ m =>
    have hc : boundary ℤ m c ∈ supportedIn ℤ A m := by
      have h : (Relative.complex ℤ A).d m ((supportedComplex ℤ A).projection.f (m + 1) c) = 0 := hy
      rw [← (supportedComplex ℤ A).projection.comm m c] at h
      exact (Submodule.Quotient.mk_eq_zero _).1 h
    refine ⟨P m (boundary ℤ m c) - R (m + 1) c,
      sub_mem (below m (Nat.le_of_succ_le hn) _ hc) (range (m + 1) c), ?_⟩
    exact (map_neg (boundary ℤ (m + 1)) _).trans ((congrArg Neg.neg (succ m hn c)).trans
      ((neg_sub _ _).trans ((sub_sub_eq_add_sub _ _ _).trans
        ((congrArg (· - R (m + 1) c) (add_comm _ _)).trans (add_sub_assoc _ _ _)))))

end RelativeVanishing

end Novikov.WallSurgery.Odd
