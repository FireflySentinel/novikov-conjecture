module

public import Novikov.WallSurgery.Normal.BelowMiddle.Key
public import Novikov.WallSurgery.Normal.BelowMiddle.ENR
public import Novikov.WallSurgery.Normal.BelowMiddle.LowKernel
public import Novikov.WallSurgery.Normal.BelowMiddle.Trace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open Novikov.TopologicalMicrobundle
open SmoothCobordism (HandleSphere)

section Restrict

variable {Y : Type u} {X : Type v} [TopologicalSpace Y] [TopologicalSpace X] {f : C(Y, X)}
  {C : Set X} {S : Set Y} {fC : C(S, C)} {r : ℕ}

def SphereDatum.ofRestrict (β : SphereDatum fC r) (hfC : ∀ y, (fC y).1 = f y.1) :
    SphereDatum f r where
  sphere := (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y)).comp β.sphere
  disc := (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).comp β.disc
  disc_sphere z := (congrArg Subtype.val (β.disc_sphere z)).trans (hfC _)

theorem SphereDatum.IsTrivial.ofRestrict {β : SphereDatum fC r} (hfC : ∀ y, (fC y).1 = f y.1)
    (t : β.IsTrivial) : (β.ofRestrict hfC).IsTrivial := by
  obtain ⟨k, hk, ⟨H⟩⟩ := t
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y)).comp k,
    fun z => congrArg Subtype.val (hk z), ⟨⟨⟨⟨fun w => (H w).1,
      continuous_subtype_val.comp H.continuous⟩, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩⟩
  · exact (congrArg Subtype.val (H.apply_zero x)).trans (hfC _)
  · exact congrArg Subtype.val (H.apply_one x)
  · exact (congrArg Subtype.val (H.eq_fst t hx)).trans (hfC _)

theorem SphereDatum.IsTrivial.restrict (hC : IsClopen C) (hS : ∀ y, y ∈ S ↔ f y ∈ C)
    (hfC : ∀ y, (fC y).1 = f y.1) {β : SphereDatum fC r}
    (t : (β.ofRestrict hfC).IsTrivial) : β.IsTrivial := by
  obtain ⟨k, hk, ⟨H⟩⟩ := t
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have mem (w) : H w ∈ C := by
    have h := (isPreconnected_range H.continuous).subset_isClopen hC
      ⟨H (1, ⟨0, mem_closedBall_self zero_le_one⟩), mem_range_self _, by
        rw [H.apply_one]
        exact (β.disc _).2⟩
    exact h (mem_range_self w)
  have memS (x) : k x ∈ S := (hS _).2 (by
    have h : H (0, x) = f (k x) := H.apply_zero x
    exact h ▸ mem _)
  refine ⟨⟨fun x => ⟨k x, memS x⟩, k.continuous.subtype_mk _⟩, fun z => Subtype.ext (hk z),
    ⟨⟨⟨⟨fun w => ⟨H w, mem w⟩, H.continuous.subtype_mk _⟩, fun x => Subtype.ext ?_,
      fun x => Subtype.ext ?_⟩, fun t x hx => Subtype.ext ?_⟩⟩⟩
  · exact (H.apply_zero x).trans (hfC ⟨k x, memS x⟩).symm
  · exact H.apply_one x
  · exact (H.eq_fst t hx).trans (hfC ⟨k x, memS x⟩).symm

theorem isConnectedMap_of_restrict (hC : IsClopen C) (hS : ∀ y, y ∈ S ↔ f y ∈ C)
    (hfC : ∀ y, (fC y).1 = f y.1) {k : ℕ} (h : IsConnectedMap k f) : IsConnectedMap k fC :=
  fun r hr β => SphereDatum.IsTrivial.restrict hC hS hfC (h r hr (β.ofRestrict hfC))

end Restrict

theorem injective_fundamentalGroup_map_iff {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] (φ : C(M, X)) (x : M) :
    Injective (FundamentalGroup.map φ x) ↔
      ∀ γ γ' : Path x x, (γ.map φ.continuous).Homotopic (γ'.map φ.continuous) →
        γ.Homotopic γ' := by
  constructor
  · intro h γ γ' e
    have : FundamentalGroup.map φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.map φ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) :=
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 e)
    exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (h this))
  · intro h a b e
    obtain ⟨γ, hγ⟩ := Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨γ', hγ'⟩ := Quotient.mk_surjective (FundamentalGroup.toPath b)
    have ha : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
      (congrArg FundamentalGroup.fromPath hγ).symm
    have hb : b = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') :=
      (congrArg FundamentalGroup.fromPath hγ').symm
    rw [ha, hb] at e ⊢
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (h γ γ' (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath e))))

theorem exists_sphereGenerators_of_pathConnected {M X : Type} [TopologicalSpace M]
    [TopologicalSpace X] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X]
    [PathConnectedSpace M] [PathConnectedSpace X]
    (hM : IsEuclideanNeighborhoodRetract M) (hX : IsEuclideanNeighborhoodRetract X)
    (φ : C(M, X)) (n : ℕ) (hφ : IsConnectedMap (n + 1) φ)
    (hinj : ∀ x, Injective (FundamentalGroup.map φ x)) :
    ∃ (N : ℕ) (α : Fin N → SphereDatum φ (n + 2)),
      ∀ (Z : Type w) [TopologicalSpace Z] (i : C(M, Z)) (Φ : C(Z, X)) (h : Φ.comp i = φ),
        IsConnectedMap (n + 1) i → (∀ j, ((α j).push i Φ h).IsTrivial) →
          IsConnectedMap (n + 2) Φ := by
  obtain ⟨N, α, hα⟩ := exists_isSphereGenerating_of_pathConnected hM hX φ n hφ hinj
  refine ⟨N, α, fun Z _ i Φ h hi ht => ?_⟩
  choose k hk E using ht
  let ζ : C(Fin N × HandleSphere (n + 2), M) :=
    ⟨fun p => (α p.1).sphere p.2,
      continuous_prod_of_discrete_left.2 fun j => (α j).sphere.continuous⟩
  let l : C(Fin N × HandleSphere (n + 2),
      Fin N × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    (ContinuousMap.id (Fin N)).prodMap ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨D, _, a, b, H, hD, ha, -⟩ := exists_doubleMappingCylinder.{0, w} ζ l
  have hl : IsConnectedBelowMap (n + 2) l := fun r hr β =>
    isConnectedMap_prodMap (isConnectedMap_homeomorph (Homeomorph.refl (Fin N)) (n + 1))
      (isConnectedMap_sphereToBall (n + 1)) r (by omega) β
  have haconn : IsConnectedMap (n + 1) a := fun r hr β => ha (n + 2) hl r (by omega) β
  let κ : C(Fin N × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Z) :=
    ⟨fun p => k p.1 p.2, continuous_prod_of_discrete_left.2 fun j => (k j).continuous⟩
  obtain ⟨Ψ, hΨa, hΨb, hΨH⟩ := hD i κ (ContinuousMap.ext fun p => (hk p.1 p.2).symm)
  have e : (Φ.comp Ψ).comp a = φ := by
    rw [ContinuousMap.comp_assoc, hΨa, h]
  have pushes : ∀ j, ((α j).push a (Φ.comp Ψ) e).IsTrivial := by
    intro j
    let st : C(HandleSphere (n + 2), Fin N × HandleSphere (n + 2)) :=
      ⟨fun z => (j, z), by fun_prop⟩
    let d : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, D) :=
      b.comp ⟨fun x => (j, x), by fun_prop⟩
    obtain ⟨F, hF0, hF⟩ := exists_disc_homotopy d
      ⟨fun w => H (unitInterval.symm w.1, st w.2), H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (st.continuous.comp continuous_snd))⟩ fun z => by
        change H (unitInterval.symm 0, (j, z)) = b (j, sphereToBall z)
        rw [unitInterval.symm_zero]
        exact H.apply_one (j, z)
    let d' : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, D) :=
      F.comp ⟨fun x => (1, x), by fun_prop⟩
    have hd' (z : HandleSphere (n + 2)) : d' (sphereToBall z) = a ((α j).sphere z) := by
      change F (1, sphereToBall z) = _
      rw [hF]
      change H (unitInterval.symm 1, (j, z)) = _
      rw [unitInterval.symm_one]
      exact H.apply_zero (j, z)
    refine ⟨d', hd', ?_⟩
    have hΨd (x) : Ψ (d x) = k j x := DFunLike.congr_fun hΨb (j, x)
    have first : ((Φ.comp Ψ).comp d').HomotopicRel (Φ.comp (k j)) (range sphereToBall) := by
      refine ContinuousMap.HomotopicRel.symm ⟨⟨⟨(Φ.comp Ψ).comp F, fun x => ?_, fun x => rfl⟩,
        fun t x hx => ?_⟩⟩
      · change Φ (Ψ (F (0, x))) = Φ (k j x)
        rw [hF0, hΨd]
      · obtain ⟨z, rfl⟩ := hx
        change Φ (Ψ (F (t, sphereToBall z))) = Φ (k j (sphereToBall z))
        rw [hF]
        change Φ (Ψ (H (unitInterval.symm t, (j, z)))) = _
        rw [hΨH, hk]
        rfl
    exact first.trans (E j)
  have hΦ₀ := hα D a (Φ.comp Ψ) e haconn pushes
  intro r hr β
  obtain ⟨γ, hγ⟩ := exists_homotopic_push_of_pred (j := i) (Φ := Φ)
    (fun p hp => hi p (by omega)) β
  refine SphereDatum.IsTrivial.of_homotopic hγ ?_
  have bd (z : HandleSphere r) : γ.disc (sphereToBall z) = ((Φ.comp Ψ).comp a) (γ.sphere z) :=
    (γ.disc_sphere z).trans (DFunLike.congr_fun (h.trans e.symm) _)
  obtain ⟨m, hm, Em⟩ := hΦ₀ r hr ⟨a.comp γ.sphere, γ.disc, bd⟩
  exact ⟨Ψ.comp m, fun z => (congrArg Ψ (hm z)).trans (DFunLike.congr_fun hΨa _), Em⟩

theorem isEuclideanNeighborhoodRetract_of_isOpen {X : Type u} [TopologicalSpace X]
    (h : IsEuclideanNeighborhoodRetract X) {S : Set X} (hS : IsOpen S) :
    IsEuclideanNeighborhoodRetract S := by
  obtain ⟨N, V, hV, i, r, hr⟩ := h
  let W : Set (Fin N → ℝ) := Subtype.val '' (r ⁻¹' S)
  have hWV (w : W) : w.1 ∈ V := by
    obtain ⟨v, -, hv⟩ := w.2
    exact hv ▸ v.2
  have hrW (w : W) : r ⟨w.1, hWV w⟩ ∈ S := by
    obtain ⟨v, hv, e⟩ := w.2
    have : (⟨w.1, hWV w⟩ : V) = v := Subtype.ext e.symm
    exact this ▸ hv
  refine ⟨N, W, hV.isOpenMap_subtype_val _ (hS.preimage r.continuous),
    ⟨fun x => ⟨(i x.1).1, i x.1, show r (i x.1) ∈ S from (hr x.1).symm ▸ x.2, rfl⟩,
      (continuous_subtype_val.comp (i.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
    ⟨fun w => ⟨r ⟨w.1, hWV w⟩, hrW w⟩,
      (r.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩,
    fun x => Subtype.ext (hr x.1)⟩

theorem exists_sphereGenerators_of_isConnectedMap {M X : Type} [TopologicalSpace M]
    [TopologicalSpace X] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X]
    (hM : IsEuclideanNeighborhoodRetract M) (hX : IsEuclideanNeighborhoodRetract X)
    (φ : C(M, X)) (n : ℕ) (hφ : IsConnectedMap (n + 1) φ)
    (hinj : ∀ x, Injective (FundamentalGroup.map φ x)) :
    ∃ (N : ℕ) (α : Fin N → SphereDatum φ (n + 2)),
      ∀ (Z : Type w) [TopologicalSpace Z] (i : C(M, Z)) (Φ : C(Z, X)) (h : Φ.comp i = φ),
        IsConnectedMap (n + 1) i → (∀ j, ((α j).push i Φ h).IsTrivial) →
          IsConnectedMap (n + 2) Φ := by
  obtain ⟨m, y, hy⟩ := exists_joined_representatives hX
  have clopen (x : X) : IsClopen (pathComponent x) := by
    obtain ⟨K, V, hV, i, r, hr⟩ := hX
    have := hV.locallyPathConnectedSpace
    have e : pathComponent x = i ⁻¹' pathComponent (i x) := by
      ext z
      constructor
      · exact fun h => ⟨h.somePath.map i.continuous⟩
      · exact fun h => ⟨(h.somePath.map r.continuous).cast (hr x).symm (hr z).symm⟩
    rw [e]
    exact (IsClopen.pathComponent (i x)).preimage i.continuous
  have comp (j : Fin m) : ∃ (N : ℕ) (α : Fin N → SphereDatum
        (⟨fun x => ⟨φ x.1, x.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
          C(φ ⁻¹' pathComponent (y j), pathComponent (y j))) (n + 2)),
      ∀ (Z : Type w) [TopologicalSpace Z] (i : C(φ ⁻¹' pathComponent (y j), Z))
        (Φ : C(Z, pathComponent (y j)))
        (h : Φ.comp i = ⟨fun x => ⟨φ x.1, x.2⟩,
          (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩),
        IsConnectedMap (n + 1) i → (∀ k, ((α k).push i Φ h).IsTrivial) →
          IsConnectedMap (n + 2) Φ := by
    set C : Set X := pathComponent (y j) with hC
    set S : Set M := φ ⁻¹' C with hS
    have hCc : IsClopen C := clopen (y j)
    have hSc : IsClopen S := hCc.preimage φ.continuous
    have : CompactSpace C := isCompact_iff_compactSpace.1 hCc.isClosed.isCompact
    have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isClosed.isCompact
    have : PathConnectedSpace C :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
    have point : S.Nonempty := by
      have e : IsEmpty (HandleSphere 0) := inferInstance
      obtain ⟨k, -, ⟨E⟩⟩ := hφ 0 (Nat.zero_le _)
        ⟨⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩, ContinuousMap.const _ (y j),
          fun z => isEmptyElim z⟩
      let c : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
      refine ⟨k c, ?_⟩
      have p : Joined (φ (k c)) (y j) :=
        ⟨⟨⟨fun t => E (t, c), by fun_prop⟩, E.apply_zero c, E.apply_one c⟩⟩
      exact p.symm
    have joined : ∀ a ∈ S, ∀ b ∈ S, JoinedIn S a b := by
      intro a ha b hb
      obtain ⟨γ⟩ : Joined (φ b) (φ a) := (show Joined (y j) (φ b) from hb).symm.trans ha
      let z₀ (z : HandleSphere 1) : ℝ := z.1 0
      have sq (z : HandleSphere 1) : z₀ z = 1 ∨ z₀ z = -1 := by
        have h := EuclideanSpace.real_norm_sq_eq z.1
        rw [mem_sphere_zero_iff_norm.1 z.2, one_pow, Fin.sum_univ_one] at h
        exact sq_eq_one_iff.1 h.symm
      have : Finite (HandleSphere 1) := by
        refine Finite.of_injective (fun z : HandleSphere 1 => decide (z₀ z = 1)) fun z w h => ?_
        have e : z₀ z = z₀ w := by
          rcases sq z with hz | hz <;> rcases sq w with hw | hw <;> simp [hz, hw] at h ⊢ <;>
            norm_num at h
        refine Subtype.ext (PiLp.ext fun i => ?_)
        rw [Fin.fin_one_eq_zero i]
        exact e
      let ζ : C(HandleSphere 1, M) :=
        ⟨fun z => if z₀ z = 1 then a else b, continuous_of_discreteTopology⟩
      let d : C(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, X) :=
        γ.toContinuousMap.comp ⟨fun x => clampI ((x.1 0 + 1) / 2), clampI.continuous.comp
          ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
            continuous_const).div_const 2)⟩
      have bd (z : HandleSphere 1) : d (sphereToBall z) = φ (ζ z) := by
        change γ (clampI ((z₀ z + 1) / 2)) = φ (if z₀ z = 1 then a else b)
        rcases sq z with h | h
        · rw [ite_eq_left h, clampI_one (by rw [h]; norm_num), γ.target]
        · have h' : ¬z₀ z = 1 := by
            rw [h]
            norm_num
          rw [ite_eq_right h', clampI_zero (by rw [h]; norm_num), γ.source]
      obtain ⟨k, hk, -⟩ := hφ 1 (by omega) ⟨ζ, d, bd⟩
      let p (t : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
      have hp (t : I) : p (2 * t - 1) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
        rw [mem_closedBall_zero_iff]
        change ‖EuclideanSpace.single (0 : Fin 1) (2 * (t : ℝ) - 1)‖ ≤ 1
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [t.2.1, t.2.2]
      let e₁ : HandleSphere 1 := ⟨p 1, by
        rw [mem_sphere_zero_iff_norm]
        change ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1
        rw [PiLp.norm_single, norm_one]⟩
      let e₀ : HandleSphere 1 := ⟨p (-1), by
        rw [mem_sphere_zero_iff_norm]
        change ‖EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)‖ = 1
        rw [PiLp.norm_single, norm_neg, norm_one]⟩
      have h₁ : k (sphereToBall e₁) = a := by
        rw [hk]
        exact ite_eq_left (by change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1; simp)
      have h₀ : k (sphereToBall e₀) = b := by
        rw [hk]
        exact ite_eq_right (by
          change ¬(EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 = 1
          norm_num)
      have pcont : Continuous p := by
        have e : p = fun s => WithLp.toLp 2 fun _ : Fin 1 => s :=
          funext fun s => PiLp.ext fun i => by
            rw [Fin.fin_one_eq_zero i]
            simp [p]
        rw [e]
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
      have pc : Continuous fun t : I => (⟨p (2 * t - 1), hp t⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
        (pcont.comp ((continuous_const.mul continuous_subtype_val).sub
          continuous_const)).subtype_mk _
      let l : Path b a :=
        { toFun := fun t => k ⟨p (2 * t - 1), hp t⟩
          continuous_toFun := k.continuous.comp pc
          source' := by
            refine Eq.trans (congrArg k (Subtype.ext ?_)) h₀
            change p (2 * ((0 : I) : ℝ) - 1) = p (-1)
            rw [Set.Icc.coe_zero, mul_zero, zero_sub]
          target' := by
            refine Eq.trans (congrArg k (Subtype.ext ?_)) h₁
            change p (2 * ((1 : I) : ℝ) - 1) = p 1
            rw [Set.Icc.coe_one, mul_one]
            congr 1
            norm_num }
      have mem (t) : l t ∈ S :=
        (isPreconnected_range l.continuous).subset_isClopen hSc
          ⟨b, ⟨0, l.source⟩, hb⟩ (mem_range_self t)
      exact JoinedIn.symm ⟨l, mem⟩
    have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1
      ⟨point.some, point.some_mem, fun {b} hb => joined _ point.some_mem _ hb⟩
    let φC : C(S, C) :=
      ⟨fun x => ⟨φ x.1, x.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hφC : IsConnectedMap (n + 1) φC :=
      isConnectedMap_of_restrict (f := φ) hCc (fun _ => Iff.rfl) (fun _ => rfl) hφ
    have hinjC (x : S) : Injective (FundamentalGroup.map φC x) := by
      rw [injective_fundamentalGroup_map_iff]
      intro γ γ' e
      have e₁ : ((γ.map continuous_subtype_val).map φ.continuous).Homotopic
          ((γ'.map continuous_subtype_val).map φ.continuous) :=
        e.map ⟨Subtype.val, continuous_subtype_val⟩
      obtain ⟨H⟩ := (injective_fundamentalGroup_map_iff φ x.1).1 (hinj x.1) _ _ e₁
      have mem (w) : H w ∈ S :=
        (isPreconnected_range H.continuous).subset_isClopen hSc
          ⟨x.1, ⟨(0, 0), (H.apply_zero 0).trans (congrArg Subtype.val γ.source)⟩, x.2⟩
          (mem_range_self w)
      exact ⟨⟨⟨⟨fun w => ⟨H w, mem w⟩, H.continuous.subtype_mk _⟩,
        fun t => Subtype.ext (H.apply_zero t), fun t => Subtype.ext (H.apply_one t)⟩,
        fun s t ht => Subtype.ext (H.eq_fst s ht)⟩⟩
    exact exists_sphereGenerators_of_pathConnected.{w}
      (isEuclideanNeighborhoodRetract_of_isOpen hM hSc.isOpen)
      (isEuclideanNeighborhoodRetract_of_isOpen hX hCc.isOpen) φC n hφC hinjC
  choose N α hα using comp
  refine ⟨∑ j, N j, fun p => (α (finSigmaFinEquiv.symm p).1
    (finSigmaFinEquiv.symm p).2).ofRestrict fun _ => rfl, fun Z _ i Φ h hi ht => ?_⟩
  intro r hr β
  have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  let c₀ : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨j, hj⟩ := hy (β.disc c₀)
  have hd (x) : β.disc x ∈ pathComponent (y j) :=
    hj.trans ((PathConnectedSpace.joined c₀ x).map β.disc.continuous)
  have hW : IsClopen (Φ ⁻¹' pathComponent (y j)) := (clopen (y j)).preimage Φ.continuous
  have memΦ (x : φ ⁻¹' pathComponent (y j)) : Φ (i x.1) ∈ pathComponent (y j) := by
    have e : Φ (i x.1) = φ x.1 := DFunLike.congr_fun h x.1
    exact e ▸ x.2
  let iC : C(φ ⁻¹' pathComponent (y j), Φ ⁻¹' pathComponent (y j)) :=
    ⟨fun x => ⟨i x.1, memΦ x⟩, (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ΦC : C(Φ ⁻¹' pathComponent (y j), pathComponent (y j)) :=
    ⟨fun z => ⟨Φ z.1, z.2⟩, (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hC : ΦC.comp iC = ⟨fun x => ⟨φ x.1, x.2⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩ :=
    ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun h x.1)
  have hiC : IsConnectedMap (n + 1) iC :=
    isConnectedMap_of_restrict (f := i) hW
      (fun x => by
        change φ x ∈ pathComponent (y j) ↔ Φ (i x) ∈ pathComponent (y j)
        rw [show Φ (i x) = φ x from DFunLike.congr_fun h x]) (fun _ => rfl) hi
  have pushes (k : Fin (N j)) : ((α j k).push iC ΦC hC).IsTrivial := by
    refine SphereDatum.IsTrivial.restrict (f := Φ) (clopen (y j)) (fun _ => Iff.rfl)
      (fun _ => rfl) ?_
    have key : ∀ p : Σ j, Fin (N j), p = ⟨j, k⟩ →
        (((α p.1 p.2).ofRestrict fun _ => rfl).push i Φ h).IsTrivial →
          ((((α j k).push iC ΦC hC).ofRestrict (f := Φ) fun _ => rfl)).IsTrivial := by
      rintro p rfl t
      exact t
    exact key _ (finSigmaFinEquiv.symm_apply_apply _) (ht (finSigmaFinEquiv ⟨j, k⟩))
  have hΦC := hα j _ iC ΦC hC hiC pushes
  have hs (z : HandleSphere r) : Φ (β.sphere z) ∈ pathComponent (y j) := by
    rw [← β.disc_sphere z]
    exact hd _
  let βC : SphereDatum ΦC r :=
    { sphere := ⟨fun z => ⟨β.sphere z, hs z⟩, β.sphere.continuous.subtype_mk _⟩
      disc := ⟨fun x => ⟨β.disc x, hd x⟩, β.disc.continuous.subtype_mk _⟩
      disc_sphere := fun z => Subtype.ext (β.disc_sphere z) }
  exact SphereDatum.IsTrivial.ofRestrict (f := Φ) (fun _ => rfl) (hΦC r hr βC)

theorem exists_isSphereGenerating_of_two_le {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X]
    (hM : IsEuclideanNeighborhoodRetract M) (hX : IsEuclideanNeighborhoodRetract X)
    (φ : C(M, X)) {q : ℕ} (hq : 2 ≤ q) (h : IsConnectedBelowMap q φ)
    (hinj : ∀ x, Injective (FundamentalGroup.map φ x)) :
    ∃ (n : ℕ) (α : Fin n → SphereDatum φ q), IsSphereGenerating φ α := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have small {Y : Type _} [TopologicalSpace Y] (hY : IsEuclideanNeighborhoodRetract Y) :
      Small.{0} Y := by
    obtain ⟨N, V, -, i, r, hr⟩ := hY
    refine small_of_injective (f := fun y => (i y).1) fun a b h => ?_
    have h' : i a = i b := Subtype.ext h
    rw [← hr a, ← hr b, h']
  have : Small.{0} M := small hM
  have : Small.{0} X := by
    obtain ⟨N, V, -, i, r, hr⟩ := hX
    refine small_of_injective (f := fun y => (i y).1) fun a b h => ?_
    have h' : i a = i b := Subtype.ext h
    rw [← hr a, ← hr b, h']
  let eM : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph.{0} M).symm
  let eX : Shrink.{0} X ≃ₜ X := (Shrink.homeomorph.{0} X).symm
  let fM : C(Shrink.{0} M, M) := ⟨eM, eM.continuous⟩
  let fX : C(Shrink.{0} X, X) := ⟨eX, eX.continuous⟩
  let gX : C(X, Shrink.{0} X) := ⟨eX.symm, eX.symm.continuous⟩
  have : CompactSpace (Shrink.{0} M) := eM.symm.compactSpace
  have : T2Space (Shrink.{0} M) := eM.symm.t2Space
  have : CompactSpace (Shrink.{0} X) := eX.symm.compactSpace
  have : T2Space (Shrink.{0} X) := eX.symm.t2Space
  let φ₀ : C(Shrink.{0} M, Shrink.{0} X) := gX.comp (φ.comp fM)
  have hφ₀ : IsConnectedMap (n + 1) φ₀ :=
    isConnectedMap_comp (isConnectedMap_comp (isConnectedMap_homeomorph eM (n + 1))
      (fun r hr α => h r (by omega) α)) (isConnectedMap_homeomorph eX.symm (n + 1))
  have hinj₀ (x : Shrink.{0} M) : Injective (FundamentalGroup.map φ₀ x) := by
    rw [injective_fundamentalGroup_map_iff]
    intro γ γ' e
    have e₁ : ((γ.map fM.continuous).map φ.continuous).Homotopic
        ((γ'.map fM.continuous).map φ.continuous) := by
      have e' : (fX.comp (γ.map φ₀.continuous).toContinuousMap).HomotopicRel
          (fX.comp (γ'.map φ₀.continuous).toContinuousMap) {0, 1} :=
        ContinuousMap.HomotopicRel.comp_continuousMap e fX
      have c (δ : Path x x) : fX.comp (δ.map φ₀.continuous).toContinuousMap =
          ((δ.map fM.continuous).map φ.continuous).toContinuousMap :=
        ContinuousMap.ext fun t => eX.apply_symm_apply _
      rwa [c, c] at e'
    have e₂ := (injective_fundamentalGroup_map_iff φ (eM x)).1 (hinj (eM x)) _ _ e₁
    let gM : C(M, Shrink.{0} M) := ⟨eM.symm, eM.symm.continuous⟩
    have e₃ : (gM.comp (γ.map fM.continuous).toContinuousMap).HomotopicRel
        (gM.comp (γ'.map fM.continuous).toContinuousMap) {0, 1} :=
      ContinuousMap.HomotopicRel.comp_continuousMap e₂ gM
    have c (δ : Path x x) : gM.comp (δ.map fM.continuous).toContinuousMap = δ.toContinuousMap :=
      ContinuousMap.ext fun t => eM.symm_apply_apply _
    rwa [c, c] at e₃
  obtain ⟨N, α, hα⟩ := exists_sphereGenerators_of_isConnectedMap.{u}
    (hM.of_homeomorph eM.symm) (hX.of_homeomorph eX.symm) φ₀ n hφ₀ hinj₀
  refine ⟨N, fun j =>
    { sphere := fM.comp (α j).sphere
      disc := fX.comp (α j).disc
      disc_sphere := fun z =>
        (congrArg eX ((α j).disc_sphere z)).trans (eX.apply_symm_apply _) },
    fun Z _ i Φ e hi ht => ?_⟩
  have e₀ : (gX.comp Φ).comp (i.comp fM) = φ₀ :=
    ContinuousMap.ext fun x => congrArg eX.symm (DFunLike.congr_fun e (eM x))
  have hi₀ : IsConnectedMap (n + 1) (i.comp fM) :=
    isConnectedMap_comp (isConnectedMap_homeomorph eM (n + 1)) fun r hr β => hi r (by omega) β
  have pushes (j : Fin N) : ((α j).push (i.comp fM) (gX.comp Φ) e₀).IsTrivial := by
    obtain ⟨k, hk, E⟩ := ht j
    refine ⟨k, hk, ?_⟩
    have E' := ContinuousMap.HomotopicRel.comp_continuousMap E gX
    have c : gX.comp (fX.comp (α j).disc) = (α j).disc :=
      ContinuousMap.ext fun x => eX.symm_apply_apply _
    change (gX.comp (Φ.comp k)).HomotopicRel (α j).disc (range sphereToBall)
    exact c ▸ E'
  have hΦ₀ := hα Z (i.comp fM) (gX.comp Φ) e₀ hi₀ pushes
  have c : Φ = fX.comp (gX.comp Φ) := ContinuousMap.ext fun z => (eX.apply_symm_apply _).symm
  rw [c]
  exact isConnectedMap_comp hΦ₀ (isConnectedMap_homeomorph eX (n + 2))

end Novikov.WallSurgery.Normal
