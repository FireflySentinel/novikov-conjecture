module

public import Novikov.WallSurgery.Normal.BelowMiddle.Trace
public import Novikov.WallSurgery.Normal.BelowMiddle.Gluing
public import Novikov.WallSurgery.Normal.BelowMiddle.Embed
public import Novikov.WallSurgery.Normal.ImmersionClass
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Normal.Extend
public import Novikov.WallSurgery.Realization.Reverse

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery HandleSphere)

theorem IsConnectedBelowMap.comp {N : Type u} {Z : Type v} {X : Type w} [TopologicalSpace N]
    [TopologicalSpace Z] [TopologicalSpace X] {j : C(N, Z)} {Φ : C(Z, X)} {q : ℕ}
    (hj : IsConnectedBelowMap q j) (hΦ : IsConnectedBelowMap q Φ) :
    IsConnectedBelowMap q (Φ.comp j) := fun r hr α =>
  isConnectedMap_comp (q := r) (fun s hs => hj s (by omega)) (fun s hs => hΦ s (by omega))
    r le_rfl α

theorem isConnectedBelowMap_id {Z : Type u} [TopologicalSpace Z] (q : ℕ) :
    IsConnectedBelowMap q (ContinuousMap.id Z) := fun r _ α =>
  isConnectedMap_homeomorph (Homeomorph.refl Z) r r le_rfl α

theorem isConnectedMap_id {Z : Type u} [TopologicalSpace Z] (q : ℕ) :
    IsConnectedMap q (ContinuousMap.id Z) :=
  isConnectedMap_homeomorph (Homeomorph.refl Z) q

theorem SphereDatum.IsTrivial.push_post {M : Type u} {Z : Type v} {Z' : Type w} {X : Type*}
    [TopologicalSpace M] [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace X]
    {φ : C(M, X)} {q : ℕ} {α : SphereDatum φ q} {i : C(M, Z)} {Φ : C(Z, X)} {h : Φ.comp i = φ}
    (t : (α.push i Φ h).IsTrivial) (e : C(Z, Z')) (Φ' : C(Z', X)) (he : Φ'.comp e = Φ)
    (h' : Φ'.comp (e.comp i) = φ) : (α.push (e.comp i) Φ' h').IsTrivial := by
  obtain ⟨g, hg, H⟩ := t
  refine ⟨e.comp g, fun z => congrArg e (hg z), ?_⟩
  have e' : Φ'.comp (e.comp g) = Φ.comp g := by
    rw [← ContinuousMap.comp_assoc, he]
  rw [e']
  exact H

theorem SphereDatum.Homotopic.push_post {N : Type u} {Z : Type v} {X : Type w}
    [TopologicalSpace N] [TopologicalSpace Z] [TopologicalSpace X] {φ : C(N, X)} {q : ℕ}
    {α β : SphereDatum φ q} (t : α.Homotopic β) (e : C(N, Z)) (Φ : C(Z, X)) (h : Φ.comp e = φ) :
    (α.push e Φ h).Homotopic (β.push e Φ h) := by
  obtain ⟨S, D, h₀, h₁, h₂, h₃, h₄⟩ := t
  exact ⟨e.comp S, D, fun z => congrArg e (h₀ z), fun z => congrArg e (h₁ z), h₂, h₃,
    fun s z => (h₄ s z).trans (DFunLike.congr_fun h (S (s, z))).symm⟩

theorem SphereDatum.homotopic_push_of_homotopy {N : Type u} {Z : Type v} {X : Type w}
    [TopologicalSpace N] [TopologicalSpace Z] [TopologicalSpace X] {φ : C(N, X)} {q : ℕ}
    (α : SphereDatum φ q) {i₀ i₁ : C(N, Z)} (H : i₀.Homotopy i₁) (Φ : C(Z, X))
    (h₀ : Φ.comp i₀ = φ) (h₁ : Φ.comp i₁ = φ) (hH : ∀ t x, Φ (H (t, x)) = φ x) :
    (α.push i₀ Φ h₀).Homotopic (α.push i₁ Φ h₁) := by
  refine ⟨H.toContinuousMap.comp ((ContinuousMap.id I).prodMap α.sphere),
    α.disc.comp ContinuousMap.snd, fun z => H.apply_zero _, fun z => H.apply_one _,
    fun _ => rfl, fun _ => rfl, fun t z => ?_⟩
  exact (α.disc_sphere z).trans (hH t (α.sphere z)).symm

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}

structure KillingState (P : NormalMap.{u} ξ (k + 1)) (q : ℕ) {n : ℕ}
    (α : Fin n → SphereDatum P.map q) (S : Finset (Fin n)) where
  result : NormalMap.{u} ξ (k + 1)
  bordant : result = P ∨ NormalBordant P result
  space : Type u
  [topology : TopologicalSpace space]
  incl : C(P.manifold, space)
  side : C(result.manifold, space)
  map : C(space, X)
  map_incl : map.comp incl = P.map
  map_side : map.comp side = result.map
  incl_connected : IsConnectedBelowMap q incl
  side_connected : IsConnectedMap q side
  killed : ∀ m ∈ S, ((α m).push incl map map_incl).IsTrivial

theorem KillingState.nonempty_insert {P : NormalMap.{u} ξ (k + 1)} {q : ℕ} (hq : 2 * q ≤ k + 1)
    {n : ℕ} {α : Fin n → SphereDatum P.map q} {S : Finset (Fin n)} (st : KillingState P q α S)
    (m : Fin n) : Nonempty (KillingState P q α (insert m S)) := by
  obtain ⟨Q, hQ, Z, i, j, Φ, hi, hj, ci, cj, killed⟩ := st
  obtain ⟨γ', hγ'⟩ := exists_homotopic_push cj ((α m).push i Φ hi)
  let γ : SphereDatum Q.map q :=
    ⟨γ'.sphere, γ'.disc, fun z => (γ'.disc_sphere z).trans (DFunLike.congr_fun hj _)⟩
  have hγ : (γ.push j Φ hj).Homotopic ((α m).push i Φ hi) := hγ'
  obtain ⟨mm, h⟩ : ∃ mm, q + mm = k + 1 := ⟨k + 1 - q, by omega⟩
  have hm : 1 ≤ mm := by omega
  obtain ⟨f, hf, hclass⟩ := exists_immersionClass Q h hm γ
  obtain ⟨T, hT⟩ := exists_surgeryTube_regularHomotopic_of_two_mul_le h hq f hf.1
  have hTc : InImmersionClass Q.framing γ T.toFun :=
    (hclass T.toFun).2 ⟨T.isSmoothOpenEmbedding.isLocalDiffeomorph, Or.inl hT⟩
  obtain ⟨Q', B, s, c, τ, G, β, hγβ, hβs, hβd⟩ := canSurger_of_inImmersionClass Q γ T hTc
  have hQQ' : NormalBordant Q Q' := ⟨B, c, ⟨G⟩⟩
  have hPQ' : NormalBordant P Q' := by
    rcases hQ with rfl | hQ
    · exact hQQ'
    · exact hQ.trans hQQ'
  obtain ⟨D, _, a, b, H, hdesc, ha, hb⟩ := exists_doubleMappingCylinder j (lowerMap c)
  have hlow : G.map.comp (lowerMap c) = Q.map := ContinuousMap.ext G.map_lower
  obtain ⟨Φ', hΦa, hΦb, hΦH⟩ := hdesc Φ G.map (hj.trans hlow.symm)
  have hai : Φ'.comp (a.comp i) = P.map := by
    rw [← ContinuousMap.comp_assoc, hΦa, hi]
  have hup : Φ'.comp (b.comp (upperMap c)) = Q'.map := by
    rw [← ContinuousMap.comp_assoc, hΦb]
    exact ContinuousMap.ext G.map_upper
  have cup : IsConnectedMap q (upperMap c) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact fun r hr β => τ.isConnectedMap_upper r (by omega) β
    · exact fun r hr β => τ.isConnectedMap_upper r (by omega) β
  have hcore : (β.push (lowerMap c) G.map hlow).IsTrivial := by
    refine ⟨⟨τ.coreDisc, τ.continuous_coreDisc⟩, fun z => ?_, ?_⟩
    · change τ.coreDisc (sphereToBall z) = c.lower (β.sphere z)
      have h1 : ‖(sphereToBall z).1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      have h2 : ¬‖(sphereToBall z).1‖ ≤ 1 / 2 := by rw [h1]; norm_num
      have key : ∀ (w : HandleSphere q) (t : unitInterval) (hw) (hw0), w = z → t = 0 →
          τ.handle.old ⟨(T.toFun (w, 0), t), hw⟩ = τ.handle.old ⟨(T.toFun (z, 0), 0), hw0⟩ := by
        intro w t hw hw0 e₁ e₂
        subst e₁ e₂
        rfl
      rw [SurgeryTrace.coreDisc, dite_eq_right h2, hβs,
        τ.lower_eq (T.toFun (z, 0)) (τ.mem_complement _ _ (by norm_num))]
      refine key _ _ _ _ (Subtype.ext ?_) (Subtype.ext ?_)
      · change ‖(sphereToBall z).1‖⁻¹ • (sphereToBall z).1 = z.1
        rw [h1, inv_one, one_smul]
        rfl
      · change 5 / 6 * (2 - 2 * ‖(sphereToBall z).1‖) = 0
        rw [h1]
        norm_num
    · have e : G.map.comp ⟨τ.coreDisc, τ.continuous_coreDisc⟩ = β.disc :=
        ContinuousMap.ext fun x => (hβd x).symm
      rw [e]
      exact ContinuousMap.HomotopicRel.refl _
  have hb' : Φ'.comp (b.comp (lowerMap c)) = Q.map := by
    rw [← ContinuousMap.comp_assoc, hΦb, hlow]
  have haj : Φ'.comp (a.comp j) = Q.map := by
    rw [← ContinuousMap.comp_assoc, hΦa, hj]
  have key : ((α m).push (a.comp i) Φ' hai).IsTrivial := by
    have h1 : (γ.push (b.comp (lowerMap c)) Φ' hb').IsTrivial :=
      (hcore.of_homotopic (hγβ.push_post (lowerMap c) G.map hlow).symm).push_post b Φ' hΦb hb'
    have h2 : (γ.push (b.comp (lowerMap c)) Φ' hb').Homotopic (γ.push (a.comp j) Φ' haj) :=
      (γ.homotopic_push_of_homotopy H Φ' haj hb' fun t x =>
        (hΦH t x).trans (DFunLike.congr_fun hj x)).symm
    have h3 : (γ.push (a.comp j) Φ' haj).Homotopic ((α m).push (a.comp i) Φ' hai) :=
      hγ.push_post a Φ' hΦa
    exact h1.of_homotopic (h2.trans h3)
  refine ⟨⟨Q', Or.inr hPQ', D, a.comp i, b.comp (upperMap c), Φ', hai, hup,
    ci.comp (ha q τ.isConnectedBelowMap_lower), isConnectedMap_comp cup (hb q cj),
    fun m' hm' => ?_⟩⟩
  rcases Finset.mem_insert.1 hm' with rfl | hm'
  · exact key
  · exact (killed m' hm').push_post a Φ' hΦa hai

theorem nonempty_killingState {P : NormalMap.{u} ξ (k + 1)} {q : ℕ} (hq : 2 * q ≤ k + 1)
    {n : ℕ} (α : Fin n → SphereDatum P.map q) (S : Finset (Fin n)) :
    Nonempty (KillingState P q α S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨⟨P, Or.inl rfl, P.manifold, ContinuousMap.id _, ContinuousMap.id _, P.map, rfl, rfl,
      isConnectedBelowMap_id q, isConnectedMap_id q, fun m hm => absurd hm (Finset.notMem_empty m)⟩⟩
  | insert m S _ ih =>
    obtain ⟨st⟩ := ih
    exact st.nonempty_insert hq m

theorem normalBordant_self_of_isEmpty (P : NormalMap.{u} ξ (k + 1)) [IsEmpty P.manifold] :
    NormalBordant P P := by
  have _ : ChartedSpace (Fin k → ℝ) PEmpty.{u + 1} := ChartedSpace.empty _ _
  let B : CompactManifold.{u} (closedModel k) := { carrier := PEmpty.{u + 1} }
  have hB : IsEmpty B := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have hC : IsEmpty (cylinder P.manifold) :=
    inferInstanceAs (IsEmpty (P.manifold × unitInterval))
  have emb : ∀ {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {M N : Type u}
      [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
      (I₁ : ModelWithCorners ℝ E H) (I₂ : ModelWithCorners ℝ E' H') (f : M → N) [IsEmpty M],
      Manifold.IsSmoothEmbedding I₁ I₂ ∞ f := by
    intro E H E' H' _ _ _ _ _ _ M N _ _ _ _ I₁ I₂ f _
    exact ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => isEmptyElim x,
      ⟨IsInducing.of_subsingleton f, fun x => isEmptyElim x⟩⟩
  let bd : BoundaryParametrization B P.manifold :=
    { toFun := fun b => isEmptyElim b
      isSmoothEmbedding := emb _ _ _
      range_eq := Subsingleton.elim _ _ }
  let c : RelativeCobordism P.manifold P.manifold B :=
    { boundary₀ := bd
      boundary₁ := bd
      total := cylinder P.manifold
      lower := fun x => isEmptyElim x
      upper := fun x => isEmptyElim x
      side := fun p => isEmptyElim p.1
      lower_isSmoothEmbedding := emb _ _ _
      upper_isSmoothEmbedding := emb _ _ _
      side_isSmoothEmbedding := emb _ _ _
      disjoint_lower_upper := disjoint_left.2 fun x => isEmptyElim x
      side_zero := fun b => isEmptyElim b
      side_one := fun b => isEmptyElim b
      eq_zero_of_side_mem_lower := fun p => isEmptyElim p.1
      eq_one_of_side_mem_upper := fun p => isEmptyElim p.1
      boundary_total := Subsingleton.elim _ _
      isCorner_side_zero := fun b => isEmptyElim b
      isCorner_side_one := fun b => isEmptyElim b }
  have hT : IsEmpty c.total := hC
  have framing_eq : ∀ {s : ℕ} (F F' : StableFraming (manifoldModel (k + 1))
      (ξ.pullback P.map) s), F = F' := by
    intro s F F'
    obtain ⟨f, _, _, _⟩ := F
    obtain ⟨f', _, _, _⟩ := F'
    have : f = f' := funext fun x => isEmptyElim x
    subst this
    rfl
  have hom : ∀ {s : ℕ} (F F' : StableFraming (manifoldModel (k + 1)) (ξ.pullback P.map) s),
      F.Homotopic F' := by
    intro s F F'
    refine ⟨fun _ => F, rfl, framing_eq F F', ?_⟩
    have : IsEmpty (unitInterval × TangentBundle (manifoldModel (k + 1)) P.manifold ×
        (Fin (ξ.pullback P.map).amb → ℝ) × (Fin s → ℝ)) :=
      ⟨fun p => (inferInstance : IsEmpty P.manifold).false p.2.1.proj⟩
    exact continuous_of_discreteTopology
  let ψ : C(c.total, X) := ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩
  let G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) P.stab :=
    { toFun := fun x => isEmptyElim x
      continuous := by
        have : IsEmpty (TangentBundle (cobordismModel (k + 1)) c.total) :=
          ⟨fun p => hT.false p.proj⟩
        exact continuous_of_discreteTopology
      apply_proj := fun x => isEmptyElim x
      bijOn := fun x => isEmptyElim x }
  have restrict : ∀ (f : P.manifold → c.total)
      (ν : (x : P.manifold) → TangentSpace (cobordismModel (k + 1)) (f x)),
      ∃ F : StableFraming (manifoldModel (k + 1)) (ξ.pullback P.map) (P.stab + 1),
        IsBoundaryRestriction G f ν F ∧ P.framing.StablyHomotopic F := by
    intro f ν
    exact ⟨P.framing.stabilize 1, fun x => isEmptyElim x, 1, 0, rfl, hom _ _⟩
  have inward : ∀ (f : P.manifold → c.total)
      (ν : (x : P.manifold) → TangentSpace (cobordismModel (k + 1)) (f x)),
      IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) f ν := fun f ν =>
    ⟨continuous_of_discreteTopology, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  exact ⟨B, c, ⟨{
    map := ψ
    map_lower := fun x => isEmptyElim x
    map_upper := fun x => isEmptyElim x
    map_side := fun b => isEmptyElim b
    stab := P.stab
    framing := G
    inward := fun x => isEmptyElim x
    isInwardNormal_inward := inward _ _
    restrict_lower := restrict _ _
    inward' := fun x => isEmptyElim x
    isInwardNormal_inward' := inward _ _
    restrict_upper := restrict _ _ }⟩⟩

theorem NormalBordant.self (P : NormalMap.{u} ξ (k + 1)) : NormalBordant P P := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · have : IsEmpty P.manifold := ⟨fun a => h.false (P.map a)⟩
    exact normalBordant_self_of_isEmpty P
  · let α : SphereDatum P.map 0 :=
      ⟨⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩, ContinuousMap.const _ x,
        fun z => isEmptyElim z⟩
    obtain ⟨f, hf, -⟩ := exists_immersionClass P (q := 0) (m := k + 1) (Nat.zero_add _)
      (by omega) α
    obtain ⟨T, hT⟩ := exists_surgeryTube_regularHomotopic_of_two_mul_le (q := 0) (m := k + 1)
      (Nat.zero_add _) (by omega) f hf.1
    obtain ⟨_, _, hclass⟩ := exists_immersionClass P (q := 0) (m := k + 1) (Nat.zero_add _)
      (by omega) α
    have hTf : T.toFun = f := funext fun a => isEmptyElim a.1
    obtain ⟨Q, B, s, c, τ, G, -⟩ := canSurger_of_inImmersionClass P α T (hTf ▸ hf)
    have h : NormalBordant P Q := ⟨B, c, ⟨G⟩⟩
    exact h.trans h.symm

theorem exists_normalBordant_of_killing (P : NormalMap.{u} ξ (k + 1)) {q : ℕ}
    (hq : 2 * q ≤ k + 1) {n : ℕ} (α : Fin n → SphereDatum P.map q) :
    ∃ Q : NormalMap.{u} ξ (k + 1), NormalBordant P Q ∧
      ∃ (Z : Type u) (_ : TopologicalSpace Z) (i : C(P.manifold, Z)) (j : C(Q.manifold, Z))
        (Φ : C(Z, X)) (h : Φ.comp i = P.map), Φ.comp j = Q.map ∧ IsConnectedBelowMap q i ∧
        IsConnectedMap q j ∧ ∀ m, ((α m).push i Φ h).IsTrivial := by
  obtain ⟨⟨Q, hQ, Z, i, j, Φ, hi, hj, ci, cj, killed⟩⟩ :=
    nonempty_killingState hq α Finset.univ
  refine ⟨Q, ?_, Z, inferInstance, i, j, Φ, hi, hj, ci, cj,
    fun m => killed m (Finset.mem_univ m)⟩
  rcases hQ with rfl | hQ
  · exact NormalBordant.self _
  · exact hQ

end Novikov.WallSurgery.Normal
