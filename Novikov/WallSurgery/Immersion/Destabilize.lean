module

public import Novikov.WallSurgery.Immersion.Statements
public import Novikov.WallSurgery.Immersion.Gauss

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Bundle Novikov.WallSurgery.Smale Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

theorem deformable_sphere_empty {d k r : ℕ} (h : d + k < r) :
    Deformable (Sphere (d + 1)) ∅ k r := by
  have h0 : ∀ z : Disk 0, ‖(z : 𝔼 0)‖ ≠ 1 := fun z => by
    rw [Subsingleton.elim (z : 𝔼 0) 0, norm_zero]
    exact zero_ne_one
  have : Unique (Disk 0) :=
    { default := ⟨0, mem_closedBall_self zero_le_one⟩
      uniq := fun z => Subtype.ext (Subsingleton.elim _ _) }
  have hpt : Deformable (Disk 0) ∅ k r :=
    Deformable.of_homeomorph (Homeomorph.refl _) (fun z => iff_of_false (h0 z) (notMem_empty z))
      (deformable_disk (d := 0) (by omega))
  have hcell : Deformable (Disk d × Disk 0) {w | ‖(w.1 : 𝔼 d)‖ = 1 ∨ w.2 ∈ (∅ : Set (Disk 0))}
      k r :=
    Deformable.of_homeomorph (Homeomorph.prodUnique (Disk d) (Disk 0)).symm
      (fun z => ⟨fun hz => Or.inl hz, fun hz => hz.elim id fun h => h.elim⟩) (deformable_disk h)
  exact Deformable.of_homeomorph (Homeomorph.prodUnique (Sphere (d + 1)) (Disk 0))
    (fun _ => Iff.rfl) (deformable_sphere hpt hcell)

theorem deformable_sphere_ends {d k r : ℕ} (h₁ : 1 + k < r) (h₂ : d + 1 + k < r) :
    Deformable (Sphere (d + 1) × I) {w | w.2 = 0 ∨ w.2 = 1} k r := by
  have h0 : ∀ z : Disk 0, ‖(z : 𝔼 0)‖ ≠ 1 := fun z => by
    rw [Subsingleton.elim (z : 𝔼 0) 0, norm_zero]
    exact zero_ne_one
  have : Unique (Disk 0) :=
    { default := ⟨0, mem_closedBall_self zero_le_one⟩
      uniq := fun z => Subtype.ext (Subsingleton.elim _ _) }
  have hpt : Deformable I {t | t = 0 ∨ t = 1} k r :=
    Deformable.of_homeomorph (Homeomorph.uniqueProd (Disk 0) I)
      (fun w => ⟨fun hw => hw.elim (fun h => (h0 _ h).elim) id, Or.inr⟩)
      (deformable_diskProd (d := 0) (by omega))
  exact deformable_sphere (B := {t : I | t = 0 ∨ t = 1}) hpt (deformable_diskProd h₂)

theorem deformable_handleSphere {q k r : ℕ} (h : q - 1 + k < r) :
    Deformable (Sphere q) ∅ k r := by
  cases q with
  | zero =>
    have : IsEmpty (Sphere 0) := ⟨fun z => Sphere.ne_zero z (Subsingleton.elim _ _)⟩
    exact deformable_of_isEmpty _
  | succ d => exact deformable_sphere_empty (by omega)

theorem deformable_handleSphere_ends {q k r : ℕ} (h₁ : 1 + k < r) (h₂ : q + k < r) :
    Deformable (Sphere q × I) {w | w.2 = 0 ∨ w.2 = 1} k r := by
  cases q with
  | zero =>
    have : IsEmpty (Sphere 0) := ⟨fun z => Sphere.ne_zero z (Subsingleton.elim _ _)⟩
    exact deformable_of_isEmpty _
  | succ d => exact deformable_sphere_ends h₁ h₂

theorem exists_ambient_transport {X : Type*} [TopologicalSpace X] [CompactSpace X] {k N : ℕ}
    (P : X → 𝔼 N →L[ℝ] 𝔼 N) {A : X × I → 𝔼 k →L[ℝ] 𝔼 N} (hAc : Continuous A)
    (hAi : ∀ w, Injective (A w)) (hAm : ∀ x t v, P x (A (x, t) v) = A (x, t) v) :
    ∃ U : X × I → 𝔼 N →L[ℝ] 𝔼 N, Continuous U ∧ (∀ w, Injective (U w)) ∧
      (∀ x t v, U (x, t) (A (x, 0) v) = A (x, t) v) ∧
      (∀ x t v, P x v = v → P x (U (x, t) v) = U (x, t) v) ∧
      (∀ x v, U (x, 0) v = v) ∧ (∀ x, (∀ t, A (x, t) = A (x, 0)) → ∀ t v, U (x, t) v = v) ∧
      ∀ (ν : 𝔼 N →ₗ[ℝ] ℝ) x, (∀ t v, ν (A (x, t) v) = 0) → ∀ t v, ν (U (x, t) v) = ν v := by
  set R : X × I × I → 𝔼 N →L[ℝ] 𝔼 N := fun w => transvect (A (w.1, w.2.1)) (A (w.1, w.2.2))
    with hR
  have hRc : Continuous R := continuous_transvect
    (hAc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (hAc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    (fun _ => hAi _) (fun _ => hAi _)
  have hself : ∀ x s, R (x, s, s) = ContinuousLinearMap.id ℝ (𝔼 N) := fun x s =>
    transvect_self (hAi _)
  have hRapply : ∀ x s t v, R (x, s, t) v =
      A (x, t) (pseudoInverse (A (x, s)) v) +
        ((v - A (x, s) (pseudoInverse (A (x, s)) v)) -
          A (x, t) (pseudoInverse (A (x, t))
            (v - A (x, s) (pseudoInverse (A (x, s)) v)))) := fun _ _ _ _ => rfl
  have hRA : ∀ x s t v, R (x, s, t) (A (x, s) v) = A (x, t) v := fun x s t v =>
    DFunLike.congr_fun (transvect_comp (hAi (x, s))) v
  obtain ⟨U, hUc, hU, hU0, hUconst⟩ := exists_stepTransport (W := 𝔼 N) (id : X → X)
    continuous_id R hRc
    (fun x s F => Injective F ∧ (∀ v, F (A (x, 0) v) = A (x, s) v) ∧
      (∀ v, P x v = v → P x (F v) = F v) ∧
      ∀ ν : 𝔼 N →ₗ[ℝ] ℝ, (∀ t v, ν (A (x, t) v) = 0) → ∀ v, ν (F v) = ν v) (by
      have hU : IsOpen {w : X × I × I | Injective (R w)} :=
        ContinuousLinearMap.isOpen_injective.preimage hRc
      obtain ⟨δ, hδ, h⟩ := exists_forall_dist_lt_mem hU fun x s => by
        rw [mem_ofPred_eq, hself]
        exact injective_id
      refine ⟨δ, hδ, fun x s t F hst hF => ⟨?_, fun v => ?_, fun v hv => ?_, fun ν hν v => ?_⟩⟩
      · exact (h x s t hst).comp hF.1
      · change R (x, s, t) (F (A (x, 0) v)) = _
        rw [hF.2.1, hRA]
      · change P x (R (x, s, t) (F v)) = R (x, s, t) (F v)
        have hv' := hF.2.2.1 v hv
        rw [hRapply, map_add, map_sub, map_sub, hAm, hAm, hAm, hv']
      · change ν (R (x, s, t) (F v)) = ν v
        rw [hRapply, map_add, map_sub, map_sub, hν, hν, hν, zero_add, sub_zero, sub_zero]
        exact hF.2.2.2 ν hν v)
    (fun x s F _ => by
      change R (x, s, s) ∘L F = F
      rw [hself]
      rfl)
    (fun _ => ContinuousLinearMap.id ℝ (𝔼 N)) continuous_const
    fun x => ⟨injective_id, fun _ => rfl, fun _ h => h, fun _ _ _ => rfl⟩
  refine ⟨U, hUc, fun w => (hU w.1 w.2).1, fun x t v => (hU x t).2.1 v,
    fun x t v h => (hU x t).2.2.1 v h, fun x v => by rw [hU0]; rfl, fun x h t v => ?_,
    fun ν x hν t v => (hU x t).2.2.2 ν hν v⟩
  rw [hUconst x (fun s u => by
    change R (x, s, u) ∘L _ = _
    have : R (x, s, u) = ContinuousLinearMap.id ℝ (𝔼 N) := by
      have h1 : A (x, u) = A (x, s) := (h u).trans (h s).symm
      rw [hR]
      dsimp only
      rw [h1]
      exact transvect_self (hAi _)
    rw [this]
    rfl) t]
  rfl

namespace GaussMap

variable {n L : ℕ} {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ (Fin n → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I' 1 M] {K : Set M}
  (G : GaussMap I' K L) (k : ℕ)

def embed (x : M) : (Fin n → ℝ) × (Fin k → ℝ) →ₗ[ℝ] 𝔼 (L + k) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm.toLinearEquiv.toLinearMap ∘ₗ
    (G.lin x).prodMap (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv.toLinearMap

theorem embed_apply (x : M) (z : (Fin n → ℝ) × (Fin k → ℝ)) :
    G.embed k x z = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm
      (G.lin x z.1, (EuclideanSpace.equiv (Fin k) ℝ).symm z.2) := rfl

def coLin (x : M) : 𝔼 L →ₗ[ℝ] Fin n → ℝ := by
  classical
  exact if h : ∃ g : 𝔼 L →ₗ[ℝ] Fin n → ℝ, g ∘ₗ G.lin x = LinearMap.id then h.choose else 0

theorem coLin_lin {x : M} (hx : x ∈ K) (v : Fin n → ℝ) : G.coLin x (G.lin x v) = v := by
  have h : ∃ g : 𝔼 L →ₗ[ℝ] Fin n → ℝ, g ∘ₗ G.lin x = LinearMap.id :=
    (G.lin x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (G.injective x hx))
  rw [coLin, dite_eq_left h]
  exact LinearMap.congr_fun h.choose_spec v

def unembed (x : M) : 𝔼 (L + k) →ₗ[ℝ] (Fin n → ℝ) × (Fin k → ℝ) :=
  (G.coLin x).prodMap (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.toLinearMap ∘ₗ
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).toLinearEquiv.toLinearMap

theorem unembed_apply (x : M) (u : 𝔼 (L + k)) :
    G.unembed k x u = (G.coLin x (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1,
      EuclideanSpace.equiv (Fin k) ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).2) := rfl

theorem unembed_embed {x : M} (hx : x ∈ K) (z : (Fin n → ℝ) × (Fin k → ℝ)) :
    G.unembed k x (G.embed k x z) = z := by
  rw [G.unembed_apply, G.embed_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (G.coLin_lin hx _) (ContinuousLinearEquiv.apply_symm_apply _ _)

theorem injective_embed {x : M} (hx : x ∈ K) : Injective (G.embed k x) :=
  LeftInverse.injective (g := G.unembed k x) (G.unembed_embed k hx)

def fibreProj (x : M) : 𝔼 (L + k) →L[ℝ] 𝔼 (L + k) :=
  ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm : _ →L[ℝ] _) ∘L
    ((LinearMap.range (G.lin x)).starProjection.prodMap (ContinuousLinearMap.id ℝ (𝔼 k))) ∘L
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)) : _ →L[ℝ] _)

theorem fibreProj_apply (x : M) (u : 𝔼 (L + k)) :
    G.fibreProj k x u = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm
      ((LinearMap.range (G.lin x)).starProjection (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1,
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).2) := rfl

theorem fibreProj_embed (x : M) (z : (Fin n → ℝ) × (Fin k → ℝ)) :
    G.fibreProj k x (G.embed k x z) = G.embed k x z := by
  rw [G.fibreProj_apply, G.embed_apply, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only
  rw [Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self (G.lin x) z.1)]

theorem embed_unembed {x : M} (hx : x ∈ K) {u : 𝔼 (L + k)} (hu : G.fibreProj k x u = u) :
    G.embed k x (G.unembed k x u) = u := by
  have h1 := congrArg (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)) hu
  rw [G.fibreProj_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  have h2 : (LinearMap.range (G.lin x)).starProjection
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1 =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1 := congrArg Prod.fst h1
  obtain ⟨v, hv⟩ := Submodule.starProjection_eq_self_iff.1 h2
  have h3 : G.embed k x (v, EuclideanSpace.equiv (Fin k) ℝ
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).2) = u := by
    rw [G.embed_apply]
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply, hv]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  rw [← h3, G.unembed_embed k hx]

theorem isProjField_fibreProj {X : Type*} [TopologicalSpace X] {f : X → M} (hf : Continuous f)
    (hfK : ∀ x, f x ∈ K) : IsProjField (fun x => G.fibreProj k (f x)) (n + k) := by
  refine ⟨?_, fun x u => ?_, fun x => ?_⟩
  · have h1 : Continuous fun x => (LinearMap.range (G.lin (f x))).starProjection := by
      refine G.continuous_starProjection hf hfK (j := ContinuousLinearMap.id ℝ (𝔼 n))
        injective_id _ fun x₀ x hx => ?_
      exact (G.range_frame hx).symm
    have h2 : Continuous fun x => (LinearMap.range (G.lin (f x))).starProjection.prodMap
        (ContinuousLinearMap.id ℝ (𝔼 k)) :=
      (ContinuousLinearMap.prodMapL ℝ (𝔼 L) (𝔼 L) (𝔼 k) (𝔼 k)).continuous.comp
        (h1.prodMk continuous_const)
    exact continuous_const.clm_comp (h2.clm_comp continuous_const)
  · simp only [G.fibreProj_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  · have h : LinearMap.range (G.fibreProj k (f x) : 𝔼 (L + k) →ₗ[ℝ] 𝔼 (L + k)) =
        LinearMap.range (G.embed k (f x)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        refine ⟨G.unembed k (f x) (G.fibreProj k (f x) u), G.embed_unembed k (hfK x) ?_⟩
        simp only [G.fibreProj_apply, ContinuousLinearEquiv.apply_symm_apply]
        rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, G.fibreProj_embed k (f x) z⟩
    rw [h, LinearMap.finrank_range_of_inj (G.injective_embed k (hfK x)), finrank_prod,
      finrank_fin_fun, finrank_fin_fun]

theorem continuous_embed {Z : Type*} [TopologicalSpace Z] {g : Z → M} {v : Z → Fin n → ℝ}
    {w : Z → Fin k → ℝ} (h : Continuous fun z => (⟨g z, v z⟩ : TangentBundle I' M))
    (hw : Continuous w) : Continuous fun z => G.embed k (g z) (v z, w z) := by
  refine (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm.continuous.comp
    (Continuous.prodMk ?_ ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp hw))
  exact G.continuous_lin.comp h

def transportPoint (U : 𝔼 (L + k) →L[ℝ] 𝔼 (L + k)) (q : TangentBundle I' M × (Fin k → ℝ)) :
    TangentBundle I' M × (Fin k → ℝ) :=
  (⟨q.1.proj, (G.unembed k q.1.proj (U (G.embed k q.1.proj (q.1.snd, q.2)))).1⟩,
    (G.unembed k q.1.proj (U (G.embed k q.1.proj (q.1.snd, q.2)))).2)

theorem transportPoint_of_id {U : 𝔼 (L + k) →L[ℝ] 𝔼 (L + k)} (hU : ∀ u, U u = u)
    {q : TangentBundle I' M × (Fin k → ℝ)} (hq : q.1.proj ∈ K) : G.transportPoint k U q = q := by
  obtain ⟨⟨y, v⟩, w⟩ := q
  have h : G.unembed k y (U (G.embed k y (v, w))) = (v, w) := by
    rw [hU]
    exact G.unembed_embed k hq _
  refine Prod.ext ?_ ?_
  · change (⟨y, (G.unembed k y (U (G.embed k y (v, w)))).1⟩ : TangentBundle I' M) = ⟨y, v⟩
    rw [h]
  · change (G.unembed k y (U (G.embed k y (v, w)))).2 = w
    rw [h]

theorem transportPoint_of_embed {U : 𝔼 (L + k) →L[ℝ] 𝔼 (L + k)} {y : M} (hy : y ∈ K)
    {v v' : Fin n → ℝ} {w w' : Fin k → ℝ} (h : U (G.embed k y (v, w)) = G.embed k y (v', w')) :
    G.transportPoint k U (⟨y, v⟩, w) = (⟨y, v'⟩, w') := by
  have h' : G.unembed k y (U (G.embed k y (v, w))) = (v', w') := by
    rw [h]
    exact G.unembed_embed k hy _
  refine Prod.ext ?_ ?_
  · change (⟨y, (G.unembed k y (U (G.embed k y (v, w)))).1⟩ : TangentBundle I' M) = ⟨y, v'⟩
    rw [h']
  · change (G.unembed k y (U (G.embed k y (v, w)))).2 = w'
    rw [h']

theorem continuous_transportPoint {Z : Type*} [TopologicalSpace Z]
    {U : Z → 𝔼 (L + k) →L[ℝ] 𝔼 (L + k)} {q : Z → TangentBundle I' M × (Fin k → ℝ)}
    (hU : Continuous U) (hq : Continuous q) (hqK : ∀ z, (q z).1.proj ∈ K)
    (hP : ∀ z u, G.fibreProj k (q z).1.proj u = u →
      G.fibreProj k (q z).1.proj (U z u) = U z u) :
    Continuous fun z => G.transportPoint k (U z) (q z) := by
  have h1 : Continuous fun z => G.embed k (q z).1.proj ((q z).1.snd, (q z).2) :=
    G.continuous_embed k (continuous_fst.comp hq) (continuous_snd.comp hq)
  have h2 : Continuous fun z => U z (G.embed k (q z).1.proj ((q z).1.snd, (q z).2)) :=
    hU.clm_apply h1
  have h3 : ∀ z, G.lin (q z).1.proj (G.unembed k (q z).1.proj
      (U z (G.embed k (q z).1.proj ((q z).1.snd, (q z).2)))).1 =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)
        (U z (G.embed k (q z).1.proj ((q z).1.snd, (q z).2)))).1 := by
    intro z
    have h := G.embed_unembed k (hqK z) (hP z _ (G.fibreProj_embed k _ ((q z).1.snd, (q z).2)))
    have h' := congrArg (fun u => (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k) u).1) h
    rw [G.embed_apply, ContinuousLinearEquiv.apply_symm_apply] at h'
    exact h'
  refine Continuous.prodMk ?_ ?_
  · refine G.continuous_totalSpace ((FiberBundle.continuous_proj _ _).comp
      (continuous_fst.comp hq)) hqK _ ?_
    refine (continuous_fst.comp ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L)
      (m := k)).continuous.comp h2)).congr fun z => (h3 z).symm
  · exact (EuclideanSpace.equiv (Fin k) ℝ).continuous.comp (continuous_snd.comp
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).continuous.comp h2))

theorem linear_transportPoint {E : Type*} [AddCommGroup E] [Module ℝ E] {y : M} (hy : y ∈ K)
    {U : 𝔼 (L + k) →L[ℝ] 𝔼 (L + k)} (hUi : Injective U)
    (hP : ∀ u, G.fibreProj k y u = u → G.fibreProj k y (U u) = U u)
    {F : E × (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin k → ℝ)} (hF : Injective F) :
    ∃ F' : E × (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin k → ℝ), Injective F' ∧
      (∀ z, G.embed k y (F' z) = U (G.embed k y (F z))) ∧
      ∀ z, G.transportPoint k U (⟨y, (F z).1⟩, (F z).2) = (⟨y, (F' z).1⟩, (F' z).2) := by
  set F' := G.unembed k y ∘ₗ (U : 𝔼 (L + k) →ₗ[ℝ] 𝔼 (L + k)) ∘ₗ G.embed k y ∘ₗ F with hF'
  have h : ∀ z, G.embed k y (F' z) = U (G.embed k y (F z)) := fun z =>
    G.embed_unembed k hy (hP _ (G.fibreProj_embed k y _))
  refine ⟨F', fun a b hab => ?_, h, fun z => G.transportPoint_of_embed k hy (h z).symm⟩
  have h1 := congrArg (G.embed k y) hab
  rw [h, h] at h1
  exact hF (G.injective_embed k hy (hUi h1))

end GaussMap

namespace BundleMonomorphism

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I₀ : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {V M : Type*} [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I₀ 1 V] [IsManifold J 1 M] {k l : ℕ}

theorem ext_toFun {Φ Ψ : BundleMonomorphism I₀ J V M k} (h : ∀ p, Φ.toFun p = Ψ.toFun p) :
    Φ = Ψ := by
  have hb : Φ.base = Ψ.base := by
    funext x
    obtain ⟨L, -, hL⟩ := Φ.linear x
    obtain ⟨L', -, hL'⟩ := Ψ.linear x
    have h1 := congrArg (fun q => q.1.proj) ((hL 0 0).symm.trans ((h _).trans (hL' 0 0)))
    exact h1
  have ht : Φ.toFun = Ψ.toFun := funext h
  obtain ⟨b, f, _, _⟩ := Φ
  obtain ⟨b', f', _, _⟩ := Ψ
  dsimp only at hb ht
  subst hb ht
  rfl

theorem homotopic_of_family {Φ Ψ : BundleMonomorphism I₀ J V M k}
    (Θ : I × (TangentBundle I₀ V × (Fin k → ℝ)) → TangentBundle J M × (Fin k → ℝ))
    (hΘ : Continuous Θ) (β : I → V → M)
    (hlin : ∀ t x, ∃ L : E × (Fin k → ℝ) →ₗ[ℝ] E' × (Fin k → ℝ), Injective L ∧
      ∀ (X : E) (w : Fin k → ℝ), Θ (t, (⟨x, X⟩, w)) = (⟨β t x, (L (X, w)).1⟩, (L (X, w)).2))
    (h0 : ∀ p, Θ (0, p) = Φ.toFun p) (h1 : ∀ p, Θ (1, p) = Ψ.toFun p) : Φ.Homotopic Ψ :=
  ⟨⟨fun t => ⟨β t, fun p => Θ (t, p), hΘ.comp (continuous_const.prodMk continuous_id), hlin t⟩,
    hΘ, ext_toFun h0, ext_toFun h1⟩⟩

theorem homotopic_refl (Φ : BundleMonomorphism I₀ J V M k) : Φ.Homotopic Φ :=
  ⟨⟨fun _ => Φ, Φ.continuous_toFun.comp continuous_snd, rfl, rfl⟩⟩

theorem homotopic_symm {Φ Ψ : BundleMonomorphism I₀ J V M k} (h : Φ.Homotopic Ψ) :
    Ψ.Homotopic Φ := by
  obtain ⟨K, hK, h0, h1⟩ := h.exists_family
  refine ⟨⟨fun t => K (unitInterval.symm t), hK.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩⟩
  · dsimp only
    rw [unitInterval.symm_zero, h1]
  · dsimp only
    rw [unitInterval.symm_one, h0]

theorem homotopic_trans {Φ Ψ Χ : BundleMonomorphism I₀ J V M k} (h : Φ.Homotopic Ψ)
    (h' : Ψ.Homotopic Χ) : Φ.Homotopic Χ := by
  obtain ⟨K, hK, h0, h1⟩ := h.exists_family
  obtain ⟨K', hK', h0', h1'⟩ := h'.exists_family
  set a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)) with ha
  set b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) with hb
  have hac : Continuous a := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hbc : Continuous b := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨⟨fun t => if (t : ℝ) ≤ 1 / 2 then K (a t) else K' (b t), ?_, ?_, ?_⟩⟩
  · have hc : Continuous fun w : I × (TangentBundle I₀ V × (Fin k → ℝ)) =>
        if (w.1 : ℝ) ≤ 1 / 2 then (K (a w.1)).toFun w.2 else (K' (b w.1)).toFun w.2 := by
      refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
        (hK.comp ((hac.comp continuous_fst).prodMk continuous_snd)).continuousOn
        (hK'.comp ((hbc.comp continuous_fst).prodMk continuous_snd)).continuousOn fun w hw => ?_
      have h2 : a w.1 = 1 := by
        simp only [ha, hw]
        norm_num
      have h3 : b w.1 = 0 := by
        simp only [hb, hw]
        norm_num
      rw [h2, h3, h1, h0']
    refine hc.congr fun w => ?_
    dsimp only
    split_ifs <;> rfl
  · have h2 : a 0 = 0 := by simp [ha]
    dsimp only
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), h2, h0]
  · have h2 : b 1 = 1 := by
      simp only [hb, Set.Icc.coe_one]
      norm_num
    dsimp only
    rw [ite_eq_right (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2), h2, h1']

theorem homotopic_stabilize {Φ Ψ : BundleMonomorphism I₀ J V M k} (h : Φ.Homotopic Ψ) (N : ℕ)
    (hN : k ≤ N) : (Φ.stabilize N hN).Homotopic (Ψ.stabilize N hN) := by
  obtain ⟨K, hK, h0, h1⟩ := h.exists_family
  refine ⟨⟨fun t => (K t).stabilize N hN, ?_, by dsimp only; rw [h0], by dsimp only; rw [h1]⟩⟩
  have hr : Continuous fun w : I × (TangentBundle I₀ V × (Fin N → ℝ)) =>
      (K w.1).toFun (w.2.1, fun i => w.2.2 (Fin.castLE hN i)) :=
    hK.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_pi fun i => (continuous_apply _).comp (continuous_snd.comp continuous_snd))))
  refine (continuous_fst.comp hr).prodMk (continuous_pi fun i => ?_)
  by_cases hi : (i : ℕ) < k
  · simp only [dite_eq_left hi]
    exact (continuous_apply _).comp (continuous_snd.comp hr)
  · simp only [dite_eq_right hi]
    exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)

theorem stabilize_self (Φ : BundleMonomorphism I₀ J V M k) : Φ.stabilize k le_rfl = Φ := by
  refine ext_toFun fun p => ?_
  refine Prod.ext rfl (funext fun i => ?_)
  change (if hi : (i : ℕ) < k then (Φ.toFun (p.1, fun i => p.2 (Fin.castLE le_rfl i))).2 ⟨i, hi⟩
    else p.2 i) = (Φ.toFun p).2 i
  rw [dite_eq_left i.isLt]
  rfl

theorem toFun_zero (Φ : BundleMonomorphism I₀ J V M k) (x : V) :
    Φ.toFun (⟨x, (0 : E)⟩, 0) = (⟨Φ.base x, (0 : E')⟩, 0) := by
  obtain ⟨L, -, hL⟩ := Φ.linear x
  rw [hL, show ((0 : E), (0 : Fin k → ℝ)) = 0 from rfl, map_zero]
  rfl

theorem stabilize_zero_apply (Φ : BundleMonomorphism I₀ J V M 0) (N : ℕ) (hN : 0 ≤ N)
    (p : TangentBundle I₀ V × (Fin N → ℝ)) :
    (Φ.stabilize N hN).toFun p = ((Φ.toFun (p.1, fun i => i.elim0)).1, p.2) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change (Φ.toFun (p.1, fun i => p.2 (Fin.castLE hN i))).1 = _
    rw [show (fun i => p.2 (Fin.castLE hN i)) = fun i : Fin 0 => i.elim0 from
      funext fun i => i.elim0]
  · rfl

theorem exists_unstable_of_standard (Θ : BundleMonomorphism I₀ J V M k)
    (hΘ : ∀ (x : V) (w : Fin k → ℝ), Θ.toFun (⟨x, (0 : E)⟩, w) = (⟨Θ.base x, (0 : E')⟩, w)) :
    ∃ Ψ : BundleMonomorphism I₀ J V M 0,
      (∀ p e, Ψ.toFun (p, e) = ((Θ.toFun (p, 0)).1, e)) ∧
        (Ψ.stabilize k (Nat.zero_le k)).Homotopic Θ := by
  have hsplit : ∀ x, ∃ (a : E →ₗ[ℝ] E') (c : E →ₗ[ℝ] Fin k → ℝ), Injective a ∧
      ∀ X w, Θ.toFun (⟨x, X⟩, w) = (⟨Θ.base x, a X⟩, c X + w) := by
    intro x
    obtain ⟨L, hL, hΦ⟩ := Θ.linear x
    have hw : ∀ w, L (0, w) = (0, w) := by
      intro w
      have h1 := (hΦ 0 w).symm.trans (hΘ x w)
      have h2 : (L (0, w)).1 = 0 := by
        have := congrArg (fun q : TangentBundle J M × (Fin k → ℝ) => q.1) h1
        exact eq_of_heq (Bundle.TotalSpace.mk.inj this).2
      have h3 : (L (0, w)).2 = w :=
        congrArg (fun q : TangentBundle J M × (Fin k → ℝ) => q.2) h1
      exact Prod.ext h2 h3
    set a : E →ₗ[ℝ] E' := LinearMap.fst ℝ _ _ ∘ₗ L ∘ₗ LinearMap.inl ℝ _ _
    set c : E →ₗ[ℝ] Fin k → ℝ := LinearMap.snd ℝ _ _ ∘ₗ L ∘ₗ LinearMap.inl ℝ _ _
    have hsum : ∀ X w, L (X, w) = (a X, c X + w) := by
      intro X w
      have h1 : ((X, w) : E × (Fin k → ℝ)) = (X, 0) + (0, w) := by simp
      rw [h1, map_add, hw]
      exact Prod.ext (by simp [a]) (by simp [c])
    refine ⟨a, c, (injective_iff_map_eq_zero _).2 fun X hX => ?_, fun X w => ?_⟩
    · have h1 : L (X, -c X) = 0 := by
        rw [hsum, hX, add_neg_cancel]
        rfl
      exact congrArg Prod.fst ((map_eq_zero_iff L hL).1 h1)
    · exact (hΦ X w).trans (congrArg (fun z : E' × (Fin k → ℝ) =>
        ((⟨Θ.base x, z.1⟩ : TangentBundle J M), z.2)) (hsum X w))
  have hΘc : Continuous fun p : TangentBundle I₀ V => Θ.toFun (p, 0) :=
    Θ.continuous_toFun.comp (continuous_id.prodMk continuous_const)
  let Ψ : BundleMonomorphism I₀ J V M 0 :=
    { base := Θ.base
      toFun := fun p => ((Θ.toFun (p.1, 0)).1, p.2)
      continuous_toFun := (continuous_fst.comp (hΘc.comp continuous_fst)).prodMk continuous_snd
      linear := fun x => by
        obtain ⟨a, c, ha, h⟩ := hsplit x
        refine ⟨a.prodMap LinearMap.id, Prod.map_injective.2 ⟨ha, injective_id⟩, fun X w => ?_⟩
        refine Prod.ext ?_ rfl
        change (Θ.toFun (⟨x, X⟩, 0)).1 = _
        exact congrArg Prod.fst (h X 0) }
  refine ⟨Ψ, fun _ _ => rfl, ?_⟩
  refine homotopic_of_family
    (fun w => ((Θ.toFun w.2).1, (w.1 : ℝ) • (Θ.toFun (w.2.1, 0)).2 + w.2.2)) ?_
    (fun _ => Θ.base) (fun t x => ?_) (fun p => ?_) (fun p => ?_)
  · have h1 : Continuous fun w : I × (TangentBundle I₀ V × (Fin k → ℝ)) => Θ.toFun w.2 :=
      Θ.continuous_toFun.comp continuous_snd
    have h2 : Continuous fun w : I × (TangentBundle I₀ V × (Fin k → ℝ)) => Θ.toFun (w.2.1, 0) :=
      hΘc.comp (continuous_fst.comp continuous_snd)
    exact (continuous_fst.comp h1).prodMk (((continuous_subtype_val.comp continuous_fst).smul
      (continuous_snd.comp h2)).add (continuous_snd.comp continuous_snd))
  · obtain ⟨a, c, ha, h⟩ := hsplit x
    refine ⟨(a ∘ₗ LinearMap.fst ℝ _ _).prod
      ((t : ℝ) • (c ∘ₗ LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _), ?_, fun X w => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have h1 : a z.1 = 0 := congrArg Prod.fst hz
      have h2 : (t : ℝ) • c z.1 + z.2 = 0 := congrArg Prod.snd hz
      have h3 : z.1 = 0 := (map_eq_zero_iff a ha).1 h1
      rw [h3, map_zero, smul_zero, zero_add] at h2
      exact Prod.ext h3 h2
    · have e2 : (Θ.toFun (⟨x, X⟩, 0)).2 = c X :=
        (congrArg Prod.snd (h X 0)).trans (add_zero _)
      change ((Θ.toFun (⟨x, X⟩, w)).1, (t : ℝ) • (Θ.toFun (⟨x, X⟩, 0)).2 + w) = _
      refine Prod.ext (congrArg (fun z : TangentBundle J M × (Fin k → ℝ) => z.1) (h X w) :) ?_
      change (t : ℝ) • (Θ.toFun (⟨x, X⟩, 0)).2 + w = (t : ℝ) • c X + w
      rw [e2]
  · change ((Θ.toFun p).1, ((0 : I) : ℝ) • (Θ.toFun (p.1, 0)).2 + p.2) = _
    rw [Set.Icc.coe_zero, zero_smul, zero_add, stabilize_zero_apply]
    refine Prod.ext ?_ rfl
    obtain ⟨a, c, -, h⟩ := hsplit p.1.proj
    obtain ⟨⟨x, X⟩, w⟩ := p
    change (Θ.toFun (⟨x, X⟩, w)).1 = (Θ.toFun (⟨x, X⟩, 0)).1
    exact (congrArg Prod.fst (h X w)).trans (congrArg Prod.fst (h X 0)).symm
  · change ((Θ.toFun p).1, ((1 : I) : ℝ) • (Θ.toFun (p.1, 0)).2 + p.2) = Θ.toFun p
    obtain ⟨a, c, -, h⟩ := hsplit p.1.proj
    obtain ⟨⟨x, X⟩, w⟩ := p
    have e2 : (Θ.toFun (⟨x, X⟩, 0)).2 = c X := (congrArg Prod.snd (h X 0)).trans (add_zero _)
    refine Prod.ext rfl ?_
    change ((1 : I) : ℝ) • (Θ.toFun (⟨x, X⟩, 0)).2 + w = (Θ.toFun (⟨x, X⟩, w)).2
    rw [e2, Set.Icc.coe_one, one_smul]
    exact (congrArg Prod.snd (h X w)).symm

end BundleMonomorphism

section Tube

variable {n q m : ℕ}

def tubeShrink (w : I × TangentBundle (tubeModel q m)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) :
    TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨(w.2.proj.1, (1 - (w.1 : ℝ)) • w.2.proj.2), w.2.snd⟩

theorem continuous_tubeShrink : Continuous (tubeShrink (q := q) (m := m)) := by
  set E := equivTangentBundleProd (𝓡 (q - 1)) (HandleSphere q) (𝓡 (m + 1))
    (EuclideanSpace ℝ (Fin (m + 1)))
  have hE : Continuous E := (contMDiff_equivTangentBundleProd (n := 0)).continuous
  have hE' : Continuous E.symm := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  set T := tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))
  have h2 : Continuous fun w : I × TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) => T (E w.2).2 :=
    T.continuous.comp (continuous_snd.comp (hE.comp continuous_snd))
  have h3 : Continuous fun w : I × TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
      T.symm ⟨(1 - (w.1 : ℝ)) • (T (E w.2).2).1, (T (E w.2).2).2⟩ :=
    T.symm.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_fst.comp h2)).prodMk (continuous_snd.comp h2))
  exact hE'.comp ((continuous_fst.comp (hE.comp continuous_snd)).prodMk h3)

theorem tubeShrink_zero (p : TangentBundle (tubeModel q m)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) : tubeShrink (0, p) = p := by
  obtain ⟨⟨s, v⟩, X⟩ := p
  change (⟨(s, (1 - ((0 : I) : ℝ)) • v), X⟩ : TangentBundle (tubeModel q m)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) = ⟨(s, v), X⟩
  rw [Set.Icc.coe_zero, sub_zero, one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold (closedModel n) ∞ M] {k : ℕ}

def tubeRetract (Φ : BundleMonomorphism (tubeModel q m) (closedModel n)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M k) :
    BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M k where
  base x := Φ.base (x.1, 0)
  toFun w := Φ.toFun (tubeShrink (1, w.1), w.2)
  continuous_toFun := Φ.continuous_toFun.comp ((continuous_tubeShrink.comp
    (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  linear x := by
    obtain ⟨L, hL, h⟩ := Φ.linear (x.1, 0)
    refine ⟨L, hL, fun X w => ?_⟩
    have h1 : tubeShrink (1, ⟨x, X⟩) = ⟨(x.1, 0), X⟩ := by
      change (⟨(x.1, (1 - ((1 : I) : ℝ)) • x.2), X⟩ : TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) = ⟨(x.1, 0), X⟩
      rw [Set.Icc.coe_one, sub_self, zero_smul]
    change Φ.toFun (tubeShrink (1, ⟨x, X⟩), w) = _
    rw [h1]
    exact h X w

theorem homotopic_tubeRetract (Φ : BundleMonomorphism (tubeModel q m) (closedModel n)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M k) : Φ.Homotopic (tubeRetract Φ) := by
  refine BundleMonomorphism.homotopic_of_family
    (fun w => Φ.toFun (tubeShrink (w.1, w.2.1), w.2.2))
    (Φ.continuous_toFun.comp ((continuous_tubeShrink.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
    (fun t x => Φ.base (x.1, (1 - (t : ℝ)) • x.2)) (fun t x => ?_) (fun p => ?_) (fun _ => rfl)
  · obtain ⟨L, hL, h⟩ := Φ.linear (x.1, (1 - (t : ℝ)) • x.2)
    exact ⟨L, hL, fun X w => h X w⟩
  · change Φ.toFun (tubeShrink (0, p.1), p.2) = Φ.toFun p
    rw [tubeShrink_zero]

theorem continuous_tubeZero : Continuous fun s : HandleSphere q =>
    (⟨(s, 0), 0⟩ : TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) :=
  (Bundle.Trivialization.continuous_zeroSection ℝ).comp
    (continuous_id.prodMk continuous_const)

variable [T2Space M]

theorem exists_unstable_tube (hqm : q + m = n) (hm : 0 < m)
    (Φ : BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M k) :
    ∃ Ψ : BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0, Ψ.StablyHomotopic Φ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  have : CompactSpace (HandleSphere q) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  set b : HandleSphere q → M := fun s => Φ.base (s, 0) with hb
  set z : HandleSphere q → TangentBundle (tubeModel q m)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) := fun s => ⟨(s, 0), 0⟩ with hz
  have hzc : Continuous z := continuous_tubeZero
  choose F hF hFe using fun s : HandleSphere q => Φ.linear (s, 0)
  have hFz : ∀ s w, Φ.toFun (z s, w) = (⟨b s, (F s (0, w)).1⟩, (F s (0, w)).2) := fun s w =>
    hFe s 0 w
  have hΦc : ∀ w : Fin k → ℝ, Continuous fun s => Φ.toFun (z s, w) := fun w =>
    Φ.continuous_toFun.comp (hzc.prodMk continuous_const)
  have hbc : Continuous b := by
    refine ((FiberBundle.continuous_proj _ _).comp (continuous_fst.comp (hΦc 0))).congr fun s => ?_
    change (Φ.toFun (z s, 0)).1.proj = b s
    rw [hFz]
  have hG : ∃ L, Nonempty (GaussMap (closedModel n) (range b) L) :=
    nonempty_gaussMap (isCompact_range hbc)
  obtain ⟨L, ⟨G⟩⟩ := hG
  have hbK : ∀ s, b s ∈ range b := fun s => mem_range_self s
  set ι : 𝔼 k →ₗ[ℝ] (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
    (Fin k → ℝ) := LinearMap.inr ℝ _ _ ∘ₗ
      (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.toLinearMap with hι
  set A : HandleSphere q → 𝔼 k →L[ℝ] 𝔼 (L + k) := fun s =>
    LinearMap.toContinuousLinearMap (G.embed k (b s) ∘ₗ F s ∘ₗ ι) with hA
  set S : HandleSphere q → 𝔼 k →L[ℝ] 𝔼 (L + k) := fun _ =>
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.inr ℝ _ _) with hS
  have hSe : ∀ s w, S s w = G.embed k (b s) (0, EuclideanSpace.equiv (Fin k) ℝ w) := by
    intro s w
    rw [G.embed_apply, map_zero, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hPA : IsProjField (fun s => G.fibreProj k (b s)) (n + k) :=
    G.isProjField_fibreProj k hbc hbK
  have hAs : IsSubframe (fun s => G.fibreProj k (b s)) A := by
    refine ⟨?_, fun s => ?_, fun s w => G.fibreProj_embed k (b s) _⟩
    · refine continuous_clm_apply.2 fun w => ?_
      refine (G.continuous_embed k (g := b)
        (v := fun s => (F s (ι w)).1) (w := fun s => (F s (ι w)).2) ?_ ?_).congr fun s => rfl
      · refine (continuous_fst.comp (hΦc (EuclideanSpace.equiv (Fin k) ℝ w))).congr fun s => ?_
        change (Φ.toFun (z s, _)).1 = _
        rw [hFz]
        rfl
      · refine (continuous_snd.comp (hΦc (EuclideanSpace.equiv (Fin k) ℝ w))).congr fun s => ?_
        change (Φ.toFun (z s, _)).2 = _
        rw [hFz]
        rfl
    · refine (G.injective_embed k (hbK s)).comp ((hF s).comp ?_)
      exact Prod.mk_right_injective (0 : EuclideanSpace ℝ (Fin (q - 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) |>.comp (EuclideanSpace.equiv (Fin k) ℝ).injective
  have hSs : IsSubframe (fun s => G.fibreProj k (b s)) S := by
    refine ⟨continuous_const, fun s v w h => ?_, fun s w => ?_⟩
    · rw [hSe s, hSe s] at h
      exact (EuclideanSpace.equiv (Fin k) ℝ).injective
        (congrArg Prod.snd (G.injective_embed k (hbK s) h))
    · rw [hSe]
      exact G.fibreProj_embed k (b s) _
  obtain ⟨Hd, hHc, hHi, hHm, hH0, hH1, -⟩ := (deformable_handleSphere
    (show q - 1 + k < n + k by omega) (L + k) _ A S hPA hAs hSs (eqOn_empty _ _)).exists_family
  obtain ⟨U, hUc, hUi, hUA, hUP, hU0, -, -⟩ := exists_ambient_transport
    (fun s => G.fibreProj k (b s)) hHc (fun w => hHi w.1 w.2) hHm
  set Θ₀ := tubeRetract Φ with hΘ₀
  have hproj : ∀ (p : TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) (w : Fin k → ℝ),
      (Θ₀.toFun (p, w)).1.proj = b p.proj.1 := by
    intro p w
    obtain ⟨x, X⟩ := p
    obtain ⟨F', -, h⟩ := Θ₀.linear x
    exact congrArg (fun z : TangentBundle (closedModel n) M × (Fin k → ℝ) => z.1.proj) (h X w :)
  set Λ : I × (TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin k → ℝ)) → TangentBundle (closedModel n) M × (Fin k → ℝ) := fun w =>
    G.transportPoint k (U (w.2.1.proj.1, w.1)) (Θ₀.toFun w.2) with hΛ
  have hΛc : Continuous Λ := by
    refine G.continuous_transportPoint k (hUc.comp ?_) (Θ₀.continuous_toFun.comp continuous_snd)
      (fun w => ?_) (fun w u hu => ?_)
    · exact (continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp
        (continuous_fst.comp continuous_snd))).prodMk continuous_fst
    · change (Θ₀.toFun (w.2.1, w.2.2)).1.proj ∈ range b
      rw [hproj]
      exact hbK _
    · change G.fibreProj k (Θ₀.toFun (w.2.1, w.2.2)).1.proj u = u at hu
      change G.fibreProj k (Θ₀.toFun (w.2.1, w.2.2)).1.proj (U _ u) = U _ u
      rw [hproj] at hu ⊢
      exact hUP _ _ _ hu
  have hΛlin : ∀ t (x : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))),
      ∃ F' : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin k → ℝ) →ₗ[ℝ]
        (Fin n → ℝ) × (Fin k → ℝ), Injective F' ∧
        (∀ z, G.embed k (b x.1) (F' z) = U (x.1, t) (G.embed k (b x.1) (F x.1 z))) ∧
        ∀ X w, Λ (t, (⟨x, X⟩, w)) = (⟨b x.1, (F' (X, w)).1⟩, (F' (X, w)).2) := by
    intro t x
    obtain ⟨F', hF', he, h⟩ := G.linear_transportPoint k (hbK x.1) (hUi (x.1, t))
      (hUP x.1 t) (hF x.1)
    refine ⟨F', hF', he, fun X w => ?_⟩
    have h1 : Θ₀.toFun (⟨x, X⟩, w) = (⟨b x.1, (F x.1 (X, w)).1⟩, (F x.1 (X, w)).2) := by
      have h2 : tubeShrink (1, ⟨x, X⟩) = ⟨(x.1, 0), X⟩ := by
        change (⟨(x.1, (1 - ((1 : I) : ℝ)) • x.2), X⟩ : TangentBundle (tubeModel q m)
          (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) = ⟨(x.1, 0), X⟩
        rw [Set.Icc.coe_one, sub_self, zero_smul]
      change Φ.toFun (tubeShrink (1, ⟨x, X⟩), w) = _
      rw [h2]
      exact hFe x.1 X w
    change G.transportPoint k (U (x.1, t)) (Θ₀.toFun (⟨x, X⟩, w)) = _
    rw [h1]
    exact h (X, w)
  let Θ₁ : BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M k :=
    { base := fun x => b x.1
      toFun := fun p => Λ (1, p)
      continuous_toFun := hΛc.comp (continuous_const.prodMk continuous_id)
      linear := fun x => by
        obtain ⟨F', hF', -, h⟩ := hΛlin 1 x
        exact ⟨F', hF', h⟩ }
  have hstd : ∀ (x : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (w : Fin k → ℝ),
      Θ₁.toFun (⟨x, (0 : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))⟩, w) =
        (⟨Θ₁.base x, (0 : Fin n → ℝ)⟩, w) := by
    intro x w
    obtain ⟨F', -, he, h⟩ := hΛlin 1 x
    change Λ (1, (⟨x, 0⟩, w)) = _
    rw [h]
    have h1 : F' (0, w) = (0, w) := by
      refine G.injective_embed k (hbK x.1) ?_
      rw [he]
      set w' : 𝔼 k := (EuclideanSpace.equiv (Fin k) ℝ).symm w with hw'
      have hw : EuclideanSpace.equiv (Fin k) ℝ w' = w :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      have h2 : G.embed k (b x.1) (F x.1 (0, w)) = Hd (x.1, 0) w' := by
        rw [hH0]
        change _ = G.embed k (b x.1) (F x.1 (ι w'))
        rw [show ι w' = (0, w) from Prod.ext rfl hw]
      rw [h2, hUA, hH1, hSe, hw]
    exact congrArg (fun z : (Fin n → ℝ) × (Fin k → ℝ) =>
      ((⟨b x.1, z.1⟩ : TangentBundle (closedModel n) M), z.2)) h1
  obtain ⟨Ψ, -, hΨ⟩ := BundleMonomorphism.exists_unstable_of_standard Θ₁ hstd
  have h01 : Θ₀.Homotopic Θ₁ := by
    refine BundleMonomorphism.homotopic_of_family Λ hΛc (fun _ x => b x.1) (fun t x => ?_)
      (fun p => ?_) (fun _ => rfl)
    · obtain ⟨F', hF', -, h⟩ := hΛlin t x
      exact ⟨F', hF', h⟩
    · change G.transportPoint k (U (p.1.proj.1, 0)) (Θ₀.toFun p) = Θ₀.toFun p
      refine G.transportPoint_of_id k (hU0 _) ?_
      change (Θ₀.toFun (p.1, p.2)).1.proj ∈ range b
      rw [hproj]
      exact hbK _
  refine ⟨Ψ, ⟨⟨k, Nat.zero_le k, le_rfl, ?_⟩⟩⟩
  rw [BundleMonomorphism.stabilize_self]
  exact BundleMonomorphism.homotopic_trans hΨ (BundleMonomorphism.homotopic_symm
    (BundleMonomorphism.homotopic_trans (homotopic_tubeRetract Φ) h01))

theorem homotopic_of_stablyHomotopic_tube (hqm : q + m = n) (hm : 0 < m)
    (Φ Ψ : BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0) (h : Φ.StablyHomotopic Ψ) :
    Φ.Homotopic Ψ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  have : CompactSpace (HandleSphere q) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have : IsEmpty (HandleSphere q) :=
      ⟨fun s => Sphere.ne_zero s (by
        subst hq
        exact Subsingleton.elim _ _)⟩
    have : Φ = Ψ := BundleMonomorphism.ext_toFun fun p => isEmptyElim p.1.proj.1
    rw [this]
    exact BundleMonomorphism.homotopic_refl _
  obtain ⟨N, hk, hl, hN⟩ := h.exists_stabilization
  obtain ⟨Kf, hKc, hK0, hK1⟩ := hN.exists_family
  set b : HandleSphere q × I → M := fun s => (Kf s.2).base (s.1, 0) with hb
  set z : HandleSphere q → TangentBundle (tubeModel q m)
    (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) := fun s => ⟨(s, 0), 0⟩ with hz
  have hzc : Continuous z := continuous_tubeZero
  choose F hF hFe using fun s : HandleSphere q × I => (Kf s.2).linear (s.1, 0)
  have hFz : ∀ s w, (Kf s.2).toFun (z s.1, w) = (⟨b s, (F s (0, w)).1⟩, (F s (0, w)).2) :=
    fun s w => hFe s 0 w
  have hΦc : ∀ w : Fin N → ℝ, Continuous fun s : HandleSphere q × I =>
      (Kf s.2).toFun (z s.1, w) := fun w =>
    hKc.comp (continuous_snd.prodMk ((hzc.comp continuous_fst).prodMk continuous_const))
  have hbc : Continuous b := by
    refine ((FiberBundle.continuous_proj _ _).comp (continuous_fst.comp (hΦc 0))).congr fun s => ?_
    change ((Kf s.2).toFun (z s.1, 0)).1.proj = b s
    rw [hFz]
  have hG : ∃ L, Nonempty (GaussMap (closedModel n) (range b) L) :=
    nonempty_gaussMap (isCompact_range hbc)
  obtain ⟨L, ⟨G⟩⟩ := hG
  have hbK : ∀ s, b s ∈ range b := fun s => mem_range_self s
  set ι : 𝔼 N →ₗ[ℝ] (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
    (Fin N → ℝ) := LinearMap.inr ℝ _ _ ∘ₗ
      (EuclideanSpace.equiv (Fin N) ℝ).toLinearEquiv.toLinearMap with hι
  set A : HandleSphere q × I → 𝔼 N →L[ℝ] 𝔼 (L + N) := fun s =>
    LinearMap.toContinuousLinearMap (G.embed N (b s) ∘ₗ F s ∘ₗ ι) with hA
  set S : HandleSphere q × I → 𝔼 N →L[ℝ] 𝔼 (L + N) := fun _ =>
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := N)).symm.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.inr ℝ _ _) with hS
  have hSe : ∀ s w, S s w = G.embed N (b s) (0, EuclideanSpace.equiv (Fin N) ℝ w) := by
    intro s w
    rw [G.embed_apply, map_zero, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hPA : IsProjField (fun s => G.fibreProj N (b s)) (n + N) :=
    G.isProjField_fibreProj N hbc hbK
  have hAs : IsSubframe (fun s => G.fibreProj N (b s)) A := by
    refine ⟨?_, fun s => ?_, fun s w => G.fibreProj_embed N (b s) _⟩
    · refine continuous_clm_apply.2 fun w => ?_
      refine (G.continuous_embed N (g := b)
        (v := fun s => (F s (ι w)).1) (w := fun s => (F s (ι w)).2) ?_ ?_).congr fun s => rfl
      · refine (continuous_fst.comp (hΦc (EuclideanSpace.equiv (Fin N) ℝ w))).congr fun s => ?_
        change ((Kf s.2).toFun (z s.1, _)).1 = _
        rw [hFz]
        rfl
      · refine (continuous_snd.comp (hΦc (EuclideanSpace.equiv (Fin N) ℝ w))).congr fun s => ?_
        change ((Kf s.2).toFun (z s.1, _)).2 = _
        rw [hFz]
        rfl
    · refine (G.injective_embed N (hbK s)).comp ((hF s).comp ?_)
      exact Prod.mk_right_injective (0 : EuclideanSpace ℝ (Fin (q - 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) |>.comp (EuclideanSpace.equiv (Fin N) ℝ).injective
  have hSs : IsSubframe (fun s => G.fibreProj N (b s)) S := by
    refine ⟨continuous_const, fun s v w h => ?_, fun s w => ?_⟩
    · rw [hSe s, hSe s] at h
      exact (EuclideanSpace.equiv (Fin N) ℝ).injective
        (congrArg Prod.snd (G.injective_embed N (hbK s) h))
    · rw [hSe]
      exact G.fibreProj_embed N (b s) _
  have hends : EqOn A S {w | w.2 = 0 ∨ w.2 = 1} := by
    rintro ⟨s, t⟩ ht
    have key : ∀ (Χ : BundleMonomorphism (tubeModel q m) (closedModel n)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0) (hΧ : 0 ≤ N),
        Kf t = Χ.stabilize N hΧ → A (s, t) = S (s, t) := by
      intro Χ hΧ hKt
      refine ContinuousLinearMap.ext fun w => ?_
      set w' := EuclideanSpace.equiv (Fin N) ℝ w with hw'
      have h1 := hFz (s, t) w'
      rw [show (Kf (s, t).2).toFun (z (s, t).1, w') =
        (Χ.stabilize N hΧ).toFun (z s, w') from by rw [← hKt],
        BundleMonomorphism.stabilize_zero_apply] at h1
      have h2 := Χ.toFun_zero (s, 0)
      rw [show ((0 : Fin 0 → ℝ)) = fun i => i.elim0 from funext fun i => i.elim0] at h2
      change ((Χ.toFun (⟨(s, 0), 0⟩, fun i => i.elim0)).1, w') = _ at h1
      have h1' := (congrArg (fun q : TangentBundle (closedModel n) M × (Fin 0 → ℝ) =>
        (q.1, w')) h2).symm.trans h1
      have h3 : (F (s, t) (0, w')).1 = 0 := by
        have := (congrArg (fun q : TangentBundle (closedModel n) M × (Fin N → ℝ) => q.1) h1').symm
        exact eq_of_heq (Bundle.TotalSpace.mk.inj this).2
      have h4 : F (s, t) (0, w') = (0, w') := Prod.ext h3
        (congrArg (fun q : TangentBundle (closedModel n) M × (Fin N → ℝ) => q.2) h1').symm
      rw [hSe]
      change G.embed N (b (s, t)) (F (s, t) (ι w)) = _
      rw [show ι w = (0, w') from rfl, h4]
    rcases ht with ht | ht
    · change t = 0 at ht
      exact key Φ hk (by rw [ht, hK0])
    · change t = 1 at ht
      exact key Ψ hl (by rw [ht, hK1])
  have hr₂ : q + N < n + N := by omega
  obtain ⟨Hd, hHc, hHi, hHm, hH0, hH1, hHr⟩ := (deformable_handleSphere_ends
    (show 1 + N < n + N by omega) hr₂ (L + N) _ A S hPA hAs hSs hends).exists_family
  obtain ⟨U, hUc, hUi, hUA, hUP, -, hUid, -⟩ := exists_ambient_transport
    (fun s => G.fibreProj N (b s)) hHc (fun w => hHi w.1 w.2) hHm
  set Θ₀ : I × (TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin N → ℝ)) → TangentBundle (closedModel n) M × (Fin N → ℝ) :=
    fun w => (tubeRetract (Kf w.1)).toFun w.2 with hΘ₀
  have hΘ₀c : Continuous Θ₀ :=
    hKc.comp (continuous_fst.prodMk ((continuous_tubeShrink.comp (continuous_const.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
  have hΘ₀e : ∀ t (x : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) X w,
      Θ₀ (t, (⟨x, X⟩, w)) = (⟨b (x.1, t), (F (x.1, t) (X, w)).1⟩, (F (x.1, t) (X, w)).2) := by
    intro t x X w
    have h2 : tubeShrink (1, ⟨x, X⟩) = ⟨(x.1, 0), X⟩ := by
      change (⟨(x.1, (1 - ((1 : I) : ℝ)) • x.2), X⟩ : TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) = ⟨(x.1, 0), X⟩
      rw [Set.Icc.coe_one, sub_self, zero_smul]
    change (Kf t).toFun (tubeShrink (1, ⟨x, X⟩), w) = _
    rw [h2]
    exact hFe (x.1, t) X w
  have hproj : ∀ t (p : TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) (w : Fin N → ℝ),
      (Θ₀ (t, (p, w))).1.proj = b (p.proj.1, t) := by
    intro t p w
    obtain ⟨x, X⟩ := p
    exact congrArg (fun z : TangentBundle (closedModel n) M × (Fin N → ℝ) => z.1.proj)
      (hΘ₀e t x X w :)
  set Λ : I × (TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin N → ℝ)) → TangentBundle (closedModel n) M × (Fin N → ℝ) := fun w =>
    G.transportPoint N (U ((w.2.1.proj.1, w.1), 1)) (Θ₀ w) with hΛ
  have hΛc : Continuous Λ := by
    refine G.continuous_transportPoint N (hUc.comp ?_) hΘ₀c (fun w => ?_) (fun w u hu => ?_)
    · exact (((continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp
        (continuous_fst.comp continuous_snd))).prodMk continuous_fst).prodMk continuous_const)
    · change (Θ₀ (w.1, (w.2.1, w.2.2))).1.proj ∈ range b
      rw [hproj]
      exact hbK _
    · change G.fibreProj N (Θ₀ (w.1, (w.2.1, w.2.2))).1.proj u = u at hu
      change G.fibreProj N (Θ₀ (w.1, (w.2.1, w.2.2))).1.proj (U _ u) = U _ u
      rw [hproj] at hu ⊢
      exact hUP _ _ _ hu
  have hΛstd : ∀ t (x : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))),
      ∃ F' : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ) →ₗ[ℝ]
        (Fin n → ℝ) × (Fin N → ℝ), Injective F' ∧ (∀ w, F' (0, w) = (0, w)) ∧
        ∀ X w, Λ (t, (⟨x, X⟩, w)) = (⟨b (x.1, t), (F' (X, w)).1⟩, (F' (X, w)).2) := by
    intro t x
    obtain ⟨F', hF', he, h⟩ := G.linear_transportPoint N (hbK (x.1, t)) (hUi ((x.1, t), 1))
      (hUP (x.1, t) 1) (hF (x.1, t))
    refine ⟨F', hF', fun w => ?_, fun X w => ?_⟩
    · refine G.injective_embed N (hbK (x.1, t)) ?_
      rw [he]
      set w' : 𝔼 N := (EuclideanSpace.equiv (Fin N) ℝ).symm w with hw'
      have hw : EuclideanSpace.equiv (Fin N) ℝ w' = w :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      have h2 : G.embed N (b (x.1, t)) (F (x.1, t) (0, w)) = Hd ((x.1, t), 0) w' := by
        rw [hH0]
        change _ = G.embed N (b (x.1, t)) (F (x.1, t) (ι w'))
        rw [show ι w' = (0, w) from Prod.ext rfl hw]
      rw [h2, hUA, hH1, hSe, hw]
    · change G.transportPoint N (U ((x.1, t), 1)) (Θ₀ (t, (⟨x, X⟩, w))) = _
      rw [hΘ₀e]
      exact h (X, w)
  have hΛends : ∀ t : I, t = 0 ∨ t = 1 → ∀ p, Λ (t, p) = Θ₀ (t, p) := by
    intro t ht p
    refine G.transportPoint_of_id N (fun u => ?_) ?_
    · refine hUid (p.1.proj.1, t) (fun s => ?_) 1 u
      rw [hHr (p.1.proj.1, t) ht, hHr (p.1.proj.1, t) ht]
    · change (Θ₀ (t, (p.1, p.2))).1.proj ∈ range b
      rw [hproj]
      exact hbK _
  have hres : (tubeRetract Φ).Homotopic (tubeRetract Ψ) := by
    have hA : ∀ (t : I) x, ∃ a : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))
        →ₗ[ℝ] Fin n → ℝ, Injective a ∧
        ∀ X, (Λ (t, (⟨x, X⟩, 0))).1 = ⟨b (x.1, t), a X⟩ := by
      intro t x
      obtain ⟨F', hF', hstd, h⟩ := hΛstd t x
      set a := LinearMap.fst ℝ _ _ ∘ₗ F' ∘ₗ LinearMap.inl ℝ _ _ with ha
      refine ⟨a, (injective_iff_map_eq_zero _).2 fun X hX => ?_, fun X => by rw [h]; rfl⟩
      set c := (F' (X, 0)).2 with hc
      have h1 : F' (X, 0) = F' (0, c) := by
        rw [hstd]
        exact Prod.ext hX rfl
      exact congrArg Prod.fst (hF' h1)
    have hzero : ∀ (Χ : BundleMonomorphism (tubeModel q m) (closedModel n)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0) (hΧ : 0 ≤ N) (t : I),
        t = 0 ∨ t = 1 → Kf t = Χ.stabilize N hΧ → ∀ p e,
        ((Λ (t, (p, 0))).1, e) = (tubeRetract Χ).toFun (p, e) := by
      intro Χ hΧ t ht hKt p e
      rw [hΛends t ht]
      change (((Kf t).toFun (tubeShrink (1, p), 0)).1, e) = Χ.toFun (tubeShrink (1, p), e)
      rw [hKt, BundleMonomorphism.stabilize_zero_apply,
        show (fun i : Fin 0 => i.elim0) = e from funext fun i => i.elim0]
      exact Prod.ext rfl (funext fun i => i.elim0)
    refine BundleMonomorphism.homotopic_of_family
      (fun w => ((Λ (w.1, (w.2.1, 0))).1, w.2.2)) ?_ (fun t x => b (x.1, t)) (fun t x => ?_)
      (fun p => hzero Φ hk 0 (Or.inl rfl) hK0 p.1 p.2)
      (fun p => hzero Ψ hl 1 (Or.inr rfl) hK1 p.1 p.2)
    · exact (continuous_fst.comp (hΛc.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const)))).prodMk
        (continuous_snd.comp continuous_snd)
    · obtain ⟨a, ha, h⟩ := hA t x
      refine ⟨a.prodMap LinearMap.id, Prod.map_injective.2 ⟨ha, injective_id⟩, fun X w => ?_⟩
      exact congrArg (fun z : TangentBundle (closedModel n) M => (z, w)) (h X :)
  exact BundleMonomorphism.homotopic_trans (homotopic_tubeRetract Φ)
    (BundleMonomorphism.homotopic_trans hres
      (BundleMonomorphism.homotopic_symm (homotopic_tubeRetract Ψ)))

end Tube

end Novikov.WallSurgery
