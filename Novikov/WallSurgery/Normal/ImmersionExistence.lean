module

public import Novikov.WallSurgery.Normal.ImmersionFrame
public import Novikov.WallSurgery.Normal.Extend

@[expose] public section

noncomputable section

open Set Function Metric Topology Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s : ℕ}

theorem exists_discFrame {M : Type u} [TopologicalSpace M] {φ : C(M, X)} (β : SphereDatum φ q) :
    ∃ (e : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
        (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
      (p : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
        (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ))),
      ∀ x, IsFibreFrame (ξ.proj (β.disc x)) (e x) (p x) := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hmem : ∀ w : unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      (w.1 : ℝ) • (w.2 : EuclideanSpace ℝ (Fin q)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    intro w
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg w.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) w.1.2.2).trans
      (mem_closedBall_zero_iff.1 w.2.2)
  let K : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    ⟨fun w => ⟨(w.1 : ℝ) • (w.2 : EuclideanSpace ℝ (Fin q)), hmem w⟩,
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  exact exists_fibreFrame_contractible K ⟨0, mem_closedBall_self zero_le_one⟩
    (fun x => Subtype.ext (zero_smul ℝ _)) (fun x => Subtype.ext (one_smul ℝ _))
    (ξ.proj.comp β.disc) (fun x => ξ.idem _) fun x => ξ.finrank_range _

def extendCore {n r j : ℕ} (M : CoreMap n q m r s 0) : CoreMap n q m r s j :=
  let inp : ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin r → ℝ) ×
      (Fin s → ℝ) × (Fin j → ℝ)) →L[ℝ] (EuclideanSpace ℝ (Fin q) ×
        EuclideanSpace ℝ (Fin (m + 1))) × (Fin r → ℝ) × (Fin s → ℝ) × (Fin 0 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
          ContinuousLinearMap.snd ℝ _ _).prod 0))
  let y := M ∘L inp
  (ContinuousLinearMap.fst ℝ _ _ ∘L y).prod
    ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
      ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
          ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
        ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
            ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
          (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
            ContinuousLinearMap.snd ℝ _ _))))

theorem extendCore_apply {n r j : ℕ} (M : CoreMap n q m r s 0)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (η : Fin r → ℝ)
    (c₁ : Fin s → ℝ) (cj : Fin j → ℝ) :
    extendCore M (h, η, c₁, cj) = ((M (h, η, c₁, 0)).1, (M (h, η, c₁, 0)).2.1,
      (M (h, η, c₁, 0)).2.2.1, (M (h, η, c₁, 0)).2.2.2.1, cj) := rfl

theorem bijective_extendCore {n r j : ℕ} {M : CoreMap n q m r s 0} (hM : Bijective M) :
    Bijective (extendCore (j := j) M) := by
  have h0 : ∀ a : Fin 0 → ℝ, a = 0 := fun a => Subsingleton.elim _ _
  refine ⟨fun x y hxy => ?_, fun t => ?_⟩
  · obtain ⟨h, η, c, d⟩ := x
    obtain ⟨h', η', c', d'⟩ := y
    rw [extendCore_apply, extendCore_apply] at hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨a1, a2, a3, a4, a5⟩ := hxy
    have h1 : M (h, η, c, 0) = M (h', η', c', 0) := by
      refine Prod.ext a1 (Prod.ext a2 (Prod.ext a3 (Prod.ext a4 ?_)))
      exact Subsingleton.elim _ _
    have h2 := hM.injective h1
    simp only [Prod.mk.injEq] at h2
    rw [h2.1, h2.2.1, h2.2.2.1, a5]
  · obtain ⟨u, v, c, ρ, d⟩ := t
    obtain ⟨⟨h, η, c₁, z⟩, hx⟩ := hM.surjective (u, v, c, ρ, 0)
    refine ⟨(h, η, c₁, d), ?_⟩
    rw [extendCore_apply, show (0 : Fin 0 → ℝ) = z from Subsingleton.elim _ _, hx]

theorem exists_bijective_core (h : q + m = k + 1) (r : ℕ) :
    ∃ M : CoreMap (k + 1) q m r s 0, Bijective M := by
  have hd : finrank ℝ ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin r → ℝ) ×
      (Fin s → ℝ) × (Fin 0 → ℝ)) =
      finrank ℝ ((Fin (k + 1) → ℝ) × (Fin r → ℝ) × (Fin s → ℝ) × ℝ × (Fin 0 → ℝ)) := by
    simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun, finrank_self]
    omega
  exact ⟨(ContinuousLinearEquiv.ofFinrankEq hd).toContinuousLinearMap,
    (ContinuousLinearEquiv.ofFinrankEq hd).bijective⟩

theorem coreCoords_symm_apply (r s j : ℕ) (ρ : ℝ) (η : Fin r → ℝ) (c₁ : Fin s → ℝ)
    (cj : Fin j → ℝ) :
    (coreCoords r s j).symm (ρ, η, c₁, cj) =
      appendStab (1 + r + s) j (appendStab (1 + r) s (appendStab 1 r (fun _ => ρ, η), c₁), cj) :=
  rfl

theorem coreCoords_comp_castLE (r s j : ℕ) (hle : coreDim r s 0 ≤ coreDim r s j)
    (c : Fin (coreDim r s j) → ℝ) :
    (fun i => c (Fin.castLE hle i)) = (coreCoords r s 0).symm
      ((coreCoords r s j c).1, (coreCoords r s j c).2.1, (coreCoords r s j c).2.2.1, 0) := by
  obtain ⟨⟨ρ, η, c₁, cj⟩, rfl⟩ := (coreCoords r s j).symm.surjective c
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  rw [coreCoords_symm_apply, coreCoords_symm_apply]
  dsimp only
  set A := appendStab (1 + r) s (appendStab 1 r (fun _ => ρ, η), c₁) with hA
  change appendStab (1 + r + s) j (A, cj) (Fin.castLE hle i) =
    appendStab (1 + r + s) 0 (A, 0) i
  rw [appendStab_apply, appendStab_apply]
  refine Fin.addCases (m := 1 + r + s) (n := 0) (fun a => ?_) (fun a => a.elim0) i
  change Fin.append A cj (Fin.castAdd j a) = Fin.append A (0 : Fin 0 → ℝ) (Fin.castAdd 0 a)
  rw [Fin.append_left, Fin.append_left]

theorem coreCoords_stabilize (r s j : ℕ) (ρ : ℝ) (η : Fin r → ℝ) (c₁ : Fin s → ℝ)
    (c : Fin (coreDim r s j) → ℝ) :
    (fun i : Fin (coreDim r s j) => if hi : (i : ℕ) < coreDim r s 0 then
        (coreCoords r s 0).symm (ρ, η, c₁, 0) ⟨i, hi⟩ else c i) =
      (coreCoords r s j).symm (ρ, η, c₁, (coreCoords r s j c).2.2.2) := by
  obtain ⟨⟨ρ', η', c₁', cj⟩, rfl⟩ := (coreCoords r s j).symm.surjective c
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  refine Fin.addCases (m := 1 + r + s) (n := j) (fun a => ?_) (fun a => ?_) i
  · have hi : ((Fin.castAdd j a : Fin (1 + r + s + j)) : ℕ) < coreDim r s 0 := a.2
    refine (dite_eq_left hi).trans ?_
    change appendStab (1 + r + s) 0 (appendStab (1 + r) s (appendStab 1 r (fun _ => ρ, η), c₁), 0)
        (Fin.castAdd 0 a) =
      appendStab (1 + r + s) j (appendStab (1 + r) s (appendStab 1 r (fun _ => ρ, η), c₁), cj)
        (Fin.castAdd j a)
    rw [appendStab_apply (1 + r + s) 0, appendStab_apply (1 + r + s) j, Fin.append_left,
      Fin.append_left]
  · have hi : ¬((Fin.natAdd (1 + r + s) a : Fin (1 + r + s + j)) : ℕ) < coreDim r s 0 := by
      change ¬1 + r + s + (a : ℕ) < 1 + r + s + 0
      omega
    refine (dite_eq_right hi).trans ?_
    change appendStab (1 + r + s) j (appendStab (1 + r) s (appendStab 1 r (fun _ => ρ', η'), c₁'),
        cj) (Fin.natAdd (1 + r + s) a) =
      appendStab (1 + r + s) j (appendStab (1 + r) s (appendStab 1 r (fun _ => ρ, η), c₁), cj)
        (Fin.natAdd (1 + r + s) a)
    rw [appendStab_apply (1 + r + s) j, appendStab_apply (1 + r + s) j, Fin.append_right,
      Fin.append_right]

section Mono

variable {V : CompactManifold.{u} (manifoldModel (k + 1))} {φ : C(V, X)}

def coreOfMono {j : ℕ} (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (K : BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j))
    (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (z : HandleSphere q) :
    CoreMap (k + 1) q m ξ.rank s j :=
  let L := (K.linear (z, 0)).choose
  let T := (sphereEquiv z).symm.toContinuousLinearMap.toLinearMap ∘ₗ
    (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ (EuclideanSpace ℝ (Fin q) ×
      EuclideanSpace ℝ (Fin (m + 1))) ((Fin ξ.rank → ℝ) × (Fin s → ℝ) × (Fin j → ℝ)))
  let inp := ((LinearMap.fst ℝ _ _ ∘ₗ T).prod
    (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.fst ℝ (EuclideanSpace ℝ (Fin q) ×
      EuclideanSpace ℝ (Fin (m + 1))) ((Fin ξ.rank → ℝ) × (Fin s → ℝ) × (Fin j → ℝ)))).prod
    ((coreCoords ξ.rank s j).symm.toContinuousLinearMap.toLinearMap ∘ₗ
      (LinearMap.snd ℝ _ _ ∘ₗ T).prod (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin q) ×
        EuclideanSpace ℝ (Fin (m + 1))) ((Fin ξ.rank → ℝ) × (Fin s → ℝ) × (Fin j → ℝ))))
  let c := (coreCoords ξ.rank s j).toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    L ∘ₗ inp
  let y := (frameOp F (K.base (z, 0)) e).toLinearMap ∘ₗ
    (LinearMap.fst ℝ _ _ ∘ₗ L ∘ₗ inp).prod
      ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ c).prod
        (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ c))
  ((LinearMap.fst ℝ _ _ ∘ₗ y).prod
    ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ y).prod
      ((LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ y).prod
        ((LinearMap.fst ℝ _ _ ∘ₗ c).prod
          (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
            c))))).toContinuousLinearMap

theorem coreOfMono_apply {j : ℕ} (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (K : BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j))
    (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (z : HandleSphere q)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (η : Fin ξ.rank → ℝ)
    (c₁ : Fin s → ℝ) (cj : Fin j → ℝ) (u : Fin (k + 1) → ℝ)
    (c' : Fin (coreDim ξ.rank s j) → ℝ)
    (hK : K.toFun (⟨(z, 0), (((sphereEquiv z).symm h.1).1, h.2)⟩,
        (coreCoords ξ.rank s j).symm (((sphereEquiv z).symm h.1).2, η, c₁, cj)) =
      (⟨K.base (z, 0), u⟩, c')) :
    coreOfMono F K e z (h, η, c₁, cj) =
      let y := frameOp F (K.base (z, 0)) e
        (u, (coreCoords ξ.rank s j c').2.1, (coreCoords ξ.rank s j c').2.2.1)
      (y.1, y.2.1, y.2.2, (coreCoords ξ.rank s j c').1, (coreCoords ξ.rank s j c').2.2.2) := by
  have hL := (K.linear (z, 0)).choose_spec.2 (((sphereEquiv z).symm h.1).1, h.2)
    ((coreCoords ξ.rank s j).symm (((sphereEquiv z).symm h.1).2, η, c₁, cj))
  rw [hK] at hL
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hL
  have h3 := eq_of_heq (Bundle.TotalSpace.mk.inj h1).2
  have h4 : coreOfMono F K e z (h, η, c₁, cj) =
      let v := (K.linear (z, 0)).choose ((((sphereEquiv z).symm h.1).1, h.2),
        (coreCoords ξ.rank s j).symm (((sphereEquiv z).symm h.1).2, η, c₁, cj))
      let y := frameOp F (K.base (z, 0)) e
        (v.1, (coreCoords ξ.rank s j v.2).2.1, (coreCoords ξ.rank s j v.2).2.2.1)
      (y.1, y.2.1, y.2.2, (coreCoords ξ.rank s j v.2).1, (coreCoords ξ.rank s j v.2).2.2.2) := rfl
  rw [h4]
  dsimp only
  rw [← h3, ← h2]

theorem bijective_coreOfMono {j : ℕ} (h : q + m = k + 1)
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (K : BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j))
    {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (z : HandleSphere q) (hf : IsFibreFrame (ξ.proj (φ (interiorVal (K.base (z, 0))))) e p) :
    Bijective (coreOfMono F K e z) := by
  have hinj : Injective (coreOfMono F K e z) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, η, c₁, cj⟩ := x
    set X' := ((((sphereEquiv z).symm a.1).1, a.2),
      (coreCoords ξ.rank s j).symm (((sphereEquiv z).symm a.1).2, η, c₁, cj)) with hX
    set v := (K.linear (z, 0)).choose X' with hv
    have hK := (K.linear (z, 0)).choose_spec.2 X'.1 X'.2
    have h1 := coreOfMono_apply F K e z a η c₁ cj v.1 v.2 hK
    rw [hx] at h1
    have h2 := (Prod.ext_iff.1 h1).1
    have h3 := (Prod.ext_iff.1 (Prod.ext_iff.1 h1).2).1
    have h4 := (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 h1).2).2).1
    have h5 := (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 h1).2).2).2).1
    have h6 := (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 h1).2).2).2).2
    have h7 : frameOp F (K.base (z, 0)) e
        (v.1, (coreCoords ξ.rank s j v.2).2.1, (coreCoords ξ.rank s j v.2).2.2.1) = 0 :=
      Prod.ext h2.symm (Prod.ext h3.symm h4.symm)
    have h8 := (map_eq_zero_iff _ (bijective_frameOp F (K.base (z, 0)) hf).injective).1 h7
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h8
    have h9 : coreCoords ξ.rank s j v.2 = 0 :=
      Prod.ext h5.symm (Prod.ext h8.2.1 (Prod.ext h8.2.2 h6.symm))
    have h10 : v = 0 :=
      Prod.ext h8.1 ((map_eq_zero_iff _ (coreCoords ξ.rank s j).injective).1 h9)
    have h11 : X' = 0 := (map_eq_zero_iff _ (K.linear (z, 0)).choose_spec.1).1 h10
    obtain ⟨h12, h13⟩ := Prod.ext_iff.1 h11
    obtain ⟨h14, h15⟩ := Prod.ext_iff.1 h12
    have h16 := (map_eq_zero_iff _ (coreCoords ξ.rank s j).symm.injective).1 h13
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h16
    obtain ⟨h17, h18, h19, h20⟩ := h16
    have h21 : (sphereEquiv z).symm a.1 = 0 := Prod.ext h14 h17
    have h22 := (map_eq_zero_iff _ (sphereEquiv z).symm.injective).1 h21
    exact Prod.ext (Prod.ext h22 h15) (Prod.ext h18 (Prod.ext h19 h20))
  have hd : finrank ℝ ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin ξ.rank → ℝ) × (Fin s → ℝ) × (Fin j → ℝ)) =
      finrank ℝ ((Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) × ℝ × (Fin j → ℝ)) := by
    simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun, finrank_self]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (coreOfMono F K e z).toLinearMap) hd).1 hinj⟩

theorem continuous_coreOfMono {j : ℕ} (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    {Z : Type*} [TopologicalSpace Z]
    {K : Z → BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j)}
    (hK : Continuous fun w : Z × (TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin (coreDim ξ.rank s j) → ℝ)) =>
        (K w.1).toFun w.2)
    {e : Z → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} (he : Continuous e) {a : Z → Z}
    (ha : Continuous a) {y : Z → HandleSphere q} (hy : Continuous y) :
    Continuous fun z => coreOfMono F (K (a z)) (e z) (y z) := by
  refine continuous_clm_apply.2 fun x => ?_
  obtain ⟨h, η, c₁, cj⟩ := x
  set w : Z → TangentBundle (closedModel (k + 1)) (InteriorPart V) ×
      (Fin (coreDim ξ.rank s j) → ℝ) := fun z =>
    (K (a z)).toFun (⟨(y z, 0), (((sphereEquiv (y z)).symm h.1).1, h.2)⟩,
      (coreCoords ξ.rank s j).symm (((sphereEquiv (y z)).symm h.1).2, η, c₁, cj)) with hw
  have hsp := continuous_sphereSplit hy h.1
  have hwc : Continuous w := by
    refine hK.comp (ha.prodMk ((continuous_tubeTangent (q := q) (m := m) (x := fun _ => 0)
      (e := fun _ => h.2) hsp.1 continuous_const continuous_const).prodMk ?_))
    exact (coreCoords ξ.rank s j).symm.continuous.comp (hsp.2.prodMk continuous_const)
  have hbase : ∀ z, (w z).1.proj = (K (a z)).base (y z, 0) := fun z => by
    obtain ⟨L, -, hL⟩ := (K (a z)).linear (y z, 0)
    simp only [hw, hL]
  have hval : ∀ z, coreOfMono F (K (a z)) (e z) (y z) (h, η, c₁, cj) =
      (let v := F.toFun (interiorVal (w z).1.proj)
        ((tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal (w z).1).2,
          e z (coreCoords ξ.rank s j (w z).2).2.1, (coreCoords ξ.rank s j (w z).2).2.2.1)
      (v.1, v.2.1, v.2.2, (coreCoords ξ.rank s j (w z).2).1,
        (coreCoords ξ.rank s j (w z).2).2.2.2)) := by
    intro z
    have h1 : w z = (⟨(K (a z)).base (y z, 0), (w z).1.2⟩, (w z).2) := by
      refine Prod.ext ?_ rfl
      rw [← hbase z]
    rw [coreOfMono_apply F (K (a z)) (e z) (y z) h η c₁ cj (w z).1.2 (w z).2 h1]
    have h2 : ∀ t : TangentBundle (closedModel (k + 1)) (InteriorPart V),
        t.proj = (K (a z)).base (y z, 0) →
        frameOp F ((K (a z)).base (y z, 0)) (e z) (t.2, (coreCoords ξ.rank s j (w z).2).2.1,
          (coreCoords ξ.rank s j (w z).2).2.2.1) =
        F.toFun (interiorVal t.proj)
          ((tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal t).2,
            e z (coreCoords ξ.rank s j (w z).2).2.1,
            (coreCoords ξ.rank s j (w z).2).2.2.1) := by
      rintro ⟨x, v⟩ rfl
      rfl
    dsimp only
    rw [h2 (w z).1 (hbase z)]
    rfl
  have htm : Continuous fun z => tangentMap (closedModel (k + 1)) (manifoldModel (k + 1))
      interiorVal (w z).1 :=
    (contMDiff_interiorVal.continuous_tangentMap (by simp)).comp hwc.fst
  have hc := (coreCoords ξ.rank s j).continuous.comp hwc.snd
  have hF : Continuous fun z => F.toFun (tangentMap (closedModel (k + 1)) (manifoldModel (k + 1))
      interiorVal (w z).1).proj
      ((tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal (w z).1).2,
        e z (coreCoords ξ.rank s j (w z).2).2.1, (coreCoords ξ.rank s j (w z).2).2.2.1) :=
    F.continuous.comp (htm.prodMk ((he.clm_apply hc.snd.fst).prodMk hc.snd.snd.fst))
  have hF' : Continuous fun z => F.toFun (interiorVal (w z).1.proj)
      ((tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal (w z).1).2,
        e z (coreCoords ξ.rank s j (w z).2).2.1, (coreCoords ξ.rank s j (w z).2).2.2.1) := hF
  exact (hF'.fst.prodMk (hF'.snd.fst.prodMk (hF'.snd.snd.prodMk
    (hc.fst.prodMk hc.snd.snd.snd)))).congr fun z => (hval z).symm

end Mono

theorem exists_inImmersionClass (P : NormalMap.{u} ξ (k + 1)) (h : q + m = k + 1) (hm : 1 ≤ m)
    (α : SphereDatum P.map q) :
    ∃ f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold,
      InImmersionClass P.framing α f := by
  have hrefl : ∀ β : SphereDatum P.map q, β.Homotopic β := fun β =>
    ⟨⟨fun w => β.sphere w.2, β.sphere.continuous.comp continuous_snd⟩,
      ⟨fun w => β.disc w.2, β.disc.continuous.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ z => β.disc_sphere z⟩
  obtain ⟨M₀, hM₀⟩ := exists_bijective_core (s := P.stab) h ξ.rank
  have hdisc : ∀ (β : SphereDatum P.map q) (j : ℕ)
      (e₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
        (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
      (p₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
        (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ))),
      (∀ x, IsFibreFrame (ξ.proj (β.disc x)) (e₀ x) (p₀ x)) →
      ∃ D₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
        Germ ξ (k + 1) q m P.stab j (id : X → X)),
        ∀ x, (D₀ x).1 = (β.disc x, germOfCore (p₀ x) (extendCore M₀)) := by
    intro β j e₀ p₀ hf
    refine ⟨⟨fun x => ⟨(β.disc x, germOfCore (p₀ x) (extendCore M₀)),
      isGoodGerm_germOfCore (bijective_extendCore hM₀) (hf x)⟩, Continuous.subtype_mk
      (β.disc.continuous.prodMk (continuous_germOfCore p₀.continuous continuous_const)) _⟩,
      fun _ => rfl⟩
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hS : ∀ z : HandleSphere q, False := fun z =>
      ne_zero_of_mem_unit_sphere z (by subst hq; exact Subsingleton.elim _ _)
    obtain ⟨e₀, p₀, hf⟩ := exists_discFrame (ξ := ξ) α
    obtain ⟨D₀, hD₀⟩ := hdisc α 0 e₀ p₀ hf
    refine ⟨fun x => (hS x.1).elim, ?_⟩
    refine (inImmersionClass_iff_germ _ _ _).2 ⟨fun x => (hS x.1).elim, α, hrefl α,
      fun z => (hS z).elim, 0, D₀, fun x => ?_, fun z => (hS z).elim⟩
    exact congrArg Prod.fst (hD₀ x)
  set s₀ : HandleSphere q := ⟨EuclideanSpace.single ⟨0, hq⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩ with hs₀
  obtain ⟨H, hH0, hHi⟩ := exists_inward_push P.manifold
  set S₀ : C(unitInterval × HandleSphere q, P.manifold) :=
    H.comp ((ContinuousMap.id _).prodMap α.sphere) with hS₀
  have h0 : ∀ z, S₀ (0, z) = α.sphere z := fun z => hH0 _
  set β := α.follow s₀ S₀ h0 with hβ
  have hαβ : α.Homotopic β := α.homotopic_follow s₀ S₀ h0
  have hint : ∀ z, β.sphere z ∈ interiorOpens P.manifold := fun z =>
    hHi 1 (α.sphere z) (Or.inl one_ne_zero)
  set b : C(HandleSphere q, InteriorPart P.manifold) :=
    ⟨fun z => (⟨β.sphere z, hint z⟩ : interiorOpens P.manifold),
      β.sphere.continuous.subtype_mk _⟩ with hb
  obtain ⟨e₀, p₀, hf₀⟩ := exists_discFrame (ξ := ξ) β
  have hsph : Continuous (sphereToBall : HandleSphere q → _) :=
    continuous_subtype_val.subtype_mk _
  set e : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :=
    e₀.comp ⟨sphereToBall, hsph⟩ with he
  set p : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)) :=
    p₀.comp ⟨sphereToBall, hsph⟩ with hp
  have hf : ∀ z, IsFibreFrame (ξ.proj (P.map (interiorVal (b z)))) (e z) (p z) := fun z => by
    have h1 := hf₀ (sphereToBall z)
    rw [β.disc_sphere] at h1
    exact h1
  set Mc : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank P.stab 0) :=
    ContinuousMap.const _ M₀ with hMc
  set K := monoOfCore P.framing 0 b e p hf Mc (fun _ => hM₀) with hK
  obtain ⟨g, hg, hst⟩ := exists_immersion_tube (M := InteriorPart P.manifold) h hm K
  have htube : IsTubeImmersion P.manifold (interiorVal ∘ g) := isTubeImmersion_interiorVal_comp h hg
  obtain ⟨N', hk0, hl0, hhom⟩ := hst.exists_stabilization
  obtain ⟨j, rfl⟩ : ∃ j, N' = coreDim ξ.rank P.stab j := by
    refine ⟨N' - coreDim ξ.rank P.stab 0, ?_⟩
    unfold coreDim at hl0 ⊢
    omega
  obtain ⟨Kf, hKc, hKf0, hKf1⟩ := hhom.exists_family
  set Kr : unitInterval → BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart P.manifold)
      (coreDim ξ.rank P.stab j) := fun τ => Kf (unitInterval.symm τ) with hKr
  have hKrc : Continuous fun w : unitInterval × (TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
        (Fin (coreDim ξ.rank P.stab j) → ℝ)) => (Kr w.1).toFun w.2 :=
    hKc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  have hKr0 : Kr 0 = K.stabilize (coreDim ξ.rank P.stab j) hl0 := by
    rw [hKr]
    dsimp only
    rw [unitInterval.symm_zero, hKf1]
  have hKr1 : Kr 1 = hg.differential.stabilize (coreDim ξ.rank P.stab j) hk0 := by
    rw [hKr]
    dsimp only
    rw [unitInterval.symm_one, hKf0]
  set c : unitInterval × HandleSphere q → InteriorPart P.manifold := fun w =>
    (Kr w.1).base (w.2, 0) with hc
  have hcc : Continuous c := by
    have h1 : Continuous fun w : unitInterval × HandleSphere q =>
        (Kr w.1).toFun (⟨(w.2, 0), ((0 : EuclideanSpace ℝ (Fin (q - 1))),
          (0 : EuclideanSpace ℝ (Fin (m + 1))))⟩, 0) := by
      refine hKrc.comp (continuous_fst.prodMk ((continuous_tubeTangent (q := q) (m := m)
        (v := fun _ => 0) (x := fun _ => 0) (e := fun _ => 0) ?_ continuous_const
        continuous_const).prodMk continuous_const))
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 (q - 1)) : HandleSphere q → Type _)
        (IB := 𝓡 (q - 1)) (n := 0)).continuous.comp continuous_snd
    have h2 := (FiberBundle.continuous_proj (Fin (k + 1) → ℝ)
      (TangentSpace (closedModel (k + 1)) : InteriorPart P.manifold → Type _)).comp h1.fst
    refine h2.congr fun w => ?_
    obtain ⟨L, -, hL⟩ := (Kr w.1).linear (w.2, 0)
    simp only [comp_apply, hL]
    rfl
  have hc0 : ∀ z, c (0, z) = b z := fun z => by
    change (Kr 0).base (z, 0) = b z
    rw [hKr0]
    exact congrFun (funext fun x => ((exists_monoOfCore P.framing 0 b e p hf Mc
      fun _ => hM₀).choose_spec.1 x.1 x.2)) (z, 0)
  have hc1 : ∀ z, c (1, z) = g (z, 0) := fun z => by
    change (Kr 1).base (z, 0) = g (z, 0)
    rw [hKr1]
    rfl
  have : CompactSpace (HandleSphere q) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  set Pr : C(unitInterval × HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :=
    ⟨fun w => ξ.proj (P.map (interiorVal (c w))),
      ξ.proj.continuous.comp (P.map.continuous.comp (continuous_interiorVal.comp hcc))⟩ with hPr
  obtain ⟨E, Q, hEf, hE0, hQ0⟩ := exists_fibreFrame_extension Pr (fun w => ξ.idem _) e p fun z => by
    change IsFibreFrame (ξ.proj (P.map (interiorVal (c (0, z))))) (e z) (p z)
    rw [hc0]
    exact hf z
  set Mτ : unitInterval × HandleSphere q → CoreMap (k + 1) q m ξ.rank P.stab j := fun w =>
    coreOfMono P.framing (Kr w.1) (E w) w.2 with hMτ
  have hMb : ∀ w, Bijective (Mτ w) := fun w =>
    bijective_coreOfMono h P.framing (Kr w.1) (p := Q w) w.2 (hEf w)
  have hMc' : Continuous Mτ :=
    continuous_coreOfMono P.framing (K := fun w : unitInterval × HandleSphere q => Kr w.1)
      (hKrc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) E.continuous
      (a := id) continuous_id (y := Prod.snd) continuous_snd
  have hM0 : ∀ z, Mτ (0, z) = extendCore M₀ := by
    intro z
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨a, η, c₁, cj⟩ := x
    have hb0 : (Kr 0).base (z, 0) = b z := hc0 z
    set Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
      (((sphereEquiv z).symm a.1).1, a.2) with hY
    set c0 := (coreCoords ξ.rank P.stab 0).symm (((sphereEquiv z).symm a.1).2, η, c₁, 0) with hc00
    set sol := coreSolution P.framing (b z) (e z) M₀ z Y c0 with hsol
    have hin : coreInput ξ.rank P.stab 0 z (Y, c0) = (a, η, c₁, 0) := by
      rw [coreInput_apply, hc00, ContinuousLinearEquiv.apply_symm_apply]
      dsimp only
      rw [hY]
      dsimp only
      rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
    have hy : coreValue P.framing (b z) (e z) M₀ z Y c0 =
        (⟨b z, sol.1⟩, (coreCoords ξ.rank P.stab 0).symm
          ((M₀ (a, η, c₁, 0)).2.2.2.1, sol.2.1, sol.2.2, 0)) := by
      unfold coreValue
      dsimp only
      rw [hin, ← hsol, show (M₀ (a, η, c₁, 0)).2.2.2.2 = 0 from Subsingleton.elim _ _]
    have hsolF : frameOp P.framing (b z) (e z) sol =
        ((M₀ (a, η, c₁, 0)).1, (M₀ (a, η, c₁, 0)).2.1, (M₀ (a, η, c₁, 0)).2.2.1) := by
      rw [hsol, frameOp_coreSolution P.framing (b z) (hf z), hin]
    set c' := (coreCoords ξ.rank P.stab j).symm
      ((M₀ (a, η, c₁, 0)).2.2.2.1, sol.2.1, sol.2.2, cj) with hc'
    have hKv : (Kr 0).toFun (⟨(z, 0), Y⟩,
        (coreCoords ξ.rank P.stab j).symm (((sphereEquiv z).symm a.1).2, η, c₁, cj)) =
        (⟨(Kr 0).base (z, 0), sol.1⟩, c') := by
      rw [hb0, hKr0]
      set cc := (coreCoords ξ.rank P.stab j).symm (((sphereEquiv z).symm a.1).2, η, c₁, cj) with hcc'
      have h1 : (fun i => cc (Fin.castLE hl0 i)) = c0 := by
        rw [coreCoords_comp_castLE ξ.rank P.stab j hl0 cc, hcc',
          ContinuousLinearEquiv.apply_symm_apply]
      have h2 : K.toFun (⟨(z, 0), Y⟩, fun i => cc (Fin.castLE hl0 i)) =
          (⟨b z, sol.1⟩, (coreCoords ξ.rank P.stab 0).symm
            ((M₀ (a, η, c₁, 0)).2.2.2.1, sol.2.1, sol.2.2, 0)) := by
        rw [h1]
        exact (monoOfCore_toFun P.framing 0 b e p hf Mc (fun _ => hM₀) _).trans hy
      change ((K.toFun (⟨(z, 0), Y⟩, fun i => cc (Fin.castLE hl0 i))).1,
        fun i : Fin (coreDim ξ.rank P.stab j) =>
        if hi : (i : ℕ) < coreDim ξ.rank P.stab 0 then
          (K.toFun (⟨(z, 0), Y⟩, fun i => cc (Fin.castLE hl0 i))).2 ⟨i, hi⟩ else cc i) = _
      rw [h2]
      refine Prod.ext rfl ?_
      refine (coreCoords_stabilize ξ.rank P.stab j _ _ _ cc).trans ?_
      rw [hc', hcc', ContinuousLinearEquiv.apply_symm_apply]
    have hE0' : E (0, z) = e z := hE0 z
    change coreOfMono P.framing (Kr 0) (E (0, z)) z (a, η, c₁, cj) = _
    rw [hE0', coreOfMono_apply P.framing (Kr 0) (e z) z a η c₁ cj sol.1 c' hKv, extendCore_apply,
      hb0]
    dsimp only
    rw [hc', ContinuousLinearEquiv.apply_symm_apply]
    dsimp only
    rw [Prod.mk.eta, hsolF]
  have hM1 : ∀ z, Mτ (1, z) = tubeCore P.framing (E (1, z)) (interiorVal ∘ g) z j := by
    intro z
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨a, η, c₁, cj⟩ := x
    have hb1 : (Kr 1).base (z, 0) = g (z, 0) := hc1 z
    set Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
      (((sphereEquiv z).symm a.1).1, a.2) with hY
    set cc := (coreCoords ξ.rank P.stab j).symm (((sphereEquiv z).symm a.1).2, η, c₁, cj) with hcc'
    set u : Fin (k + 1) → ℝ := mfderiv (tubeModel q m) (closedModel (k + 1)) g (z, 0) Y with hu
    have hKv : (Kr 1).toFun (⟨(z, 0), Y⟩, cc) = (⟨(Kr 1).base (z, 0), u⟩, cc) := by
      rw [hb1, hKr1]
      refine Prod.ext rfl (funext fun i => ?_)
      simp [BundleMonomorphism.stabilize, IsSmoothImmersion.differential]
    have hD : mfderiv (tubeModel q m) (manifoldModel (k + 1)) (interiorVal ∘ g) (z, 0) Y =
        mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal (g (z, 0)) u := by
      have h1 := mfderiv_comp (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))
        (contMDiff_interiorVal.mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (x := (z, 0)) (by simp))
      exact DFunLike.congr_fun h1 Y
    have hN : tubeNormal (interiorVal ∘ g) z a =
        ((mfderiv (tubeModel q m) (manifoldModel (k + 1)) (interiorVal ∘ g) (z, 0) Y :),
          ((sphereEquiv z).symm a.1).2) := rfl
    change coreOfMono P.framing (Kr 1) (E (1, z)) z (a, η, c₁, cj) = _
    rw [coreOfMono_apply P.framing (Kr 1) (E (1, z)) z a η c₁ cj u cc hKv, tubeCore_apply, hN, hD,
      hb1, hcc', ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hgood : ∀ w : unitInterval × HandleSphere q,
      IsGoodGerm (P.map (interiorVal (c w))) (germOfCore (Q w) (Mτ w)) := fun w =>
    isGoodGerm_germOfCore (hMb w) (hEf w)
  set Hg : C(unitInterval × HandleSphere q,
      Germ ξ (k + 1) q m P.stab j (P.map : P.manifold → X)) :=
    ⟨fun w => ⟨(interiorVal (c w), germOfCore (Q w) (Mτ w)), hgood w⟩, Continuous.subtype_mk
      ((continuous_interiorVal.comp hcc).prodMk
        (continuous_germOfCore Q.continuous hMc')) _⟩ with hHg
  obtain ⟨D₀, hD₀⟩ := hdisc β j e₀ p₀ hf₀
  obtain ⟨D, hD1, hD2⟩ := exists_germ_extension s₀ P.map.continuous D₀ Hg fun z => by
    refine Subtype.ext ?_
    change (P.map (interiorVal (c (0, z))), germOfCore (Q (0, z)) (Mτ (0, z))) =
      (D₀ (sphereToBall z)).1
    rw [hD₀, hc0, hM0, hQ0 z, β.disc_sphere]
    rfl
  set S : C(unitInterval × HandleSphere q, P.manifold) :=
    ⟨fun w => interiorVal (c w), continuous_interiorVal.comp hcc⟩ with hS
  have hS0 : ∀ z, S (0, z) = β.sphere z := fun z => by
    change interiorVal (c (0, z)) = β.sphere z
    rw [hc0]
    rfl
  refine ⟨interiorVal ∘ g, (inImmersionClass_iff_germ _ _ _).2 ⟨htube, β.follow s₀ S hS0,
    hαβ.trans (β.homotopic_follow s₀ S hS0), fun z => ?_, j, D, fun x => ?_, fun z => ?_⟩⟩
  · change interiorVal (c (1, z)) = interiorVal (g (z, 0))
    rw [hc1]
  · refine (hD2 x).trans ?_
    have h1 : (fun x => (D₀ x).1.1) = β.disc := funext fun x => by rw [hD₀]
    rw [h1]
    rfl
  · rw [hD1]
    change germOfCore (Q (1, z)) (Mτ (1, z)) = tubeGerm (P.framing.stabilize j) (interiorVal ∘ g) z
    rw [hM1]
    refine germOfCore_coreOfGerm
      (isGoodGerm_tubeGerm (P.framing.stabilize j) htube z) (e := E (1, z)) ?_
    have h1 := hEf (1, z)
    change IsFibreFrame (ξ.proj (P.map (interiorVal (c (1, z))))) (E (1, z)) (Q (1, z)) at h1
    rw [hc1] at h1
    exact h1

end Novikov.WallSurgery.Normal
