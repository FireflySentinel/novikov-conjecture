module

public import Novikov.WallSurgery.Odd.StablyBasedTraceLift

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

section Basis

variable {W E Γ : Type u} [TopologicalSpace W] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {C : Type v} [TopologicalSpace C] [SimplyConnectedSpace C]
  [LocallyPathConnectedSpace C] (p : C(E, W))

def deckMap (g : Γ) : C(E, E) := ⟨fun e => g • e, continuous_const_smul g⟩

theorem exists_deck_quasiIso [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hp : IsQuotientCoveringMap p Γ) (j : C(C, W)) (hj : IsOpenEmbedding j)
    (U N : Set W) (hU : IsOpen U) (hN : IsOpen N) (hNU : N ∪ U = univ) (hjN : range j ⊆ N)
    (D : C(I × N, N)) (D0 : ∀ y, D (0, y) = y) (D1 : ∀ y, (D (1, y)).1 ∈ range j)
    (Dj : ∀ l y, y.1 ∈ range j → (D (l, y)).1 ∈ range j)
    (DU : ∀ l y, y.1 ∈ U → (D (l, y)).1 ∈ U) :
    ∃ Ψ : C(Γ × C, E), (∀ (g : Γ) c, Ψ (g, c) = g • Ψ (1, c)) ∧ (∀ w, p (Ψ w) = j w.2) ∧
      ∃ h : MapsTo Ψ (Prod.snd ⁻¹' (j ⁻¹' U) : Set (Γ × C)) (p ⁻¹' U),
        (Relative.inducedMap ℤ (Prod.snd ⁻¹' (j ⁻¹' U) : Set (Γ × C)) (p ⁻¹' U) Ψ h).QuasiIso := by
  classical
  have cov := hp.isCoveringMap
  have free : IsCancelSMul Γ E := hp.isCancelSMul
  have orbit (e e' : E) (h : p e = p e') : ∃ g : Γ, g • e' = e :=
    hp.apply_eq_iff_mem_orbit.1 h
  have pg (g : Γ) (e : E) : p (g • e) = p e := hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e g)
  obtain ⟨c₀⟩ : Nonempty C := inferInstance
  have surj : Surjective p := hp.surjective
  obtain ⟨e₀, he₀⟩ := surj (j c₀)
  obtain ⟨lft, ⟨-, hlft⟩, -⟩ := cov.existsUnique_continuousMap_lifts j c₀ e₀ he₀
  have pl (c : C) : p (lft c) = j c := congrFun hlft c
  let Ψ : C(Γ × C, E) := ⟨fun w => w.1 • lft w.2, by
    refine continuous_prod_of_discrete_left.2 fun g => ?_
    exact (continuous_const_smul g).comp lft.continuous⟩
  have pΨ (w : Γ × C) : p (Ψ w) = j w.2 := (pg _ _).trans (pl _)
  have Ψinj : Injective Ψ := by
    rintro ⟨g, c⟩ ⟨g', c'⟩ h
    have hc : c = c' := hj.injective (by
      have := congrArg p h
      rwa [pΨ, pΨ] at this)
    subst hc
    exact Prod.ext (IsCancelSMul.right_cancel _ _ _ h) rfl
  have Ψopen : IsOpenMap Ψ := by
    have sheet (g : Γ) : IsOpenMap fun c : C => g • lft c := by
      have comp : p ∘ (fun c : C => g • lft c) = j := funext fun c => pΨ (g, c)
      have h1 : IsLocalHomeomorph (p ∘ fun c : C => g • lft c) := by
        rw [comp]
        exact hj.isLocalHomeomorph
      exact (IsLocalHomeomorph.of_comp h1 cov.isLocalHomeomorph
        ((continuous_const_smul g).comp lft.continuous)).isOpenMap
    exact isOpenMap_prod_of_discrete_left.2 sheet
  have Ψemb : IsOpenEmbedding Ψ := .of_continuous_injective_isOpenMap Ψ.continuous Ψinj Ψopen
  have Ψrange : range Ψ = p ⁻¹' range j := by
    ext e
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.2, (pΨ w).symm⟩
    · rintro ⟨c, hc⟩
      obtain ⟨g, hg⟩ := orbit e (lft c) (hc.symm.trans (pl c).symm)
      exact ⟨(g, c), hg⟩
  let ψ : Γ × C ≃ₜ p ⁻¹' range j :=
    Ψemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr Ψrange)
  let V : Set (p ⁻¹' N) := Subtype.val ⁻¹' (p ⁻¹' U)
  have q1 : (Relative.inducedMap ℤ (ψ ⁻¹' (Subtype.val ⁻¹' (p ⁻¹' U))) (Subtype.val ⁻¹' (p ⁻¹' U))
      (ψ : C(Γ × C, p ⁻¹' range j)) (fun _ h => h)).QuasiIso :=
    Relative.quasiIso_homeomorph ℤ _ ψ ((hU.preimage p.continuous).preimage continuous_subtype_val)
  let ι : C(p ⁻¹' range j, p ⁻¹' N) := ⟨inclusion (preimage_mono hjN), continuous_inclusion _⟩
  have q2 : (Relative.inducedMap ℤ (Subtype.val ⁻¹' (p ⁻¹' U)) V ι (fun _ h => h)).QuasiIso :=
    (quasiIso_of_deformation p cov (range j) N U hjN D D0 D1 Dj DU).2
  let κ : C(p ⁻¹' N, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have q3 : (Relative.inducedMap ℤ V (p ⁻¹' U) κ (fun _ h => h)).QuasiIso :=
    Relative.excision ℤ κ (hU.preimage p.continuous)
      (hN.preimage p.continuous).isOpenEmbedding_subtypeVal (by
      refine eq_univ_of_forall fun e => ?_
      have h : p e ∈ N ∪ U := hNU ▸ mem_univ _
      exact h.imp (fun h => ⟨⟨e, h⟩, rfl⟩) id)
  have eC₀ : ψ ⁻¹' (Subtype.val ⁻¹' (p ⁻¹' U)) = (Prod.snd ⁻¹' (j ⁻¹' U) : Set (Γ × C)) := by
    ext w
    change p (Ψ w) ∈ U ↔ j w.2 ∈ U
    rw [pΨ]
  have mΨ : MapsTo Ψ (Prod.snd ⁻¹' (j ⁻¹' U) : Set (Γ × C)) (p ⁻¹' U) := fun w h => by
    change p (Ψ w) ∈ U
    rw [pΨ]
    exact h
  have total : (Relative.inducedMap ℤ (Prod.snd ⁻¹' (j ⁻¹' U) : Set (Γ × C)) (p ⁻¹' U) Ψ
      mΨ).QuasiIso := by
    have key : ∀ (S : Set (Γ × C)) (_ : ψ ⁻¹' (Subtype.val ⁻¹' (p ⁻¹' U)) = S)
        (hS : MapsTo Ψ S (p ⁻¹' U)),
        (Relative.inducedMap ℤ S (p ⁻¹' U) Ψ hS).QuasiIso := by
      rintro S rfl hS
      have m1 : MapsTo ψ (ψ ⁻¹' (Subtype.val ⁻¹' (p ⁻¹' U)))
          (Subtype.val ⁻¹' (p ⁻¹' U) : Set (p ⁻¹' range j)) := fun _ h => h
      have m2 : MapsTo ι (Subtype.val ⁻¹' (p ⁻¹' U)) V := fun _ h => h
      have m3 : MapsTo κ V (p ⁻¹' U) := fun _ h => h
      intro n
      have c1 := fun x => relative_homologyMap_comp (ψ : C(Γ × C, p ⁻¹' range j)) ι _ _ V m1 m2 n
        (ι.comp ψ) rfl (m2.comp m1) x
      have c2 := fun x => relative_homologyMap_comp (ι.comp ψ) κ _ V (p ⁻¹' U) (m2.comp m1) m3 n
        Ψ (ContinuousMap.ext fun _ => rfl) hS x
      have e : ⇑((Relative.inducedMap ℤ (ψ ⁻¹' (Subtype.val ⁻¹' (p ⁻¹' U))) (p ⁻¹' U) Ψ
            hS).homologyMap n) =
          ⇑((Relative.inducedMap ℤ V (p ⁻¹' U) κ m3).homologyMap n) ∘
            ⇑((Relative.inducedMap ℤ (Subtype.val ⁻¹' (p ⁻¹' U)) V ι m2).homologyMap n) ∘
              ⇑((Relative.inducedMap ℤ (ψ ⁻¹' (Subtype.val ⁻¹' (p ⁻¹' U)))
                (Subtype.val ⁻¹' (p ⁻¹' U)) (ψ : C(Γ × C, p ⁻¹' range j)) m1).homologyMap n) := by
        funext x
        rw [Function.comp_apply, Function.comp_apply, c1, c2]
      rw [e]
      exact (q3 n).comp ((q2 n).comp (q1 n))
    exact key _ eC₀ mΨ
  refine ⟨Ψ, fun g c => ?_, pΨ, mΨ, total⟩
  change g • lft c = g • ((1 : Γ) • lft c)
  rw [one_smul]

end Basis

end Novikov.WallSurgery.Odd
