module

public import Novikov.WallSurgery.Odd.HandleSqueezeMoves
public import Novikov.WallSurgery.Odd.HandleConeSmooth
public import Novikov.WallSurgery.Odd.HandleBend
public import Novikov.WallSurgery.Odd.FingerStraight

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall

universe u v

section Germ

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : Chains ℤ U.space (2 * k + 1)} {ι : Type} [Fintype ι]

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

theorem exists_tubeSystem_of_germ {P : DegreeOneNormalMap.{u} w U A ξ k z}
    {f g : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ l a (v : F₁), ‖v‖ ≤ ρ → g l (a, v) = f l (a, v))
    (hemb : ∀ l, IsSmoothOpenEmbedding (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      fun p => (g l p).1.1)
    (hint : ∀ l p, (manifoldModel (2 * k + 1)).IsInteriorPoint (g l p).1.1)
    (hd : Pairwise fun l m =>
      Disjoint (range fun p => (g l p).1.1) (range fun p => (g m p).1.1)) :
    ∃ hs : P.IsTubeSystem g, coreClass g = coreClass f ∧ hs.relations = hf.relations := by
  have h0 : ∀ l (a : HandleSphere (k + 1)), g l (a, 0) = f l (a, 0) := fun l a =>
    hg l a 0 (by rw [norm_zero]; exact hρ.le)
  have hs : P.IsTubeSystem g := by
    refine ⟨fun l => ?_, hd⟩
    have h := hf.framed l
    have hev : ∀ a : HandleSphere (k + 1),
        (fun p => (g l p).1.1) =ᶠ[𝓝 (a, 0)] fun p => (f l p).1.1 := by
      intro a
      have hn : ∀ᶠ p : HandleSphere (k + 1) × F₁ in 𝓝 (a, 0), ‖p.2‖ < ρ :=
        continuous_snd.norm.continuousAt.eventually_lt_const (by
          change ‖(0 : F₁)‖ < ρ
          rwa [norm_zero])
      filter_upwards [hn] with p hp
      rw [hg l p.1 p.2 hp.le]
    refine ⟨hemb l, hint l, ?_, fun a => ?_⟩
    · obtain ⟨β, hβ, hext⟩ := h.framed
      refine ⟨β, fun x => (hβ x).trans (by rw [h0]), ?_⟩
      obtain ⟨j, Φ, hc, ha, hb, he⟩ := hext
      refine ⟨j, Φ, hc, ha, hb, fun x v r e w c => ?_⟩
      have h₁ : (g l (x, 0)).1.1 = (f l (x, 0)).1.1 := (hev x).self_of_nhds
      have h₂ := (hev x).mfderiv_eq («I» := tubeModel (k + 1) k)
        (I' := manifoldModel (2 * k + 1))
      have key : ∀ (m m' : P.manifold), m = m' → ∀ (a : Fin (2 * k + 1) → ℝ)
          (b : Fin ξ.amb → ℝ) (d : Fin P.stab → ℝ),
          P.framing.toFun m (a, b, d) = P.framing.toFun m' (a, b, d) := by
        rintro m m' rfl a b d
        rfl
      have h₃ : P.framing.toFun ((g l (x, 0)).1.1)
          (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
            (fun p => (g l p).1.1) (x, 0) (v, e), w, fun m => c (Fin.castAdd j m)) =
          P.framing.toFun ((f l (x, 0)).1.1)
          (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
            (fun p => (f l p).1.1) (x, 0) (v, e), w, fun m => c (Fin.castAdd j m)) := by
        refine (key _ _ h₁ _ _ _).trans (congrArg (fun q => P.framing.toFun ((f l (x, 0)).1.1)
          (q, w, fun m => c (Fin.castAdd j m))) ?_)
        exact DFunLike.congr_fun h₂ (v, e)
      intro y
      have hy : y = P.framing.toFun ((f l (x, 0)).1.1)
          (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
            (fun p => (f l p).1.1) (x, 0) (v, e), w, fun m => c (Fin.castAdd j m)) := h₃
      rw [hy]
      exact he x v r e w c
    · rw [← h.tubeSign_eq a]
      unfold tubeSign
      dsimp only
      rw [h0, (hev a).mfderiv_eq]
      rfl
  have hC : coreUnion g = coreUnion f :=
    iUnion_congr fun l => congrArg range (funext fun a => by rw [h0])
  have hcore : coreClass g = coreClass f := funext fun l =>
    congrArg sphereImage (ContinuousMap.ext fun a => h0 l a)
  refine ⟨hs, hcore, ?_⟩
  set ρ' : ℝ := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  set β : ι ⊕ ι → C(HandleSphere (k + 1), HandleSphere (k + 1) × F₁) :=
    Sum.elim (fun _ => meridian k) (fun _ => parallel k) with hβ
  set ν : ι ⊕ ι → ι := Sum.elim id id with hν
  have hβ1 : ∀ t a, ‖(β t a).2‖ = 1 := by
    rintro (t | t) a
    · exact mem_sphere_zero_iff_norm.1 a.2
    · exact mem_sphere_zero_iff_norm.1 (basePoint k).2
  have hbd : ∀ (F : ι → FramedTube U P.map k) t, boundarySpheres F t = (F (ν t)).comp (β t) := by
    intro F t
    rcases t with t | t <;> rfl
  set c : I → ℝ := fun s => 1 - (s : ℝ) * (1 - ρ') with hc
  have hc0 : ∀ s, 0 < c s := fun s => by
    have h₁ := mul_le_of_le_one_left (sub_nonneg.2 (hρ'.le.trans (min_le_right _ _))) s.2.2
    change 0 < 1 - (s : ℝ) * (1 - ρ')
    linarith
  have hcc : Continuous c :=
    continuous_const.sub (continuous_subtype_val.mul continuous_const)
  have key : ∀ (F : ι → FramedTube U P.map k) (hF : P.IsTubeSystem F)
      (hFC : coreUnion F = coreUnion f) (t : ι ⊕ ι)
      (h : ∀ a, (boundarySpheres F t a).1.1 ∈ (coreUnion f)ᶜ),
      ∃ m : C(HandleSphere (k + 1), Cover U (offMap P.map (coreUnion f))),
        (liftOff (coreUnion f) (boundarySpheres F t) h).Homotopic m ∧
          ∀ a, (m a).1.1.1 = (F (ν t) ((β t a).1, ρ' • (β t a).2)).1.1 ∧
            (m a).1.2 = (F (ν t) ((β t a).1, ρ' • (β t a).2)).1.2 := by
    intro F hF hFC t h
    set q : I × HandleSphere (k + 1) → Cover U P.map := fun s =>
      F (ν t) ((β t s.2).1, c s.1 • (β t s.2).2) with hq
    have hqc : Continuous q := (F (ν t)).continuous.comp
      ((continuous_fst.comp ((β t).continuous.comp continuous_snd)).prodMk
        ((hcc.comp continuous_fst).smul
          (continuous_snd.comp ((β t).continuous.comp continuous_snd))))
    have hn : ∀ s, (q s).1.1 ∈ (coreUnion f)ᶜ := fun s => by
      rw [← hFC]
      refine hF.notMem_coreUnion _ _ (smul_ne_zero (hc0 _).ne' (norm_pos_iff.1 ?_))
      rw [hβ1]
      exact one_pos
    set G : C(I × HandleSphere (k + 1), Cover U (offMap P.map (coreUnion f))) :=
      ⟨fun s => ⟨(⟨(q s).1.1, hn s⟩, (q s).1.2), (q s).2⟩,
        (((continuous_fst.comp (continuous_subtype_val.comp hqc)).subtype_mk _).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp hqc))).subtype_mk _⟩ with hG
    have h1 : c 1 = ρ' := by
      change 1 - (1 : ℝ) * (1 - ρ') = ρ'
      ring
    have h00 : c 0 = 1 := by
      change 1 - (0 : ℝ) * (1 - ρ') = 1
      ring
    set m : C(HandleSphere (k + 1), Cover U (offMap P.map (coreUnion f))) :=
      G.comp ⟨fun a => (1, a), continuous_const.prodMk continuous_id⟩ with hm
    have h₀ : ∀ a, G (0, a) = liftOff (coreUnion f) (boundarySpheres F t) h a := by
      intro a
      have e : q (0, a) = boundarySpheres F t a := by
        rw [hbd]
        change F (ν t) ((β t a).1, c 0 • (β t a).2) = F (ν t) (β t a)
        rw [h00, one_smul]
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x : Cover U P.map => x.1.1) e))
        (congrArg (fun x : Cover U P.map => x.1.2) e))
    refine ⟨m, ⟨⟨G, h₀, fun a => rfl⟩⟩, fun a => ?_⟩
    have e : q (1, a) = F (ν t) ((β t a).1, ρ' • (β t a).2) := by
      change F (ν t) ((β t a).1, c 1 • (β t a).2) = _
      rw [h1]
    exact ⟨congrArg (fun x : Cover U P.map => x.1.1) e,
      congrArg (fun x : Cover U P.map => x.1.2) e⟩
  have hsg : ∀ t a, (boundarySpheres g t a).1.1 ∈ (coreUnion f)ᶜ := fun t a => by
    rw [← hC]
    exact hs.boundary_notMem t a
  unfold DegreeOneNormalMap.IsTubeSystem.relations
  rw [relationsOff_congr hC hs.boundary_notMem hsg]
  refine congrArg (fun F => LinearMap.ker (combination F)) (funext fun t => ?_)
  obtain ⟨m, hm, hmv⟩ := key g hs hC t (hsg t)
  obtain ⟨m', hm', hmv'⟩ := key f hf rfl t (hf.boundary_notMem t)
  have e : m = m' := by
    refine ContinuousMap.ext fun a => ?_
    have h : g (ν t) ((β t a).1, ρ' • (β t a).2) = f (ν t) ((β t a).1, ρ' • (β t a).2) := by
      refine hg _ _ _ ?_
      rw [norm_smul, Real.norm_of_nonneg hρ'0.le, hβ1, mul_one]
      exact min_le_left _ _
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · rw [(hmv a).1, (hmv' a).1, h]
    · rw [(hmv a).2, (hmv' a).2, h]
  have h := hm.trans (e ▸ hm'.symm)
  exact DFunLike.congr_fun (Homology.map_eq_of_homotopic ℤ h k) (sphereClass k)

end Germ

end Novikov.WallSurgery.Odd
