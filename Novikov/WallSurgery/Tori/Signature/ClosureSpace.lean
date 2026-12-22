module

public import Novikov.WallSurgery.Tori.Signature.ClosureManifold
public import Novikov.WallSurgery.Tori.Signature.ClosureCollar
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.WallSurgery.Tori.Tools

@[expose] public section

noncomputable section

open Set Function Topology Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

theorem isLocalDiffeomorphAt_of_injective_mfderiv {E F H G X Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless] [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Z] [ChartedSpace G Z]
    [IsManifold J ∞ Z] (hr : finrank ℝ E = finrank ℝ F) {f : X → Z} {O : Set X} (hO : IsOpen O)
    (hf : ContMDiffOn I J ∞ f O) {x : X} (hx : x ∈ O) (hd : Injective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set D : E →L[ℝ] F := mfderiv I J f x with hD
  have hb : Bijective D.toLinearMap :=
    ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hd⟩
  set A : E ≃L[ℝ] F := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv with hA
  refine EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hO hf hx A ?_
  have e : (A : E →L[ℝ] F) = D := ContinuousLinearMap.ext fun _ => rfl
  rw [e]
  exact ((hf.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt

theorem injective_mfderiv_of_comp {E H E' H' E'' H'' X Z W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H' Z]
    [TopologicalSpace W] [ChartedSpace H'' W] {f : X → Z} {g : Z → W} {x : X}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x)
    (h : Injective (mfderiv I K (g ∘ f) x)) : Injective (mfderiv I J f x) := by
  intro a b e
  refine h ?_
  rw [mfderiv_comp x hg hf]
  exact congrArg (mfderiv J K g (f x)) e

theorem contMDiffAt_boundary_of_val {b : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ManifoldHalfSpace (b + 1)) M] [IsManifold (manifoldModel (b + 1)) ∞ M]
    (κ : (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1 → M)
    (hκ : ∀ x, IsLocalDiffeomorphAt ((closedModel b).prod (𝓡∂ 1)) (manifoldModel (b + 1)) ∞ κ
      (x, halfLine 0 le_rfl))
    (h0 : ∀ x, κ (x, halfLine 0 le_rfl) = x) {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    [ChartedSpace H X] {g : X → (manifoldModel (b + 1)).boundary M} {x : X}
    (hg : ContMDiffAt I (manifoldModel (b + 1)) ∞ (fun y => (g y : M)) x) :
    ContMDiffAt I (closedModel b) ∞ g x := by
  have hc : ContinuousAt g x := IsInducing.subtypeVal.continuousAt_iff.2 hg.continuousAt
  set p : (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1 :=
    (g x, halfLine 0 le_rfl) with hp
  have h := (hκ (g x)).contMDiffAt_localInverse
  rw [show κ (g x, halfLine 0 le_rfl) = (g x : M) from h0 _] at h
  have key := contMDiffAt_fst.comp x (h.comp x hg)
  refine key.congr_of_eventuallyEq ?_
  have t : Tendsto (fun y => ((g y, halfLine 0 le_rfl) :
      (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1)) (𝓝 x) (𝓝 p) :=
    (hc.prodMk continuousAt_const).tendsto
  filter_upwards [t.eventually (hκ (g x)).localInverse_eventuallyEq_left] with y hy
  change (hκ (g x)).localInverse (κ (g y, halfLine 0 le_rfl)) = (g y, halfLine 0 le_rfl) at hy
  rw [h0] at hy
  exact (congrArg Prod.fst hy).symm

theorem exists_closureSpace {N d : ℕ} (hd : d = N + 1) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (ManifoldHalfSpace d) M]
    [IsManifold (manifoldModel d) ∞ M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (lower upper : C(Y, M)) (B : Set Y)
    (gluing : IsBoundaryGluing ((manifoldModel d).boundary M) lower upper B)
    (hne : ((manifoldModel d).boundary M).Nonempty)
    {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (IP : ModelWithCorners ℝ F H) {P : Type} [TopologicalSpace P] [ChartedSpace H P]
    (γ : P × ℝ × EuclideanHalfSpace 1 → M) {α0 : ℝ} (hα : 0 < α0) {K : Set P} (hK : IsCompact K)
    (hKp : ∀ p, ∃ p' ∈ K, ∀ θ s, γ (p, θ, s) = γ (p', θ, s))
    (hγ : ∀ z : P × ℝ × EuclideanHalfSpace 1, |z.2.1| < α0 → z.2.2.1 0 < α0 →
      IsLocalDiffeomorphAt (IP.prod (𝓘(ℝ).prod (𝓡∂ 1))) (manifoldModel d) ∞ γ z)
    (hb : ∀ z : P × ℝ × EuclideanHalfSpace 1, |z.2.1| < α0 → z.2.2.1 0 < α0 →
      (γ z ∈ (manifoldModel d).boundary M ↔ z.2.2.1 0 = 0))
    (h0 : ∀ p θ, γ (p, θ, halfLine 0 le_rfl) ∈ (manifoldModel d).boundary M)
    (hu : ∀ z z' : P × ℝ × EuclideanHalfSpace 1, |z.2.1| < α0 → z.2.2.1 0 < α0 →
      |z'.2.1| < α0 → z'.2.2.1 0 < α0 → γ z = γ z' → z.2.1 = z'.2.1 ∧ z.2.2 = z'.2.2 ∧
        ∀ (θ : ℝ) (s : EuclideanHalfSpace 1), γ (z.1, θ, s) = γ (z'.1, θ, s))
    {j : ℕ} (hj : N = j + 1) (ψ : P → (Fin j → ℝ) → P)
    (hψ : ∀ a w, IsLocalDiffeomorphAt 𝓘(ℝ, Fin j → ℝ) IP ∞ (ψ a) w) (hψ0 : ∀ a, ψ a 0 = a)
    (hψi : ∀ a w w', γ (ψ a w, 0, halfLine 0 le_rfl) = γ (ψ a w', 0, halfLine 0 le_rfl) → w = w')
    (hfold : ∀ p θ, |θ| < α0 → θ ≤ 0 →
      ∃ q, lower q = γ (p, θ, halfLine 0 le_rfl) ∧ upper q = γ (p, -θ, halfLine 0 le_rfl))
    (hcover : ∀ q ∈ B, ∃ p, lower q = γ (p, 0, halfLine 0 le_rfl))
    (hface : ∀ q ∉ B, ∃ η : (Fin N → ℝ) → Y, (∀ v, η v ∉ B) ∧ q ∈ range η ∧
      Injective (lower ∘ η) ∧ Injective (upper ∘ η) ∧
      ContMDiff 𝓘(ℝ, Fin N → ℝ) (manifoldModel d) ∞ (lower ∘ η) ∧
      ContMDiff 𝓘(ℝ, Fin N → ℝ) (manifoldModel d) ∞ (upper ∘ η) ∧
      (∀ v, Injective (mfderiv 𝓘(ℝ, Fin N → ℝ) (manifoldModel d) (lower ∘ η) v)) ∧
      ∀ v, Injective (mfderiv 𝓘(ℝ, Fin N → ℝ) (manifoldModel d) (upper ∘ η) v)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (Fin (N + 1) → ℝ) Z) (glue : C(M, Z)),
      T2Space Z ∧ CompactSpace Z ∧ SecondCountableTopology Z ∧
      IsManifold 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ Z ∧ Surjective glue ∧
      (∀ p p', glue p = glue p' ↔ GlueRel lower upper p p') ∧
      ContMDiff (manifoldModel d) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ glue ∧
      (∀ p, (¬ ∃ q, lower q = p ∧ upper q = p) →
        Injective (mfderiv (manifoldModel d) 𝓘(ℝ, Fin (N + 1) → ℝ) glue p)) ∧
      ∃ (Φ : P × ℂ → Z) (δ : ℝ), 0 < δ ∧
        (∀ z : P × ℂ, ‖z.2‖ < δ ^ 2 →
          IsLocalDiffeomorphAt (IP.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ Φ z) ∧
        ∀ (p : P) (θ s : ℝ) (hs : 0 ≤ s), θ ^ 2 + s ^ 2 < δ ^ 2 →
          Φ (p, (⟨θ, s⟩ : ℂ) ^ 2) = glue (γ (p, θ, halfLine s hs)) := by
  subst hd
  have : Nonempty ((manifoldModel (N + 1)).boundary M) := hne.to_subtype
  have : CompactSpace ((manifoldModel (N + 1)).boundary M) :=
    isCompact_iff_compactSpace.1 (Collaring.isClosed_manifoldBoundary).isCompact
  obtain ⟨κ, ε, εpos, εα, κd, κi, κ0, κγ⟩ :=
    exists_collar_germ (b := N) IP γ hα hK hKp hγ hb
      (fun z z' a b c d e => by
        obtain ⟨h1, h2, h3⟩ := hu z z' a b c d e
        exact ⟨h1, h2, fun s _ => h3 _ _⟩)
  have z00 : (halfLine 0 le_rfl).1 0 < ε := εpos
  have κd0 : ∀ x, IsLocalDiffeomorphAt ((closedModel N).prod (𝓡∂ 1)) (manifoldModel (N + 1)) ∞ κ
      (x, halfLine 0 le_rfl) := fun x => κd _ z00
  have val : ContMDiff (closedModel N) (manifoldModel (N + 1)) ∞
      (Subtype.val : (manifoldModel (N + 1)).boundary M → M) :=
    (Collaring.boundary_isSmoothEmbedding (M := M)).isImmersion.contMDiff
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Θ : P → (Fin j → ℝ) × ℝ → (manifoldModel (N + 1)).boundary M := fun a x =>
    ⟨γ (ψ a x.1, x.2, halfLine 0 le_rfl), h0 _ _⟩
  have rel : ∀ a w θ (s : EuclideanHalfSpace 1), |θ| ≤ ε → s.1 0 < ε →
      κ (Θ a (w, θ), s) = γ (ψ a w, θ, s) := fun a w θ s hθ hs => κγ _ θ s (h0 _ _) hθ hs
  have Θdiffeo : ∀ a (x : (Fin j → ℝ) × ℝ), |x.2| < α0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, (Fin j → ℝ) × ℝ) (closedModel N) ∞ (Θ a) x := by
    intro a x hx
    set ι : (Fin j → ℝ) × ℝ → P × ℝ × EuclideanHalfSpace 1 :=
      fun y => (ψ a y.1, y.2, halfLine 0 le_rfl) with hι
    have ιs : ∀ y : (Fin j → ℝ) × ℝ, ContMDiffAt (𝓘(ℝ, Fin j → ℝ).prod 𝓘(ℝ))
        (IP.prod (𝓘(ℝ).prod (𝓡∂ 1))) ∞ ι y := fun y =>
      ((hψ a y.1).contMDiffAt.comp y contMDiffAt_fst).prodMk
        (contMDiffAt_snd.prodMk contMDiffAt_const)
    have vs : ∀ y : (Fin j → ℝ) × ℝ, |y.2| < α0 → ContMDiffAt
        (𝓘(ℝ, Fin j → ℝ).prod 𝓘(ℝ)) (manifoldModel (N + 1)) ∞ (γ ∘ ι) y := fun y hy =>
      (hγ (ι y) hy (lt_trans z00 εα)).contMDiffAt.comp y (ιs y)
    have Θs : ∀ y : (Fin j → ℝ) × ℝ, |y.2| < α0 → ContMDiffAt
        (𝓘(ℝ, Fin j → ℝ).prod 𝓘(ℝ)) (closedModel N) ∞ (Θ a) y := fun y hy =>
      contMDiffAt_boundary_of_val κ κd0 κ0 (vs y hy)
    have inj : Injective (mfderiv (𝓘(ℝ, Fin j → ℝ).prod 𝓘(ℝ)) (closedModel N) (Θ a) x) := by
      refine injective_mfderiv_of_comp (val.mdifferentiableAt n) ((Θs x hx).mdifferentiableAt n) ?_
      change Injective (mfderiv (𝓘(ℝ, Fin j → ℝ).prod 𝓘(ℝ)) (manifoldModel (N + 1)) (γ ∘ ι) x)
      have hγx := hγ (ι x) hx (lt_trans z00 εα)
      rw [mfderiv_comp x (hγx.contMDiffAt.mdifferentiableAt n) ((ιs x).mdifferentiableAt n)]
      refine (injective_mfderiv_of_localDiffeo hγx).comp ?_
      set π : P × ℝ × EuclideanHalfSpace 1 → P × ℝ := fun z => (z.1, z.2.1) with hπ
      have πs : ContMDiff (IP.prod (𝓘(ℝ).prod (𝓡∂ 1))) (IP.prod 𝓘(ℝ)) ∞ π :=
        contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
      refine injective_mfderiv_of_comp (πs.mdifferentiableAt n) ((ιs x).mdifferentiableAt n) ?_
      refine injective_mfderiv_of_localDiffeo (I := 𝓘(ℝ, Fin j → ℝ).prod 𝓘(ℝ))
        (J := IP.prod 𝓘(ℝ)) (f := π ∘ ι) ?_
      exact Normal.isLocalDiffeomorphAt_prodMap (hψ a x.1)
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph x.2)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    refine isLocalDiffeomorphAt_of_injective_mfderiv (O := {y : (Fin j → ℝ) × ℝ | |y.2| < α0}) ?_
      (isOpen_lt continuous_snd.abs continuous_const) (fun y hy => (Θs y hy).contMDiffWithinAt)
      hx inj
    simp [hj]
  have inB : ∀ q, lower q ∈ (manifoldModel (N + 1)).boundary M := fun q =>
    gluing.union.subset (Or.inl (mem_range_self q))
  have inB' : ∀ q, upper q ∈ (manifoldModel (N + 1)).boundary M := fun q =>
    gluing.union.subset (Or.inr (mem_range_self q))
  have face : ∀ (f : (Fin N → ℝ) → M) (hf : ∀ v, f v ∈ (manifoldModel (N + 1)).boundary M),
      ContMDiff 𝓘(ℝ, Fin N → ℝ) (manifoldModel (N + 1)) ∞ f →
      (∀ v, Injective (mfderiv 𝓘(ℝ, Fin N → ℝ) (manifoldModel (N + 1)) f v)) →
      ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞
        (fun u => (⟨f u, hf u⟩ : (manifoldModel (N + 1)).boundary M)) v := by
    intro f hf fs fi v
    have gs : ContMDiff 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞
        (fun u => (⟨f u, hf u⟩ : (manifoldModel (N + 1)).boundary M)) := fun u =>
      contMDiffAt_boundary_of_val κ κd0 κ0 (fs u)
    refine isLocalDiffeomorphAt_of_injective_mfderiv rfl isOpen_univ gs.contMDiffOn (mem_univ v) ?_
    exact injective_mfderiv_of_comp (val.mdifferentiableAt n) (gs.mdifferentiableAt n) (fi v)
  let D : SeamData N M Y :=
    { lower := lower
      upper := upper
      B := B
      gluing := gluing
      κ := κ
      ε := ε
      εpos := εpos
      κdiffeo := κd
      κinj := κi
      κzero := κ0
      j := j
      hj := hj
      S := P
      Θ := Θ
      Θdiffeo := fun a x hx => Θdiffeo a x (hx.trans εα)
      Θinj := fun a x hx y hy h => by
        have e : γ (ψ a x.1, x.2, halfLine 0 le_rfl) = γ (ψ a y.1, y.2, halfLine 0 le_rfl) :=
          congrArg Subtype.val h
        obtain ⟨h1, -, h3⟩ := hu (ψ a x.1, x.2, halfLine 0 le_rfl) (ψ a y.1, y.2, halfLine 0 le_rfl)
          (lt_trans hx εα) (lt_trans z00 εα) (lt_trans hy εα) (lt_trans z00 εα) e
        exact Prod.ext (hψi a _ _ (h3 0 _)) h1
      fold := fun a w θ hθ h => hfold (ψ a w) θ (hθ.trans εα) h
      cover := fun b hbB => by
        obtain ⟨p, hp⟩ := hcover b hbB
        refine ⟨p, 0, ?_⟩
        change lower b = γ (ψ p 0, 0, halfLine 0 le_rfl)
        rw [hψ0]
        exact hp
      compat := by
        intro a a' w θ w' θ' hθ hθ' h
        have e : γ (ψ a w, θ, halfLine 0 le_rfl) = γ (ψ a' w', θ', halfLine 0 le_rfl) :=
          congrArg Subtype.val h
        obtain ⟨h1, -, h3⟩ := hu (ψ a w, θ, halfLine 0 le_rfl) (ψ a' w', θ', halfLine 0 le_rfl)
          (lt_trans hθ εα) (lt_trans z00 εα) (lt_trans hθ' εα) (lt_trans z00 εα) e
        refine ⟨h1, ?_⟩
        have h00 : |(0 : ℝ)| < α0 := by rwa [abs_zero]
        have hz : Θ a' (w', 0) = Θ a (w, 0) := Subtype.ext (h3 0 _).symm
        have d' := Θdiffeo a' (w', 0) h00
        set inv := d'.localInverse with hinv
        have c1 : ContMDiffAt 𝓘(ℝ, Fin j → ℝ) (closedModel N) ∞ (fun u => Θ a (u, 0)) w :=
          (Θdiffeo a (w, 0) h00).contMDiffAt.comp (f := fun u : Fin j → ℝ => (u, (0 : ℝ))) w
            ((contDiff_id.prodMk contDiff_const).contMDiff w)
        have sm : ContMDiffAt 𝓘(ℝ, Fin j → ℝ) 𝓘(ℝ, (Fin j → ℝ) × ℝ) ∞
            (fun u => inv (Θ a (u, 0))) w := by
          have c := d'.contMDiffAt_localInverse
          rw [hz] at c
          exact c.comp (f := fun u : Fin j → ℝ => Θ a (u, 0)) w c1
        have val0 : inv (Θ a (w, 0)) = (w', 0) := by
          rw [← hz]
          exact d'.localInverse_left_inv d'.localInverse_mem_target
        refine ⟨fun u => (inv (Θ a (u, 0))).1, (sm.contDiffAt).fst, congrArg Prod.fst val0, ?_⟩
        have mem : ∀ᶠ u in 𝓝 w, Θ a' (inv (Θ a (u, 0))) = Θ a (u, 0) := by
          have c : ContinuousAt (fun u => Θ a (u, 0)) w := c1.continuousAt
          have r : ∀ᶠ y in 𝓝 (Θ a' (w', 0)), Θ a' (inv y) = y := d'.localInverse_eventuallyEq_right
          rw [hz] at r
          exact c.eventually r
        have small : ∀ᶠ u in 𝓝 w, |(inv (Θ a (u, 0))).2| < α0 := by
          refine (sm.continuousAt.snd.abs).eventually_lt_const ?_
          change |(inv (Θ a (w, 0))).2| < α0
          rw [val0]
          exact h00
        filter_upwards [mem, small] with u hm hs t ht
        have e' : γ (ψ a' (inv (Θ a (u, 0))).1, (inv (Θ a (u, 0))).2, halfLine 0 le_rfl) =
            γ (ψ a u, 0, halfLine 0 le_rfl) := congrArg Subtype.val hm
        obtain ⟨-, -, k3⟩ := hu (ψ a' (inv (Θ a (u, 0))).1, (inv (Θ a (u, 0))).2,
          halfLine 0 le_rfl) (ψ a u, 0, halfLine 0 le_rfl) hs (lt_trans z00 εα) h00
          (lt_trans z00 εα) e'
        exact Subtype.ext (k3 t _)
      face := fun q hq => by
        obtain ⟨η, hη, hq', il, iu, sl, su, dl, du⟩ := hface q hq
        refine ⟨fun v => ⟨lower (η v), inB _⟩, fun v => ⟨upper (η v), inB' _⟩,
          face (lower ∘ η) (fun v => inB _) sl dl, face (upper ∘ η) (fun v => inB' _) su du,
          fun v v' e => il (congrArg Subtype.val e), fun v v' e => iu (congrArg Subtype.val e),
          η, fun v => ⟨rfl, rfl, hη v⟩, hq'⟩ }
  let := D.chartedSpace
  have := D.isManifold
  have : T2Space D.Space := D.gluing.t2Space
  have : CompactSpace D.Space := Quot.compactSpace
  have : SecondCountableTopology D.Space :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (N + 1) → ℝ) D.Space
  let Φ : P × ℂ → D.Space := fun z =>
    D.pt (γ (z.1, (upperRoot z.2).re, timeLine (upperRoot z.2).im))
  have key : ∀ (a : P) (w : Fin j → ℝ) (z : ℂ), ‖z‖ < ε ^ 2 →
      Φ (ψ a w, z) = D.seamMap a (w, unsquash (ε ^ 2) z) := by
    intro a w z hz
    set r := upperRoot z with hr
    have r2 : r ^ 2 = z := upperRoot_sq z
    have ri : 0 ≤ r.im := upperRoot_im z
    have rn : r.re ^ 2 + r.im ^ 2 < ε ^ 2 := by
      have h : ‖r‖ ^ 2 = ‖z‖ := by rw [← norm_pow, r2]
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      nlinarith
    have hre : |r.re| < ε := abs_lt_of_sq_lt_sq (by nlinarith) εpos.le
    have him : r.im < ε := (abs_lt_of_sq_lt_sq (b := ε) (a := r.im) (by nlinarith) εpos.le
      |> fun h => (le_abs_self _).trans_lt h)
    have f := D.seam_formula a w ri rn
    rw [show (⟨r.re, r.im⟩ : ℂ) = r from rfl, r2] at f
    refine Eq.trans ?_ f.symm
    exact congrArg D.pt (rel a w r.re (timeLine r.im) hre.le
      (by rw [timeLine_coordinate, max_eq_left ri]; exact him)).symm
  refine ⟨D.Space, inferInstance, D.chartedSpace, glueMk lower upper,
    inferInstance, inferInstance, inferInstance, D.isManifold, Quot.mk_surjective,
    D.gluing.glueMk_eq_iff, D.contMDiff_pt, D.injective_mfderiv_pt,
    Φ, ε, εpos, ?_, ?_⟩
  · rintro ⟨p, z⟩ hz
    have d := hψ p 0
    have dp : ψ p 0 = p := hψ0 p
    set inv := d.localInverse with hinv
    have pm : p ∈ inv.source := by
      have h := d.localInverse_mem_source
      rwa [dp] at h
    have ip : inv p = 0 := by
      have h := d.localInverse_left_inv d.localInverse_mem_target
      rwa [dp] at h
    have d1 : IsLocalDiffeomorphAt IP 𝓘(ℝ, Fin j → ℝ) ∞ inv p :=
      inv.isLocalDiffeomorphAt _ _ _ pm
    have d2 := Normal.isLocalDiffeomorphAt_prodMap (y' := z) d1
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z)
    have d3 := D.isLocalDiffeomorphAt_seam p (x := (inv p, z)) hz
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at d3
    have d4 := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (N + 1) → ℝ)) (P := D.Space) d2 d3
    refine isLocalDiffeomorphAt_congr d4 ?_
    have o : ∀ᶠ y : P × ℂ in 𝓝 (p, z), y.1 ∈ inv.source ∧ ‖y.2‖ < ε ^ 2 :=
      (continuous_fst.continuousAt.eventually (inv.open_source.mem_nhds pm)).and
        ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt_const hz)
    filter_upwards [o] with y hy
    have e : ψ p (inv y.1) = y.1 := d.localInverse_right_inv hy.1
    change Φ y = D.seamMap p (inv y.1, unsquash (ε ^ 2) y.2)
    rw [← key p (inv y.1) y.2 hy.2, e]
  · intro p θ s hs h
    have nz : ‖(⟨θ, s⟩ : ℂ) ^ 2‖ < ε ^ 2 := by
      rw [norm_pow, Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]
      exact h
    have k := key p 0 _ nz
    rw [hψ0] at k
    rw [k, D.seam_formula p 0 hs h]
    have hθ : |θ| < ε := abs_lt_of_sq_lt_sq (by nlinarith) εpos.le
    have hs' : s < ε := (le_abs_self _).trans_lt
      (abs_lt_of_sq_lt_sq (b := ε) (a := s) (by nlinarith) εpos.le)
    have r := rel p 0 θ (timeLine s) hθ.le (by rw [timeLine_coordinate, max_eq_left hs]; exact hs')
    rw [hψ0] at r
    have t : timeLine s = halfLine s hs := by
      have e := timeLine_coordinate_self (halfLine s hs)
      exact e
    rw [← t]
    exact congrArg D.pt r

end Novikov.WallSurgery.Tori
