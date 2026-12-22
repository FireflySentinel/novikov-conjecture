module

public import Novikov.StableSmoothing.TorusBase
public import Novikov.SmoothStructure.ProductTheorem.Main
public import Novikov.SmoothStructure.Product.Majorize

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem comap_comapLocal (τ : DiffStructure I N) {L : M → N} (hL : IsLocalHomeomorph L)
    {j : P → M} (hj : IsOpenEmbedding j) (hLj : IsOpenEmbedding (L ∘ j)) :
    (τ.comapLocal L hL).comap j hj = τ.comap (L ∘ j) hLj := by
  refine eq_of_smooth_id ?_ ?_
  · exact smooth_into_comap (f := id) hLj ((smooth_comapLocal τ hL).comp (smooth_comap _ hj))
  · exact smooth_into_comap (f := id) hj
      (smooth_into_comapLocal τ hL hj.continuous (τ.smooth_comap hLj))

theorem eq_of_locally_restrict (σ τ : DiffStructure I M)
    (h : ∀ x : M, ∃ W : Opens M, x ∈ W ∧ σ.restrict W = τ.restrict W) : σ = τ := by
  choose W hx h using h
  exact eq_of_restrict_cover W (fun x => ⟨x,hx x⟩) h

theorem changeModel_comapLocal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (τ : DiffStructure I N) (φ : ModelEquiv I J) {L : M → N} (hL : IsLocalHomeomorph L) :
    (τ.changeModel φ).comapLocal L hL = (τ.comapLocal L hL).changeModel φ := by
  refine eq_of_locally_restrict _ _ fun x => ?_
  obtain ⟨W,hx,hW⟩ := exists_open_embedding_restrict hL x
  refine ⟨W,hx,?_⟩
  rw [restrict_comapLocal _ hL W hW,← changeModel_comap,← restrict_comapLocal τ hL W hW]
  exact changeModel_comap _ _ _

theorem isLocalHomeomorph_prodMap_id {f : M → N} (hf : IsLocalHomeomorph f) (Q : Type*)
    [TopologicalSpace Q] : IsLocalHomeomorph (Prod.map f (id : Q → Q)) := by
  intro x
  obtain ⟨e,hx,he⟩ := hf x.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl Q),⟨hx,mem_univ _⟩,?_⟩
  funext y
  exact Prod.ext (congrFun he y.1) rfl

theorem comapLocal_prod_map_id (σ : DiffStructure I N) (τ : DiffStructure J P) {f : M → N}
    (hf : IsLocalHomeomorph f) (hF : IsLocalHomeomorph (Prod.map f (id : P → P))) :
    (σ.prod τ).comapLocal (Prod.map f id) hF = (σ.comapLocal f hf).prod τ := by
  refine eq_of_smooth_id ?_ ?_
  · refine Smooth.prodMk (f := Prod.fst) (g := Prod.snd) ?_ ?_
    · exact smooth_into_comapLocal σ hf continuous_fst
        ((smooth_fst σ τ).comp (smooth_comapLocal _ hF))
    · exact (smooth_snd σ τ).comp (smooth_comapLocal _ hF)
  · exact smooth_into_comapLocal _ hF continuous_id
      (Smooth.prodMk ((smooth_comapLocal σ hf).comp (smooth_fst _ _)) (smooth_snd _ _))

theorem agreeNear_comapLocal {σ τ : DiffStructure I N} {A : Set N} (h : σ.AgreeNear τ A)
    {f : M → N} (hf : IsLocalHomeomorph f) :
    (σ.comapLocal f hf).AgreeNear (τ.comapLocal f hf) (f ⁻¹' A) := by
  obtain ⟨U,hU,e⟩ := h
  refine ⟨⟨f ⁻¹' U,U.isOpen.preimage hf.continuous⟩,preimage_mono hU,
    restrict_eq_of_forall fun x hx => ?_⟩
  obtain ⟨W,xW,hW⟩ := exists_open_embedding_restrict hf x
  let V : Opens M := W ⊓ ⟨f ⁻¹' U,U.isOpen.preimage hf.continuous⟩
  have hV : IsOpenEmbedding (f ∘ (Subtype.val : V → M)) :=
    hW.comp (Opens.isOpenEmbedding_of_le (inf_le_left : V ≤ W))
  refine ⟨V,⟨xW,hx⟩,?_⟩
  rw [restrict_comapLocal σ hf V hV,restrict_comapLocal τ hf V hV]
  exact comap_eq_of_eq_restrict e hV fun y => y.2.2

theorem exists_concordance_comapLocal [FiniteDimensional ℝ E] {m : ℕ}
    (κ : ModelEquiv I (manifoldModel (m+1))) {σ₀ σ₁ : DiffStructure I N} (Γ : σ₀.Concordance σ₁)
    (cΓ : Γ.IsConditioned) {f : M → N} (hf : IsLocalHomeomorph f) :
    ∃ Γ' : (σ₀.comapLocal f hf).Concordance (σ₁.comapLocal f hf), Γ'.IsConditioned ∧
      ∀ C, Γ.IsRel C → Γ'.IsRel (f ⁻¹' C) := by
  obtain ⟨Γ1,c1,r1⟩ := exists_concordance_changeModel κ Γ cΓ
  have hF := isLocalHomeomorph_prodMap_id hf unitInterval
  let Γ2 := Γ1.comapLocal hf hF
  have near : ∀ {σ : DiffStructure (manifoldModel (m+1)) N} {A : Set (N × unitInterval)},
      Γ1.total.AgreeNear (σ.prod interval) A →
      Γ2.total.AgreeNear ((σ.comapLocal f hf).prod interval) (Prod.map f id ⁻¹' A) := by
    intro σ A h
    have h' := agreeNear_comapLocal h hF
    rwa [comapLocal_prod_map_id σ interval hf hF] at h'
  have c2 : Γ2.IsConditioned := by
    refine isConditioned_of_agreeNear ?_ ?_
    · exact near (agreeNear_of_isConditioned c1 (t₀ := 0) (mem_insert _ _) Γ1.slice_zero)
    · exact near (agreeNear_of_isConditioned c1 (t₀ := 1) (mem_insert_of_mem _ rfl) Γ1.slice_one)
  obtain ⟨Γ3,c3,r3⟩ := exists_concordance_changeModel κ.symm Γ2 c2
  have key (σ : DiffStructure I N) :
      ((σ.changeModel κ).comapLocal f hf).changeModel κ.symm = σ.comapLocal f hf := by
    rw [changeModel_comapLocal,changeModel_symm]
  have cast : ∀ x x' y y' : DiffStructure I M, x = x' → y = y' → ∀ Δ : x.Concordance y,
      Δ.IsConditioned → ∀ P : Set N → Prop, (∀ C, P C → Δ.IsRel (f ⁻¹' C)) →
      ∃ Δ' : x'.Concordance y', Δ'.IsConditioned ∧ ∀ C, P C → Δ'.IsRel (f ⁻¹' C) := by
    rintro x _ y _ rfl rfl Δ h P r
    exact ⟨Δ,h,r⟩
  exact cast _ _ _ _ (key σ₀) (key σ₁) Γ3 c3 Γ.IsRel fun C h =>
    r3 _ (near (r1 C h) |> fun a => by
      have e : Prod.map f (id : unitInterval → _) ⁻¹' (C ×ˢ univ) = (f ⁻¹' C) ×ˢ univ := rfl
      rw [e] at a
      exact a)

theorem exists_isotopy_of_concordance {m : ℕ} (hm : 5 ≤ m) {Y : Type*} [MetricSpace Y]
    [ChartedSpace (ManifoldHalfSpace m) Y] (hb : (manifoldModel m).boundary Y = ∅)
    {σ τ : DiffStructure (manifoldModel m) Y} (Γ : σ.Concordance τ) (cΓ : Γ.IsConditioned)
    {C U : Set Y} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) (rΓ : Γ.IsRel U) :
    ∃ F : unitInterval × Y ≃ₜ unitInterval × Y, (∀ z, (F z).1 = z.1) ∧ (∀ y, F (0,y) = (0,y)) ∧
      (∀ t, ∀ y ∈ C, F (t,y) = (t,y)) ∧
      ∃ κ : Y ≃ₜ Y, (∀ y, F (1,y) = (1,κ y)) ∧ τ.comap κ κ.isOpenEmbedding = σ := by
  have h0 := agreeNear_of_isConditioned cΓ (t₀ := 0) (mem_insert _ _) Γ.slice_zero
  have hΓU : Γ.total.restrict ⟨U ×ˢ univ,hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ,hU.prod isOpen_univ⟩ := by
    obtain ⟨O,hO,e⟩ := rΓ
    exact restrict_eq_of_forall fun _ hy => ⟨O,hO hy,e⟩
  obtain ⟨h,h0',himb,hrel,hresp,hsurj,-⟩ :=
    concordance_implies_isotopy_majorant hm hb Γ h0 (C := C) (U := U) (D := univ) (V := univ)
      hC hU hCU hΓU isClosed_univ isOpen_univ (subset_univ _) (ContinuousMap.const Y 1)
      (fun _ => one_pos)
  obtain ⟨Ho,cat⟩ : (σ.prod interval).IsImbedding Γ.total (h.slice 1) := by
    refine isImbedding_of_near_univ ?_
    rwa [union_univ,univ_prod_univ] at himb
  obtain ⟨Z,Zo,subZ,fixZ⟩ := hrel
  have fZ (t : unitInterval) (z : Y × unitInterval) (hz : z ∈ Z) : h.slice t z = z := by
    rw [fixZ t hz,h0']
    rfl
  have at1 (t : unitInterval) (y : Y) : (h.slice t (y,1)).2 = 1 :=
    (hresp t ⟨mem_univ y,mem_singleton _⟩).2
  have sur1 (t : unitInterval) (y : Y) : ∃ x, h.slice t (x,1) = (y,1) := by
    obtain ⟨z,hz,e⟩ := hsurj t (show (y,(1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _,mem_singleton _⟩)
    have z2 : z.2 = 1 := hz.2
    exact ⟨z.1,by rw [show (z.1,(1 : unitInterval)) = z from Prod.ext rfl z2.symm]; exact e⟩
  have sym1 (t : unitInterval) (y : Y) : ((h.slice t).symm (y,1)).2 = 1 := by
    obtain ⟨x,e⟩ := sur1 t y
    rw [← e,(h.slice t).symm_apply_apply]
  have level (t : unitInterval) (y : Y) : h.slice t (y,1) = ((h.slice t (y,1)).1,1) :=
    Prod.ext rfl (at1 t y)
  have level' (t : unitInterval) (y : Y) :
      (h.slice t).symm (y,1) = (((h.slice t).symm (y,1)).1,1) := Prod.ext rfl (sym1 t y)
  have hc : Continuous fun z : unitInterval × Y => (h.slice z.1 (z.2,1)).1 := by
    change Continuous fun z : unitInterval × Y => (h.toHomeomorph (z.1,(z.2,1))).2.1
    fun_prop
  have hci : Continuous fun z : unitInterval × Y => ((h.slice z.1).symm (z.2,1)).1 := by
    change Continuous fun z : unitInterval × Y => (h.toHomeomorph.symm (z.1,(z.2,1))).2.1
    fun_prop
  have li (t : unitInterval) (y : Y) : ((h.slice t).symm ((h.slice t (y,1)).1,1)).1 = y := by
    rw [← level,(h.slice t).symm_apply_apply]
  have ri (t : unitInterval) (y : Y) : (h.slice t (((h.slice t).symm (y,1)).1,1)).1 = y := by
    rw [← level',(h.slice t).apply_symm_apply]
  let F : unitInterval × Y ≃ₜ unitInterval × Y :=
    { toFun := fun z => (z.1,(h.slice z.1 (z.2,1)).1)
      invFun := fun z => (z.1,((h.slice z.1).symm (z.2,1)).1)
      left_inv := fun z => Prod.ext rfl (li z.1 z.2)
      right_inv := fun z => Prod.ext rfl (ri z.1 z.2)
      continuous_toFun := continuous_fst.prodMk hc
      continuous_invFun := continuous_fst.prodMk hci }
  let κ : Y ≃ₜ Y :=
    { toFun := fun y => (h.slice 1 (y,1)).1
      invFun := fun y => ((h.slice 1).symm (y,1)).1
      left_inv := li 1
      right_inv := ri 1
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨F,fun _ => rfl,fun y => ?_,fun t y hy => ?_,κ,fun _ => rfl,?_⟩
  · refine Prod.ext rfl ?_
    change (h.slice 0 (y,1)).1 = y
    rw [h0']
    rfl
  · refine Prod.ext rfl ?_
    change (h.slice t (y,1)).1 = y
    rw [fZ t (y,1) (subZ (Or.inr ⟨hy,mem_univ _⟩))]
  · have hN : IsOpenEmbedding fun z : (⊤ : Opens (Y × unitInterval)) => h.slice 1 z.1 :=
      Ho.comp (⊤ : Opens (Y × unitInterval)).isOpen.isOpenEmbedding_subtypeVal
    have e : Γ.total.comap _ hN = (σ.prod interval).restrict ⊤ := by
      rw [DiffStructure.restrict,← cat,comap_comp]
      rfl
    have f := face_eq Γ.slice_one (G := h.slice 1) ⊤ hN e κ.isOpenEmbedding (level 1) ⊤
      fun _ _ => trivial
    exact eq_of_restrict_cover (ι := Unit) (fun _ => ⊤) (fun _ => ⟨(),trivial⟩) fun _ => f

end Novikov.DiffStructure

namespace Novikov.StableSmoothing

open Novikov.Cap

theorem exists_torus_base_lift {k n : ℕ} {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace P]
    [LocallyPathConnectedSpace P] (g : C(P,TorusBase k n)) (p0 : P) (z0 : TorusCover k n)
    (h : baseProjection k n z0 = g p0) :
    ∃ G : C(P,TorusCover k n), G p0 = z0 ∧ ∀ p, baseProjection k n (G p) = g p := by
  obtain ⟨T,hT0,hT⟩ := exists_torus_lift (ContinuousMap.snd.comp g) p0 z0.2 (congrArg Prod.snd h)
  refine ⟨⟨fun p => ((g p).1,T p),(continuous_fst.comp g.continuous).prodMk T.continuous⟩,?_,
    fun p => Prod.ext rfl (hT p)⟩
  exact Prod.ext (congrArg Prod.fst h).symm hT0

theorem eq_of_torus_base_lifts {k n : ℕ} {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {G H : A → TorusCover k n} (hG : Continuous G) (hH : Continuous H)
    (h : ∀ a, baseProjection k n (G a) = baseProjection k n (H a)) (a : A) (ha : G a = H a) :
    G = H := by
  have h2 := eq_of_torus_lifts (s := univ) isPreconnected_univ (continuous_snd.comp hG).continuousOn
    (continuous_snd.comp hH).continuousOn (fun b _ => congrArg Prod.snd (h b)) (mem_univ a)
    (congrArg Prod.snd ha)
  funext b
  exact Prod.ext (congrArg Prod.fst (h b) :) (h2 (mem_univ b))

theorem exists_isotopy_lift {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {q : X → M}
    (lift : ∀ (F : unitInterval × M ≃ₜ unitInterval × M), (∀ y, F (0,y) = (0,y)) →
      ∃ G : C(unitInterval × X,X), (∀ x, G (0,x) = x) ∧ ∀ z, q (G z) = (F (z.1,q z.2)).2)
    (uniq : ∀ G H : unitInterval → X, Continuous G → Continuous H → (∀ t, q (G t) = q (H t)) →
      G 0 = H 0 → G = H)
    (F : unitInterval × M ≃ₜ unitInterval × M) (hF : ∀ z, (F z).1 = z.1)
    (hF0 : ∀ y, F (0,y) = (0,y)) :
    ∃ F' : unitInterval × X ≃ₜ unitInterval × X, (∀ z, (F' z).1 = z.1) ∧
      (∀ x, F' (0,x) = (0,x)) ∧ ∀ z, Prod.map id q (F' z) = F (Prod.map id q z) := by
  have hFs (z) : (F.symm z).1 = z.1 := by
    have h := hF (F.symm z)
    rwa [F.apply_symm_apply,eq_comm] at h
  have hFs0 (y) : F.symm (0,y) = (0,y) := F.symm_apply_eq.mpr (hF0 y).symm
  obtain ⟨G,G0,Gq⟩ := lift F hF0
  obtain ⟨G',G0',Gq'⟩ := lift F.symm hFs0
  have hFF (t : unitInterval) (y : M) : (F.symm (t,(F (t,y)).2)).2 = y := by
    have e : (t,(F (t,y)).2) = F (t,y) := Prod.ext (hF (t,y)).symm rfl
    rw [e,F.symm_apply_apply]
  have hFF' (t : unitInterval) (y : M) : (F (t,(F.symm (t,y)).2)).2 = y := by
    have e : (t,(F.symm (t,y)).2) = F.symm (t,y) := Prod.ext (hFs (t,y)).symm rfl
    rw [e,F.apply_symm_apply]
  have left (t : unitInterval) (x : X) : G' (t,G (t,x)) = x := by
    have h := uniq (fun t => G' (t,G (t,x))) (fun _ => x)
      (G'.continuous.comp (continuous_id.prodMk (G.continuous.comp
        (continuous_id.prodMk continuous_const)))) continuous_const (fun s => by
          rw [Gq',Gq]
          exact hFF s (q x)) (by rw [G0,G0'])
    exact congrFun h t
  have right (t : unitInterval) (x : X) : G (t,G' (t,x)) = x := by
    have h := uniq (fun t => G (t,G' (t,x))) (fun _ => x)
      (G.continuous.comp (continuous_id.prodMk (G'.continuous.comp
        (continuous_id.prodMk continuous_const)))) continuous_const (fun s => by
          rw [Gq,Gq']
          exact hFF' s (q x)) (by rw [G0',G0])
    exact congrFun h t
  let F' : unitInterval × X ≃ₜ unitInterval × X :=
    { toFun := fun z => (z.1,G z)
      invFun := fun z => (z.1,G' z)
      left_inv := fun z => Prod.ext rfl (left z.1 z.2)
      right_inv := fun z => Prod.ext rfl (right z.1 z.2)
      continuous_toFun := continuous_fst.prodMk G.continuous
      continuous_invFun := continuous_fst.prodMk G'.continuous }
  refine ⟨F',fun _ => rfl,fun x => Prod.ext rfl (G0 x),fun z => ?_⟩
  exact Prod.ext (show z.1 = _ from (hF (Prod.map id q z)).symm) (Gq z)

theorem exists_alexander_isotopy {k n : ℕ} (ψ : TorusCover k n ≃ₜ TorusCover k n)
    (hid : ∀ z : TorusCover k n, 1 ≤ ‖z.1‖ → ψ z = z) (B : ℝ) (hB : ∀ z, ‖ψ z - z‖ ≤ B) :
    ∃ Ψ : unitInterval × TorusCover k n ≃ₜ unitInterval × TorusCover k n,
      (∀ z, (Ψ z).1 = z.1) ∧ (∀ z, Ψ (0,z) = (0,z)) ∧ (∀ z, Ψ (1,z) = (1,ψ z)) ∧
      ∀ t z, 1 ≤ ‖z.1‖ → Ψ (t,z) = (t,z) := by
  classical
  let f (φ : TorusCover k n ≃ₜ TorusCover k n) (w : unitInterval × TorusCover k n) :
      TorusCover k n :=
    if (w.1:ℝ) = 0 then w.2 else (w.1:ℝ) • φ ((w.1:ℝ)⁻¹ • w.2)
  have f0 (φ : TorusCover k n ≃ₜ TorusCover k n) (t : unitInterval) (z) (ht : (t:ℝ) = 0) :
      f φ (t,z) = z := ite_eq_left ht
  have f1 (φ : TorusCover k n ≃ₜ TorusCover k n) (t : unitInterval) (z) (ht : (t:ℝ) ≠ 0) :
      f φ (t,z) = (t:ℝ) • φ ((t:ℝ)⁻¹ • z) := ite_eq_right ht
  have fc (φ : TorusCover k n ≃ₜ TorusCover k n) (hφ : ∀ z, ‖φ z - z‖ ≤ B) : Continuous (f φ) := by
    have hbound (w : unitInterval × TorusCover k n) : ‖f φ w - w.2‖ ≤ (w.1:ℝ) * B := by
      by_cases h : (w.1:ℝ) = 0
      · rw [show w = (w.1,w.2) from rfl,f0 φ _ _ h,sub_self,norm_zero]
        dsimp only
        rw [h,zero_mul]
      · rw [show w = (w.1,w.2) from rfl,f1 φ _ _ h]
        dsimp only
        have e : (w.1:ℝ) • φ ((w.1:ℝ)⁻¹ • w.2) - w.2 =
            (w.1:ℝ) • (φ ((w.1:ℝ)⁻¹ • w.2) - (w.1:ℝ)⁻¹ • w.2) := by
          rw [smul_sub,smul_inv_smul₀ h]
        rw [e,norm_smul,Real.norm_of_nonneg w.1.2.1]
        exact mul_le_mul_of_nonneg_left (hφ _) w.1.2.1
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have ht : Continuous fun w : unitInterval × TorusCover k n => (w.1:ℝ) :=
      continuous_subtype_val.comp continuous_fst
    by_cases h : (w.1:ℝ) = 0
    · have h1 : Tendsto (fun v => f φ v - v.2) (𝓝 w) (𝓝 0) := by
        refine squeeze_zero_norm hbound ?_
        have h2 : Tendsto (fun v : unitInterval × TorusCover k n => (v.1:ℝ) * B) (𝓝 w)
            (𝓝 ((w.1:ℝ) * B)) := (ht.mul continuous_const).tendsto w
        rwa [h,zero_mul] at h2
      have h3 := h1.add (continuous_snd.tendsto w)
      rw [zero_add] at h3
      have e : f φ w = w.2 := f0 φ _ _ h
      rw [ContinuousAt,e]
      exact h3.congr fun v => sub_add_cancel _ _
    · have h1 : ∀ᶠ v in 𝓝 w, f φ v = (v.1:ℝ) • φ ((v.1:ℝ)⁻¹ • v.2) := by
        filter_upwards [ht.continuousAt.eventually_ne h] with v hv
        exact f1 φ _ _ hv
      have h2 : ContinuousAt (fun v : unitInterval × TorusCover k n =>
          (v.1:ℝ) • φ ((v.1:ℝ)⁻¹ • v.2)) w :=
        ht.continuousAt.smul (φ.continuous.continuousAt.comp
          ((ht.continuousAt.inv₀ h).smul continuous_snd.continuousAt))
      exact h2.congr (h1.mono fun _ e => e.symm)
  have hBs (z) : ‖ψ.symm z - z‖ ≤ B := by
    have h := hB (ψ.symm z)
    rwa [ψ.apply_symm_apply,norm_sub_rev] at h
  have inv (φ χ : TorusCover k n ≃ₜ TorusCover k n) (h : ∀ z, χ (φ z) = z)
      (t : unitInterval) (z) : f χ (t,f φ (t,z)) = z := by
    by_cases ht : (t:ℝ) = 0
    · rw [f0 φ t z ht,f0 χ t z ht]
    · rw [f1 φ t z ht,f1 χ _ _ ht,inv_smul_smul₀ ht,h,smul_inv_smul₀ ht]
  let Ψ : unitInterval × TorusCover k n ≃ₜ unitInterval × TorusCover k n :=
    { toFun := fun w => (w.1,f ψ w)
      invFun := fun w => (w.1,f ψ.symm w)
      left_inv := fun w => Prod.ext rfl (inv ψ ψ.symm ψ.symm_apply_apply w.1 w.2)
      right_inv := fun w => Prod.ext rfl (inv ψ.symm ψ ψ.apply_symm_apply w.1 w.2)
      continuous_toFun := continuous_fst.prodMk (fc ψ hB)
      continuous_invFun := continuous_fst.prodMk (fc ψ.symm hBs) }
  refine ⟨Ψ,fun _ => rfl,fun z => Prod.ext rfl (f0 ψ 0 z rfl),fun z => ?_,fun t z hz => ?_⟩
  · refine Prod.ext rfl ?_
    change f ψ (1,z) = ψ z
    rw [f1 ψ 1 z (by simp)]
    simp
  · refine Prod.ext rfl ?_
    change f ψ (t,z) = z
    by_cases ht : (t:ℝ) = 0
    · exact f0 ψ t z ht
    have ht0 : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have h : 1 ≤ ‖((t:ℝ)⁻¹ • z).1‖ := by
      change 1 ≤ ‖(t:ℝ)⁻¹ • z.1‖
      rw [norm_smul,norm_inv,Real.norm_of_nonneg ht0.le]
      exact le_trans hz (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ ht0).mpr t.2.2))
    rw [f1 ψ t z ht,hid _ h,smul_inv_smul₀ ht]

end Novikov.StableSmoothing
