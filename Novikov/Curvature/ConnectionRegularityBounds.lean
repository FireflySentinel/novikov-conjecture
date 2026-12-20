module

public import Novikov.Curvature.ConnectionKernelIdentity
public import Novikov.Curvature.MotionCoordinateJets

@[expose] public section

open Finset Set Filter Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directionalJets_neg (l : List E) (f : E→ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    directionalJets l (fun x=>-f x) x = -directionalJets l f x := by
  simpa using directionalJets_const_mul l (-1) f hf x

theorem directionalJets_sub (l : List E) (f g : E→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    directionalJets l (fun x=>f x-g x) x = directionalJets l f x-directionalJets l g x := by
  simp only [sub_eq_add_neg]
  rw [directionalJets_add l f (fun x=>-g x) hf hg.neg]
  dsimp only
  rw [directionalJets_neg l g hg]

theorem directionalJets_zero (l : List E) (x : E) : directionalJets l (fun _ : E => (0:ℝ)) x=0 := by
  rw [directionalJets_eq_iterated l _ contDiff_const,iteratedFDeriv_fun_zero]
  rfl

theorem directionalJets_zero_direction (l : List E) (f : E→ℝ) (x : E) (h : 0∈l) : directionalJets l f x=0 := by
  induction l generalizing f with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with h|h
    · subst a
      have he : directionalDerivative (0:E) f = fun _=>0 := by funext x; unfold directionalDerivative; exact map_zero _
      rw [directionalJets,he,directionalJets_zero]
    · exact ih _ h

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

namespace CurvatureParameters

omit [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem directionalPair_smooth (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G) (τ : Set.Icc (0:ℝ) 1) (a u : Option (Fin d→ℝ)) :
    ContDiff ℝ ∞ (fun v : Fin d→ℝ =>p.directionalPair b v τ a u) := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  exact chartDirectionalPairIntegral_smooth _ _ _ _ _ _ _ p.L_pos p.n_pos p.rho_pos p.rho_bound _ p.last_bound _ _ τ hτ a u

omit [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem coeff_cutCoordinates (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (i : Fin d) :
    p.coeff τ d b (cutCoordinates v) (i.val:ℤ)=p.theta b v τ i := by
  unfold coeff
  rw [dite_eq_left (show 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ) < (d:ℤ) from ⟨by positivity,by exact_mod_cast i.isLt⟩)]
  have he : (fun k : Fin d=>cutCoordinates v (k.val:ℤ))=v := funext (cutCoordinates_axis v)
  rw [he]
  congr

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem directionalPair_formJet_bound (p : CurvatureParameters G) (C : ℝ) (hC : 0≤C) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (l : List (Fin d→ℝ))
    (hb : ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
      (∀ x∈u,x∈Set.range (@chartMotionDirection d)) → |directionalJets l (fun v : Fin d→ℝ =>p.directionalPair b v τ a u) v|≤C)
    (I : Finset ℤ) :
    |directionalJets l (fun v : Fin d→ℝ =>(p.connection τ).form d b (cutCoordinates v) I) v|≤2*C := by
  by_cases hI : I⊆chartAxes d
  · by_cases hc : I.card=1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      have hi := Finset.mem_Ico.mp (hI (Finset.mem_singleton_self i))
      let j : Fin d := ⟨i.toNat,by omega⟩
      have hj : (j.val:ℤ)=i := by dsimp [j]; omega
      have he : (fun v : Fin d→ℝ =>(p.connection τ).form d b (cutCoordinates v) {(j.val:ℤ)}) = fun v : Fin d→ℝ =>-p.directionalPair b v τ (some (cutBasis j)) none := by
        funext v
        change Gr.oneForm (p.coeff τ d b (cutCoordinates v)) {(j.val:ℤ)} = _
        rw [Gr.oneForm_singleton,p.coeff_cutCoordinates τ b v,p.theta_directionalPair]
      rw [←hj,he,directionalJets_neg _ _ (p.directionalPair_smooth b τ _ _),abs_neg]
      exact (hb _ _ (fun x hx=>by simp at hx; subst x; exact ⟨Sum.inl j,rfl⟩) (by simp)).trans (by linarith)
    · have he : (fun v : Fin d→ℝ =>(p.connection τ).form d b (cutCoordinates v) I) = fun _=>0 := by
        funext v
        exact Gr.oneForm_of_card_ne _ hc
      rw [he,directionalJets_zero,abs_zero]; linarith
  · have he := funext fun v : Fin d→ℝ=>p.connection_finiteAxes τ d b (cutCoordinates v) I hI
    rw [he,directionalJets_zero,abs_zero]; linarith

theorem directionalPair_curvatureJet_bound (p : CurvatureParameters G) (C : ℝ) (hC : 0≤C) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (l : List (Fin d→ℝ))
    (hb : ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
      (∀ x∈u,x∈Set.range (@chartMotionDirection d)) → |directionalJets l (fun v : Fin d→ℝ =>p.directionalPair b v τ a u) v|≤C)
    (I : Finset ℤ) :
    |directionalJets l (fun v : Fin d→ℝ =>Gr.d ((p.connection τ).form d b) (cutCoordinates v) I) v|≤2*C := by
  by_cases hI : I⊆chartAxes d
  · by_cases hc : I.card=2
    · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
      have hp (i j : ℤ) (hij : i<j) (hi : i∈chartAxes d) (hj : j∈chartAxes d) :
          |directionalJets l (fun v : Fin d→ℝ =>Gr.d ((p.connection τ).form d b) (cutCoordinates v) {i,j}) v|≤2*C := by
        let i' : Fin d := ⟨i.toNat,by have := Finset.mem_Ico.mp hi; omega⟩
        let j' : Fin d := ⟨j.toNat,by have := Finset.mem_Ico.mp hj; omega⟩
        have hi' : (i'.val:ℤ)=i := by have := Finset.mem_Ico.mp hi; dsimp [i']; omega
        have hj' : (j'.val:ℤ)=j := by have := Finset.mem_Ico.mp hj; dsimp [j']; omega
        have hij' : i' < j' := by change i'.val < j'.val; exact_mod_cast (by rwa [hi',hj'] : (i'.val:ℤ) < (j'.val:ℤ))
        have he' : (fun v : Fin d→ℝ =>Gr.d ((p.connection τ).form d b) (cutCoordinates v) {(i'.val:ℤ),(j'.val:ℤ)}) =
            fun v : Fin d→ℝ =>p.curvaturePairEntry τ b (cutCoordinates v) i' j' := funext fun v : Fin d→ℝ =>p.connection_curvature_entry τ b (cutCoordinates v) i' j' hij'
        have he'' : (fun v : Fin d→ℝ =>p.curvaturePairEntry τ b (cutCoordinates v) i' j') =
            fun v : Fin d→ℝ =>p.directionalPair b v τ (some (cutBasis i')) (some (cutBasis j'))-p.directionalPair b v τ (some (cutBasis j')) (some (cutBasis i')) := by
          funext v; rw [p.curvatureEntry_directionalPair]; simp only [cutCoordinates_axis]
        rw [←hi',←hj',he',he'',directionalJets_sub _ _ _ (p.directionalPair_smooth b τ _ _) (p.directionalPair_smooth b τ _ _)]
        have hsome (i : Fin d) : ∀ x∈some (cutBasis i),x∈Set.range (@chartMotionDirection d) := fun x hx=>by simp at hx; subst x; exact ⟨Sum.inl i,rfl⟩
        let X := directionalJets l (fun v=>p.directionalPair b v τ (some (cutBasis i')) (some (cutBasis j'))) v
        let Y := directionalJets l (fun v=>p.directionalPair b v τ (some (cutBasis j')) (some (cutBasis i'))) v
        have h₁ : |X|≤C := hb _ _ (hsome i') (hsome j')
        have h₂ : |Y|≤C := hb _ _ (hsome j') (hsome i')
        change |X-Y|≤_
        exact (show |X-Y|≤|X|+|Y| by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le X 0 Y).trans (by linarith)
      rcases lt_or_gt_of_ne hij with h|h
      · exact hp i j h (hI (by simp)) (hI (by simp))
      · rw [Finset.pair_comm]; exact hp j i h (hI (by simp)) (hI (by simp))
    · have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
      have he : (fun v : Fin d→ℝ =>Gr.d ((p.connection τ).form d b) (cutCoordinates v) I) = fun _=>0 := by
        funext v
        change Gr.d (fun w=>Gr.oneForm (p.coeff τ d b w)) _ I = _
        rw [Gr.d_oneForm (fun i=>(p.coeff_smooth hτ d b i).of_le (by simp)),Gr.twoForm_of_card_ne _ hc]
      rw [he,directionalJets_zero,abs_zero]; linarith
  · have he := funext fun v : Fin d→ℝ=>chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) d b (cutCoordinates v) I hI
    rw [he,directionalJets_zero,abs_zero]; linarith

theorem directionalPair_motionThetaJet_bound (p : CurvatureParameters G) (C : ℝ) (hC : 0≤C) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (l : List (Fin d→ℝ))
    (hb : ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
      (∀ x∈u,x∈Set.range (@chartMotionDirection d)) → |directionalJets l (fun v : Fin d→ℝ =>p.directionalPair b v τ a u) v|≤C)
    (I : Finset ℤ) :
    |directionalJets l (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) ((p.connection τ).form d b (cutCoordinates v))) I) v|≤2*C := by
  by_cases hI : I=∅
  · subst I
    have he : (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) ((p.connection τ).form d b (cutCoordinates v))) ∅) =
        fun v : Fin d→ℝ =>-p.directionalPair b v τ (some cutMotion) none := by
      funext v
      rw [p.connection_theta_motion_directionalPair]
      simp only [cutCoordinates_axis]
    rw [he,directionalJets_neg _ _ (p.directionalPair_smooth b τ _ _),abs_neg]
    exact (hb _ _ (fun x hx=>by simp at hx; subst x; exact ⟨Sum.inr (),rfl⟩) (by simp)).trans (by linarith)
  · have he : (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) ((p.connection τ).form d b (cutCoordinates v))) I) = fun _=>0 := by
      funext v
      rw [Gr.interior_apply,Gr.sum_apply]
      have hz : (∑ i∈chartAxes d,Gr.ins i ((p.connection τ).form d b (cutCoordinates v)) I)=0 := by
        refine Finset.sum_eq_zero fun i _=>?_
        rw [Gr.ins_apply]
        split_ifs with hi
        · rfl
        · change _ • Gr.oneForm (p.coeff τ d b (cutCoordinates v)) (insert i I)=0
          rw [Gr.oneForm_of_card_ne,smul_zero]
          rw [Finset.card_insert_of_notMem hi]
          exact fun h=>hI (Finset.card_eq_zero.mp (by omega : I.card=0))
      rw [hz,neg_zero]
    rw [he,directionalJets_zero,abs_zero]; linarith

theorem directionalPair_motionCurvatureJet_bound (p : CurvatureParameters G) (C : ℝ) (hC : 0≤C) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : Set.Icc (0:ℝ) 1) (l : List (Fin d→ℝ))
    (hb : ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
      (∀ x∈u,x∈Set.range (@chartMotionDirection d)) → |directionalJets l (fun v : Fin d→ℝ =>p.directionalPair b v τ a u) v|≤C)
    (I : Finset ℤ) :
    |directionalJets l (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (cutCoordinates v))) I) v|≤2*C := by
  by_cases hI : I⊆chartAxes d
  · by_cases hc : I.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
      have hi := Finset.mem_Ico.mp (hI (Finset.mem_singleton_self i))
      let j : Fin d := ⟨i.toNat,by omega⟩
      have hj : (j.val:ℤ)=i := by dsimp [j]; omega
      have he : (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (cutCoordinates v))) {(j.val:ℤ)}) =
          fun v : Fin d→ℝ =>p.directionalPair b v τ (some cutMotion) (some (cutBasis j))-p.directionalPair b v τ (some (cutBasis j)) (some cutMotion) := by
        funext v
        rw [p.connection_curvature_beta_directionalPair τ b (cutCoordinates v) j]
        simp only [cutCoordinates_axis]
      rw [←hj,he,directionalJets_sub _ _ _ (p.directionalPair_smooth b τ _ _) (p.directionalPair_smooth b τ _ _)]
      have hsome : ∀ x∈some (cutBasis j),x∈Set.range (@chartMotionDirection d) := fun x hx=>by simp at hx; subst x; exact ⟨Sum.inl j,rfl⟩
      have hm : ∀ x∈some (cutMotion : Fin d→ℝ),x∈Set.range (@chartMotionDirection d) := fun x hx=>by simp at hx; subst x; exact ⟨Sum.inr (),rfl⟩
      let X := directionalJets l (fun v=>p.directionalPair b v τ (some cutMotion) (some (cutBasis j))) v
      let Y := directionalJets l (fun v=>p.directionalPair b v τ (some (cutBasis j)) (some cutMotion)) v
      have h₁ : |X|≤C := hb _ _ hm hsome
      have h₂ : |Y|≤C := hb _ _ hsome hm
      change |X-Y|≤_
      exact (show |X-Y|≤|X|+|Y| by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le X 0 Y).trans (by linarith)
    · have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
      have he : (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (cutCoordinates v))) I) = fun _=>0 := by
        funext v
        rw [Gr.interior_apply,Gr.sum_apply]
        have hz : (∑ i∈chartAxes d,Gr.ins i (Gr.d ((p.connection τ).form d b) (cutCoordinates v)) I)=0 := by
          refine Finset.sum_eq_zero fun i _=>?_
          rw [Gr.ins_apply]
          split_ifs with hi
          · rfl
          · change _ • (Gr.d (fun w=>Gr.oneForm (p.coeff τ d b w)) (cutCoordinates v)) (insert i I)=0
            rw [Gr.d_oneForm (fun i=>(p.coeff_smooth hτ d b i).of_le (by simp)),Gr.twoForm_of_card_ne,smul_zero]
            rw [Finset.card_insert_of_notMem hi]; omega
        rw [hz,neg_zero]
      rw [he,directionalJets_zero,abs_zero]; linarith
  · have he : (fun v : Fin d→ℝ =>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (cutCoordinates v))) I) = fun _=>0 := by
      funext v
      rw [supportedOn_interior (fun J hJ=>chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) d b (cutCoordinates v) J hJ) _ I hI,neg_zero]
    rw [he,directionalJets_zero,abs_zero]; linarith

end CurvatureParameters
end
end Novikov
