module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

universe u

namespace HodgeAtoms

/-- The product of the weighted local coordinates embeds `T` into the product of the
spaces `ℝ × ℝ^{d i}`. -/
@[blueprint "product_of_weights_embedding"]
theorem isEmbedding_product_of_weights_embedding
    {T : Type u} [TopologicalSpace T]
    (k : ℕ)
    (weights : Fin k → ContinuousMap T ℝ)
    (hcover : ∀ x : T, ∃ i, weights i x ≠ 0)
    {d : Fin k → ℕ}
    (localEmbeddings : (i : Fin k) → {x : T // weights i x ≠ 0} →
      EuclideanSpace ℝ (Fin (d i)))
    (hlocalEmbeddings : ∀ i, Topology.IsEmbedding (localEmbeddings i)) :
    Topology.IsEmbedding (fun x : T => fun i : Fin k =>
      if hx : weights i x ≠ 0 then
        (weights i x, weights i x •
          (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
            (fun j : Fin (d i) => Real.arctan (localEmbeddings i ⟨x, hx⟩ j)))
      else (0, 0)) := by
  classical
  set g : T → (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) := fun x i =>
    if hx : weights i x ≠ 0 then
      (weights i x, weights i x •
        (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
          (fun j : Fin (d i) => Real.arctan (localEmbeddings i ⟨x, hx⟩ j)))
    else (0, 0) with hg_def
  set G : (i : Fin k) → T → ℝ × EuclideanSpace ℝ (Fin (d i)) := fun i x => g x i with hG_def
  have hg_unfold : ∀ x i, g x i =
      (if hx : weights i x ≠ 0 then
        (weights i x, weights i x •
          (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
            (fun j : Fin (d i) => Real.arctan (localEmbeddings i ⟨x, hx⟩ j)))
      else (0, 0)) := by
    intro x i
    rw [hg_def]
  have hG_ne : ∀ (i : Fin k) (x : T) (hx : weights i x ≠ 0),
      G i x = (weights i x, weights i x •
        (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
          (fun j : Fin (d i) => Real.arctan (localEmbeddings i ⟨x, hx⟩ j))) := by
    intro i x hx
    have h1 : G i x = g x i := rfl
    rw [h1, hg_unfold, dif_pos hx]
  have hG_eq : ∀ (i : Fin k) (x : T) (hx : weights i x = 0), G i x = (0, 0) := by
    intro i x hx
    have h1 : G i x = g x i := rfl
    rw [h1, hg_unfold, dif_neg (fun h => h hx)]
  have hG_fst : ∀ i x, (G i x).1 = weights i x := by
    intro i x
    by_cases hx : weights i x = 0
    · rw [hG_eq i x hx]
      simp [hx]
    · rw [hG_ne i x hx]
  have hcoord : ∀ (i : Fin k) (x : T) (hx : weights i x ≠ 0) (j : Fin (d i)),
      (G i x).2 j = weights i x * Real.arctan (localEmbeddings i ⟨x, hx⟩ j) := by
    intro i x hx j
    rw [hG_ne i x hx]
    simp [PiLp.smul_apply, smul_eq_mul]
  have hcoord0 : ∀ (i : Fin k) (x : T) (hx : weights i x = 0) (j : Fin (d i)),
      (G i x).2 j = 0 := by
    intro i x hx j
    rw [hG_eq i x hx]
    simp
  have hbound : ∀ (i : Fin k) (x : T) (j : Fin (d i)),
      |(G i x).2 j| ≤ (Real.pi / 2) * |weights i x| := by
    intro i x j
    by_cases hx : weights i x = 0
    · rw [hcoord0 i x hx j, hx]
      simp
    · have habs : |Real.arctan (localEmbeddings i ⟨x, hx⟩ j)| ≤ Real.pi / 2 :=
        le_of_lt (abs_lt.mpr (Real.arctan_mem_Ioo _))
      rw [hcoord i x hx j, abs_mul]
      calc |weights i x| * |Real.arctan (localEmbeddings i ⟨x, hx⟩ j)|
          ≤ |weights i x| * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = (Real.pi / 2) * |weights i x| := by ring
  have hinj : Function.Injective g := by
    intro x y hxy
    obtain ⟨i0, hi0⟩ := hcover x
    have hgi : g x i0 = g y i0 := congrFun hxy i0
    have hfi : (G i0 x).1 = (G i0 y).1 := congrArg Prod.fst hgi
    have hsv : (G i0 x).2 = (G i0 y).2 := congrArg Prod.snd hgi
    have hw_eq : weights i0 x = weights i0 y := by
      rw [← hG_fst i0 x, ← hG_fst i0 y]
      exact hfi
    have hy0 : weights i0 y ≠ 0 := by
      rw [← hw_eq]
      exact hi0
    have hcoord_eq : ∀ j : Fin (d i0),
        Real.arctan (localEmbeddings i0 ⟨x, hi0⟩ j) =
          Real.arctan (localEmbeddings i0 ⟨y, hy0⟩ j) := by
      intro j
      have h1 := hcoord i0 x hi0 j
      have h2 := hcoord i0 y hy0 j
      have h3 : (G i0 x).2 j = (G i0 y).2 j := by rw [hsv]
      apply mul_left_cancel₀ hi0
      rw [← h1, h3, h2, ← hw_eq]
    have h_euc_eq : (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ))
        (localEmbeddings i0 ⟨x, hi0⟩) =
        (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)) (localEmbeddings i0 ⟨y, hy0⟩) :=
      funext (fun j => Real.arctan_injective (hcoord_eq j))
    have h_euc : localEmbeddings i0 ⟨x, hi0⟩ = localEmbeddings i0 ⟨y, hy0⟩ := by
      have h := congrArg (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)).symm h_euc_eq
      simpa [ContinuousLinearEquiv.symm_apply_apply] using h
    have hsub : (⟨x, hi0⟩ : {x : T // weights i0 x ≠ 0}) = ⟨y, hy0⟩ :=
      (hlocalEmbeddings i0).injective h_euc
    exact congrArg Subtype.val hsub
  have hcont_coord : ∀ (i : Fin k) (j : Fin (d i)),
      Continuous (fun v : EuclideanSpace ℝ (Fin (d i)) => v j) := by
    intro i j
    exact (continuous_apply j).comp (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).continuous
  have hcont_G : ∀ i, Continuous (G i) := by
    intro i
    have hHcont : Continuous (fun x => (G i x).2) := by
      rw [continuous_iff_continuousAt]
      intro x0
      by_cases hx0 : weights i x0 = 0
      · have hf0 : (G i x0).2 = 0 := by
          rw [hG_eq i x0 hx0]
        have htopi : Filter.Tendsto
            (fun x => (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)) ((G i x).2))
            (nhds x0) (nhds 0) := by
          rw [tendsto_pi_nhds]
          intro j
          show Filter.Tendsto (fun x => (G i x).2 j) (nhds x0) (nhds 0)
          have hlow : Filter.Tendsto (fun x => -((Real.pi / 2) * |weights i x|))
              (nhds x0) (nhds 0) := by
            have hcont : Continuous (fun x => -((Real.pi / 2) * |weights i x|)) :=
              (continuous_const.mul (continuous_abs.comp (weights i).continuous)).neg
            have ht : Filter.Tendsto (fun x => -((Real.pi / 2) * |weights i x|)) (nhds x0)
                (nhds (-((Real.pi / 2) * |weights i x0|))) :=
              hcont.continuousAt
            simpa [hx0] using ht
          have hhigh : Filter.Tendsto (fun x => (Real.pi / 2) * |weights i x|)
              (nhds x0) (nhds 0) := by
            have hcont : Continuous (fun x => (Real.pi / 2) * |weights i x|) :=
              continuous_const.mul (continuous_abs.comp (weights i).continuous)
            have ht : Filter.Tendsto (fun x => (Real.pi / 2) * |weights i x|) (nhds x0)
                (nhds ((Real.pi / 2) * |weights i x0|)) :=
              hcont.continuousAt
            simpa [hx0] using ht
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
            (Filter.Eventually.of_forall (fun x => (abs_le.mp (hbound i x j)).1))
            (Filter.Eventually.of_forall (fun x => (abs_le.mp (hbound i x j)).2))
        have htsymm : Filter.Tendsto
            (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
            (nhds (0 : Fin (d i) → ℝ)) (nhds (0 : EuclideanSpace ℝ (Fin (d i)))) := by
          have h : Filter.Tendsto (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
              (nhds (0 : Fin (d i) → ℝ))
              (nhds ((EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm 0)) :=
            (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm.continuous.continuousAt
          simpa using h
        have hcomp := htsymm.comp htopi
        have heq : ((EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm ∘
            (fun x => (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)) ((G i x).2))) =
            (fun x => (G i x).2) := by
          funext x
          simp [ContinuousLinearEquiv.symm_apply_apply]
        rw [heq] at hcomp
        have hAt : Filter.Tendsto (fun x => (G i x).2) (nhds x0)
            (nhds ((fun x => (G i x).2) x0)) := by
          rw [show ((fun x => (G i x).2) x0) = 0 from hf0]
          exact hcomp
        exact hAt
      · have hne : weights i x0 ≠ 0 := hx0
        have hUopen : IsOpen {x : T | weights i x ≠ 0} := by
          have h0 : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
          exact h0.preimage (weights i).continuous
        have hx0U : x0 ∈ {x : T | weights i x ≠ 0} := hne
        have hUmem : {x : T | weights i x ≠ 0} ∈ nhds x0 := hUopen.mem_nhds hx0U
        have hOn : ContinuousOn (fun x => (G i x).2) {x : T | weights i x ≠ 0} := by
          have he : Continuous (localEmbeddings i) := (hlocalEmbeddings i).continuous
          have hw : Continuous (fun y : {x : T // weights i x ≠ 0} => weights i y.val) :=
            (weights i).continuous.comp continuous_subtype_val
          have hpi : Continuous (fun y : {x : T // weights i x ≠ 0} =>
              (fun j : Fin (d i) => Real.arctan (localEmbeddings i y j))) := by
            apply continuous_pi
            intro j
            exact Real.continuous_arctan.comp ((hcont_coord i j).comp he)
          have ha : Continuous (fun y : {x : T // weights i x ≠ 0} =>
              (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
                (fun j : Fin (d i) => Real.arctan (localEmbeddings i y j))) :=
            (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm.continuous.comp hpi
          have hsmul : Continuous (fun y : {x : T // weights i x ≠ 0} =>
              weights i y.val • ((EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
                (fun j : Fin (d i) => Real.arctan (localEmbeddings i y j)))) :=
            hw.smul ha
          have heq : (fun y : {x : T // weights i x ≠ 0} => (G i y.val).2) =
              (fun y : {x : T // weights i x ≠ 0} =>
                weights i y.val • ((EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
                  (fun j : Fin (d i) => Real.arctan (localEmbeddings i y j)))) := by
            funext y
            exact congrArg Prod.snd (hG_ne i y.val y.property)
          have hrest : Continuous (fun y : {x : T // weights i x ≠ 0} => (G i y.val).2) := by
            rw [heq]
            exact hsmul
          exact continuousOn_iff_continuous_restrict.mpr hrest
        exact hOn.continuousAt hUmem
    have hGpair : (G i) = (fun x => (weights i x, (G i x).2)) := by
      funext x
      rw [Prod.ext_iff]
      exact ⟨hG_fst i x, rfl⟩
    rw [hGpair]
    exact (weights i).continuous.prodMk hHcont
  have hcont_g : Continuous g := by
    apply continuous_pi
    intro i
    exact hcont_G i
  have hbound_lt : ∀ (i : Fin k) (x : T) (hx : weights i x ≠ 0) (j : Fin (d i)),
      |(G i x).2 j| < (Real.pi / 2) * |weights i x| := by
    intro i x hx j
    have habs : |Real.arctan (localEmbeddings i ⟨x, hx⟩ j)| < Real.pi / 2 :=
      abs_lt.mpr (Real.arctan_mem_Ioo _)
    have hpos : (0 : ℝ) < |weights i x| := abs_pos.mpr hx
    rw [hcoord i x hx j, abs_mul]
    calc |weights i x| * |Real.arctan (localEmbeddings i ⟨x, hx⟩ j)|
        < |weights i x| * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left habs hpos
      _ = (Real.pi / 2) * |weights i x| := by ring
  have hind : Topology.IsInducing g := by
    rw [Topology.isInducing_iff_nhds]
    intro x0
    obtain ⟨i0, hi0⟩ := hcover x0
    apply le_antisymm
    · intro s hs
      rw [Filter.mem_comap] at hs
      obtain ⟨t, htmem, htsub⟩ := hs
      have htendsto : Filter.Tendsto g (nhds x0) (nhds (g x0)) := hcont_g.continuousAt
      have hpre : g ⁻¹' t ∈ nhds x0 := Filter.mem_map.mp (htendsto htmem)
      exact Filter.mem_of_superset hpre htsub
    · intro s hs
      obtain ⟨V, hVs, hVopen, hx0V⟩ := mem_nhds_iff.mp hs
      have hval : Filter.Tendsto (Subtype.val : {x : T // weights i0 x ≠ 0} → T)
          (nhds (⟨x0, hi0⟩ : {x : T // weights i0 x ≠ 0})) (nhds x0) :=
        continuous_subtype_val.continuousAt
      have hs_sub : (Subtype.val ⁻¹' V : Set {x : T // weights i0 x ≠ 0}) ∈
          nhds (⟨x0, hi0⟩ : {x : T // weights i0 x ≠ 0}) :=
        Filter.mem_map.mp (hval (hVopen.mem_nhds hx0V))
      have h_ind_e : Topology.IsInducing (localEmbeddings i0) :=
        (hlocalEmbeddings i0).isInducing
      have h_nhds_e := (Topology.isInducing_iff_nhds.mp h_ind_e)
        (⟨x0, hi0⟩ : {x : T // weights i0 x ≠ 0})
      rw [h_nhds_e] at hs_sub
      rw [Filter.mem_comap] at hs_sub
      obtain ⟨O, hOmem, hpre_e⟩ := hs_sub
      obtain ⟨Oopen, hOsub, hOopen_open, hOopen_mem⟩ := mem_nhds_iff.mp hOmem
      have hpre_e_open : (localEmbeddings i0) ⁻¹' Oopen ⊆
          (Subtype.val ⁻¹' V : Set {x : T // weights i0 x ≠ 0}) := by
        intro z hz
        have hz2 : localEmbeddings i0 z ∈ Oopen := hz
        have hz3 : localEmbeddings i0 z ∈ O := hOsub hz2
        have hz4 : z ∈ (localEmbeddings i0) ⁻¹' O := hz3
        exact hpre_e hz4
      set ψ := (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) =>
        (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)).symm
          (fun j : Fin (d i0) => Real.tan ((p.2 j) / p.1))) with hψ_def
      have hψ_apply : ∀ p : ℝ × EuclideanSpace ℝ (Fin (d i0)),
          ψ p = (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)).symm
            (fun j : Fin (d i0) => Real.tan ((p.2 j) / p.1)) := by
        intro p
        rw [hψ_def]
      have hCopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
          p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} := by
        have hF1 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) | p.1 ≠ 0} := by
          have h0 : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
          exact h0.preimage continuous_fst
        have hFj : ∀ j : Fin (d i0),
            IsOpen {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
              |p.2 j| < (Real.pi / 2) * |p.1|} := by
          intro j
          have hf : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) =>
              |p.2 j| - (Real.pi / 2) * |p.1|) := by
            apply Continuous.sub
            · exact continuous_abs.comp ((hcont_coord i0 j).comp continuous_snd)
            · exact continuous_const.mul (continuous_abs.comp continuous_fst)
          have hset : {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
              |p.2 j| < (Real.pi / 2) * |p.1|} =
              (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) =>
                |p.2 j| - (Real.pi / 2) * |p.1|) ⁻¹' Set.Iio (0 : ℝ) := by
            ext p
            simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio]
            rw [sub_lt_zero]
          rw [hset]
          exact isOpen_Iio.preimage hf
        have hCeq : {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} =
            {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) | p.1 ≠ 0} ∩
              ⋂ j : Fin (d i0), {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
                |p.2 j| < (Real.pi / 2) * |p.1|} := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        rw [hCeq]
        exact hF1.inter (isOpen_iInter_of_finite (fun j => hFj j))
      have hψ_cont : ∀ p : ℝ × EuclideanSpace ℝ (Fin (d i0)),
          p.1 ≠ 0 → (∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|) →
          ContinuousAt ψ p := by
        intro p hp1 hpC
        have hpi_at : ContinuousAt
            (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) =>
              (fun j : Fin (d i0) => Real.tan ((p.2 j) / p.1))) p := by
          rw [continuousAt_pi]
          intro j
          have hcoord_at : ContinuousAt
              (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) => (p.2 j)) p :=
            ((hcont_coord i0 j).comp continuous_snd).continuousAt
          have hfst_at : ContinuousAt
              (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) => p.1) p :=
            continuous_fst.continuousAt
          have hdiv : ContinuousAt
              (fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) => (p.2 j) / p.1) p :=
            hcoord_at.div hfst_at hp1
          have ht_abs : |(p.2 j) / p.1| < Real.pi / 2 := by
            rw [abs_div]
            rw [div_lt_iff₀ (abs_pos.mpr hp1)]
            exact hpC j
          have htheta : (p.2 j) / p.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
            rw [Set.mem_Ioo]
            exact abs_lt.mp ht_abs
          have htan : ContinuousAt Real.tan ((p.2 j) / p.1) :=
            Real.continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds htheta)
          exact ContinuousAt.comp
            (f := fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) => (p.2 j) / p.1)
            (g := Real.tan) htan hdiv
        have hsymm_at : ContinuousAt (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)).symm
            ((fun p : ℝ × EuclideanSpace ℝ (Fin (d i0)) =>
              (fun j : Fin (d i0) => Real.tan ((p.2 j) / p.1))) p) :=
          (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)).symm.continuous.continuousAt
        exact hsymm_at.comp hpi_at
      have hdecode : ∀ x : T, ∀ (hx : weights i0 x ≠ 0),
          ψ (G i0 x) = localEmbeddings i0 ⟨x, hx⟩ := by
        intro x hx
        have h_euc_eq : (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)) (ψ (G i0 x)) =
            (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)) (localEmbeddings i0 ⟨x, hx⟩) := by
          funext j
          have hcoord_j := hcoord i0 x hx j
          calc ((EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)) (ψ (G i0 x))) j
              = Real.tan ((G i0 x).2 j / (G i0 x).1) := by
                rw [hψ_apply]
                simp [ContinuousLinearEquiv.apply_symm_apply]
            _ = Real.tan (Real.arctan (localEmbeddings i0 ⟨x, hx⟩ j)) := by
                rw [hcoord_j, hG_fst i0 x, mul_div_cancel_left₀ _ hx]
            _ = localEmbeddings i0 ⟨x, hx⟩ j := Real.tan_arctan _
            _ = ((EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ))
                (localEmbeddings i0 ⟨x, hx⟩)) j := rfl
        have h := congrArg (EuclideanSpace.equiv (ι := Fin (d i0)) (𝕜 := ℝ)).symm h_euc_eq
        simpa [ContinuousLinearEquiv.symm_apply_apply] using h
      have hWi_open : IsOpen ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen) := by
        apply isOpen_iff_mem_nhds.mpr
        intro p hp
        have hpC : p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1| := by
          have h1 : p ∈ {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
              p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} :=
            hp.1
          rw [Set.mem_setOf_eq] at h1
          exact h1
        have hpO : ψ p ∈ Oopen := hp.2
        have hCmem : {p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∈ nhds p :=
          hCopen.mem_nhds hpC
        have hψmem : ψ ⁻¹' Oopen ∈ nhds p := by
          have ht : Filter.Tendsto ψ (nhds p) (nhds (ψ p)) := hψ_cont p hpC.1 hpC.2
          have hOmem2 : Oopen ∈ nhds (ψ p) := hOopen_open.mem_nhds hpO
          exact Filter.mem_map.mp (ht hOmem2)
        have hinter : ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
              p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩
              ψ ⁻¹' Oopen) ∈ nhds p :=
          Filter.inter_mem hCmem hψmem
        exact hinter
      have hW_open : IsOpen ((fun f : (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) => f i0) ⁻¹'
          ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen)) :=
        hWi_open.preimage (continuous_apply i0)
      have hGx0_mem : g x0 i0 ∈ ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen) := by
        rw [Set.mem_inter_iff]
        constructor
        · rw [Set.mem_setOf_eq]
          constructor
          · have hfst : (g x0 i0).1 = weights i0 x0 := hG_fst i0 x0
            rw [hfst]
            exact hi0
          · intro j
            have hfst : (g x0 i0).1 = weights i0 x0 := hG_fst i0 x0
            rw [hfst]
            exact hbound_lt i0 x0 hi0 j
        · show ψ (g x0 i0) ∈ Oopen
          have hψeq : ψ (g x0 i0) = localEmbeddings i0 ⟨x0, hi0⟩ := hdecode x0 hi0
          rw [hψeq]
          exact hOopen_mem
      have hgx0W : g x0 ∈ ((fun f : (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) => f i0) ⁻¹'
          ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen)) :=
        hGx0_mem
      have hW_mem : ((fun f : (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) => f i0) ⁻¹'
          ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen)) ∈
          nhds (g x0) :=
        hW_open.mem_nhds hgx0W
      have hsubset : g ⁻¹' ((fun f : (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) => f i0) ⁻¹'
          ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen)) ⊆ s := by
        intro y hy
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq] at hy
        obtain ⟨⟨hy1, -⟩, hy3⟩ := hy
        have hfst : (g y i0).1 = weights i0 y := hG_fst i0 y
        have hyne : weights i0 y ≠ 0 := by
          rw [← hfst]
          exact hy1
        have hψeq : ψ (g y i0) = localEmbeddings i0 ⟨y, hyne⟩ := hdecode y hyne
        rw [hψeq] at hy3
        have hsubmem : (⟨y, hyne⟩ : {x : T // weights i0 x ≠ 0}) ∈
            (Subtype.val ⁻¹' V : Set {x : T // weights i0 x ≠ 0}) :=
          hpre_e_open hy3
        have hyV : y ∈ V := hsubmem
        exact hVs hyV
      rw [Filter.mem_comap]
      exact ⟨((fun f : (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) => f i0) ⁻¹'
          ({p : ℝ × EuclideanSpace ℝ (Fin (d i0)) |
            p.1 ≠ 0 ∧ ∀ j : Fin (d i0), |p.2 j| < (Real.pi / 2) * |p.1|} ∩ ψ ⁻¹' Oopen)),
        hW_mem, hsubset⟩
  exact ⟨hind, hinj⟩

end HodgeAtoms
