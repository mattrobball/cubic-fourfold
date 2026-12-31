module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.charts
public import Mathlib.AlgebraicGeometry.Pullbacks

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The chart ring of `W = (ℙ^a × ℙ^b) ×_{Spec ℂ} Spec (MvPolynomial I' ℂ)` at `(s, t)`. -/
abbrev chartParamRing (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :=
  (pairChartRing a b s t) ⊗[ℂ] (paramRing a b)

/-- Inclusion of the pair chart ring into the `W` chart ring. -/
noncomputable def chartParamInclLeft (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pairChartRing a b s t →+* chartParamRing a b s t :=
  Algebra.TensorProduct.includeLeftRingHom

/-- Inclusion of the parameter ring into the `W` chart ring. -/
noncomputable def chartParamInclRight (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    paramRing a b →+* chartParamRing a b s t :=
  (Algebra.TensorProduct.includeRight :
    paramRing a b →ₐ[ℂ] (pairChartRing a b s t) ⊗[ℂ] (paramRing a b)).toRingHom

theorem chartParamInclLeft_algebraMap (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) (c : ℂ) :
    chartParamInclLeft a b s t (algebraMap ℂ (pairChartRing a b s t) c) =
      (algebraMap (R := ℂ) (A := chartParamRing a b s t)) c := by
  change (Algebra.TensorProduct.includeLeft :
    pairChartRing a b s t →ₐ[ℂ] chartParamRing a b s t)
      (algebraMap ℂ (pairChartRing a b s t) c) = _
  exact (Algebra.TensorProduct.includeLeft :
    pairChartRing a b s t →ₐ[ℂ] chartParamRing a b s t).commutes c

theorem chartParamInclRight_algebraMap (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) (c : ℂ) :
    chartParamInclRight a b s t (algebraMap ℂ (paramRing a b) c) =
      (algebraMap (R := ℂ) (A := chartParamRing a b s t)) c := by
  change (Algebra.TensorProduct.includeRight :
    paramRing a b →ₐ[ℂ] chartParamRing a b s t)
      (algebraMap ℂ (paramRing a b) c) = _
  exact (Algebra.TensorProduct.includeRight :
    paramRing a b →ₐ[ℂ] chartParamRing a b s t).commutes c

/-- Standard affine chart `Spec (chartParamRing a b s t) ⟶ W`. -/
noncomputable def univChartW (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    Spec (CommRingCat.of (chartParamRing a b s t)) ⟶ univAmbient a b :=
  (pullbackSpecIso ℂ (pairChartRing a b s t) (paramRing a b)).inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (pairChartRing a b s t))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))
      (projPairToBase a b) (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))
      (pairChart a b s t) (𝟙 (paramBase a b)) (𝟙 (Spec (CommRingCat.of ℂ)))
      (by rw [Category.comp_id]; exact (pairChart_toBase a b s t).symm)
      (by rw [Category.comp_id, Category.id_comp])

instance chartW_isOpenImmersion (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    IsOpenImmersion (univChartW a b s t) := by
  unfold univChartW
  infer_instance

theorem chartW_toProjPair (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    univChartW a b s t ≫ univAmbientToProjPair a b =
      Spec.map (CommRingCat.ofHom (chartParamInclLeft a b s t)) ≫ pairChart a b s t := by
  unfold univChartW univAmbientToProjPair
  rw [Category.assoc, pullback_map_fst_comp, ← Category.assoc, pullbackSpecIso_inv_fst]
  rfl

theorem chartW_toBase (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    univChartW a b s t ≫ univAmbientToBase a b =
      Spec.map (CommRingCat.ofHom (chartParamInclRight a b s t)) := by
  unfold univChartW univAmbientToBase
  rw [Category.assoc, pullback_map_snd_comp, ← Category.assoc, pullbackSpecIso_inv_snd]
  rw [Category.comp_id]
  rfl

theorem chartW_toSpec (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    univChartW a b s t ≫ univAmbientToBase a b ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartParamRing a b s t))) := by
  rw [← Category.assoc, chartW_toBase, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun c => ?_
  simpa [CommRingCat.hom_comp, RingHom.comp_apply] using
    chartParamInclRight_algebraMap a b s t c

theorem congrHom_inv_fst {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z}
    (h₁ : f₁ = f₂) (h₂ : g₁ = g₂) :
    (pullback.congrHom h₁ h₂).inv ≫ pullback.fst f₁ g₁ = pullback.fst f₂ g₂ := by
  rw [pullback.congrHom_inv, pullback_map_fst_comp, Category.comp_id]

theorem congrHom_inv_snd {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z}
    (h₁ : f₁ = f₂) (h₂ : g₁ = g₂) :
    (pullback.congrHom h₁ h₂).inv ≫ pullback.snd f₁ g₁ = pullback.snd f₂ g₂ := by
  rw [pullback.congrHom_inv, pullback_map_snd_comp, Category.comp_id]

theorem chartW_map_eq (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (pairChartRing a b s t))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))
        (projPairToBase a b) (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))
        (pairChart a b s t) (𝟙 (paramBase a b)) (𝟙 (Spec (CommRingCat.of ℂ)))
        (by rw [Category.comp_id]; exact (pairChart_toBase a b s t).symm)
        (by rw [Category.comp_id, Category.id_comp]) =
      (pullback.congrHom (pairChart_toBase a b s t) rfl).inv ≫
        (pullbackRightPullbackFstIso (projPairToBase a b)
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))
          (pairChart a b s t)).inv ≫
        (pullbackSymmetry (univAmbientToProjPair a b) (pairChart a b s t)).inv ≫
        pullback.fst (univAmbientToProjPair a b) (pairChart a b s t) := by
  apply pullback.hom_ext
  · rw [pullback_map_fst_comp]
    simp only [Category.assoc]
    rw [pullbackSymmetry_inv_comp_fst_assoc, pullbackRightPullbackFstIso_inv_snd_fst,
      ← Category.assoc, congrHom_inv_fst]
  · rw [pullback_map_snd_comp]
    simp only [Category.assoc]
    rw [pullbackSymmetry_inv_comp_fst_assoc, pullbackRightPullbackFstIso_inv_snd_snd,
      congrHom_inv_snd]
    rw [Category.comp_id]

theorem range_comp_of_isIso {X Y Z : Scheme.{0}} (e : X ≅ Y) (f : X ⟶ Z) :
    Set.range (e.inv ≫ f) = Set.range f := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨e.inv x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨e.hom y, ?_⟩
    simp

theorem range_comp_of_isIso_hom {X Y Z : Scheme.{0}} (e : X ≅ Y) (f : Y ⟶ Z) :
    Set.range (e.hom ≫ f) = Set.range f := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨e.hom x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨e.inv y, ?_⟩
    simp

theorem chartW_range_eq (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    Set.range (univChartW a b s t) =
      Set.range (pullback.fst (univAmbientToProjPair a b) (pairChart a b s t)) := by
  rw [univChartW, chartW_map_eq]
  simp only [range_comp_of_isIso]

theorem chartW_range (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    Set.range (univChartW a b s t) =
      univAmbientToProjPair a b ⁻¹' (Set.range (pairChart a b s t)) := by
  rw [chartW_range_eq, IsOpenImmersion.range_pullbackFst]
  rfl

/-- Range of the product chart map. -/
theorem pairChart_range (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    Set.range (pairChart a b s t) =
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) ⁻¹'
          (Set.range (chartProjO1 a s)) ∩
        (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) ⁻¹'
          (Set.range (chartProjO1 b t)) := by
  rw [pairChart_eq]
  rw [range_comp_of_isIso_hom (pairChartTensorSpecIso a b s t)]
  rw [range_comp_of_isIso, pullback_map_eq_pullbackFstFstIso_inv]
  simp only [range_comp_of_isIso]
  set F := pullback.fst (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)
        (chartProjO1 a s) with hF
  set G := pullback.fst (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)
        (chartProjO1 b t) with hG
  have hsym : Set.range (pullback.snd F G ≫ G) = Set.range (pullback.fst G F ≫ G) := by
    rw [← pullbackSymmetry_hom_comp_fst_assoc (f := F) (g := G) (h := G)]
    exact range_comp_of_isIso (pullbackSymmetry F G).symm _
  rw [hsym, IsOpenImmersion.range_pullback_to_base_of_right]
  rw [hG, hF, IsOpenImmersion.range_pullbackFst, IsOpenImmersion.range_pullbackFst]
  rw [Set.inter_comm]
  rfl

theorem chartProjO1_iSup_opensRange (a : ℕ) :
    ⨆ s : Fin (a + 1), (chartProjO1 a s).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [TopologicalSpace.Opens.mem_iSup]
  have h := Proj.iSup_basicOpen_eq_top (projGrading a)
    (fun s : Fin (a + 1) => (X s : MvPolynomial (Fin (a + 1)) ℂ))
    (Proj.irrelevant_le_span_range_X (Fin (a + 1)) ℂ)
  have hy : y ∈ ⨆ s : Fin (a + 1), Proj.basicOpen (projGrading a) (X s) :=
    h ▸ (by exact Set.mem_univ y : y ∈ (⊤ : TopologicalSpace.Opens (Proj (projGrading a))))
  obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨s, by rw [chartProjO1_opensRange]; exact hs⟩

theorem chartProjO1_mem_iUnion_range (a : ℕ) (y : (standardProjectiveO1 a).1.left) :
    ∃ s : Fin (a + 1), ∃ x, chartProjO1 a s x = y := by
  have hy : y ∈ ⨆ s : Fin (a + 1), (chartProjO1 a s).opensRange := by
    rw [chartProjO1_iSup_opensRange]; trivial
  obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨s, Scheme.Hom.mem_opensRange.mp hs⟩

theorem pairChart_iUnion_range (a b : ℕ) :
    ⋃ (p : Fin (a + 1) × Fin (b + 1)), Set.range (pairChart a b p.1 p.2) = Set.univ := by
  ext y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨s, x, hx⟩ := chartProjO1_mem_iUnion_range a
    (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom y)
  obtain ⟨t, z, hz⟩ := chartProjO1_mem_iUnion_range b
    (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom y)
  rw [Set.mem_iUnion]
  refine ⟨(s, t), ?_⟩
  rw [pairChart_range a b s t]
  exact ⟨⟨x, hx⟩, ⟨z, hz⟩⟩

theorem chartW_iUnion_range (a b : ℕ) :
    ⋃ (st : Fin (a + 1) × Fin (b + 1)), Set.range (univChartW a b st.1 st.2) = Set.univ := by
  ext w
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have hw : univAmbientToProjPair a b w ∈
      ⋃ (p : Fin (a + 1) × Fin (b + 1)), Set.range (pairChart a b p.1 p.2) := by
    rw [pairChart_iUnion_range]; trivial
  rw [Set.mem_iUnion] at hw ⊢
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, by rw [chartW_range a b p.1 p.2]; exact hp⟩

theorem chartW_opensRange_iSup (a b : ℕ) :
    ⨆ (st : Fin (a + 1) × Fin (b + 1)), (univChartW a b st.1 st.2).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [TopologicalSpace.Opens.mem_iSup]
  have hw : w ∈ ⋃ (st : Fin (a + 1) × Fin (b + 1)), Set.range (univChartW a b st.1 st.2) := by
    rw [chartW_iUnion_range]; trivial
  rw [Set.mem_iUnion] at hw
  obtain ⟨st, hst⟩ := hw
  exact ⟨st, Scheme.Hom.mem_opensRange.mpr hst⟩

end HodgeAtoms
