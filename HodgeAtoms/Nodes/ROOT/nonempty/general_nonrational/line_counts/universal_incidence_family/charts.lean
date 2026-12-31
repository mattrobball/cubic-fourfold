module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Basic
public import Hironaka.Algebra.Proj.BaseChange
public import Hironaka.Algebra.Proj.Dehomogenize
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.defs

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard cast algebra structure from `ULift ℤ` to `ℂ`. -/
noncomputable instance instAlgebraULiftZComplex : Algebra (ULift.{0, 0} ℤ) ℂ :=
  ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra

/-- The homogeneous coordinate ring grading of `ℙ^a` (in `standardProjectiveO1` model). -/
abbrev projGrading (a : ℕ) : ℕ → Submodule ℂ (MvPolynomial (Fin (a + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ

/-- The standard affine chart ring of `ℙ^a` at the `s`-th coordinate. -/
abbrev chartRing (a : ℕ) (s : Fin (a + 1)) :=
  MvPolynomial {i : Fin (a + 1) // i ≠ s} ℂ

/-- Standard affine chart `Spec ℂ[y_i : i ≠ s] ⟶ Proj ℂ[u_0,…,u_a]` on `ℙ^a`. -/
noncomputable def chartProj (a : ℕ) (s : Fin (a + 1)) :
    Spec (CommRingCat.of (chartRing a s)) ⟶ Proj (projGrading a) :=
  Spec.map (CommRingCat.ofHom (Proj.dehom ℂ s (X s) rfl).symm.toRingHom) ≫
    Proj.awayι (projGrading a) (X s) (Proj.X_mem_one ℂ s) one_pos

theorem dehomSymm_isIso (a : ℕ) (s : Fin (a + 1)) :
    IsIso (Spec.map (CommRingCat.ofHom (Proj.dehom ℂ s (X s) rfl).symm.toRingHom)) := by
  change IsIso (Spec.map (Proj.dehom ℂ s (X s) rfl).symm.toRingEquiv.toCommRingCatIso.hom)
  infer_instance

instance chartProj_isOpenImmersion (a : ℕ) (s : Fin (a + 1)) :
    IsOpenImmersion (chartProj a s) := by
  have := dehomSymm_isIso a s
  unfold chartProj
  infer_instance

theorem chartProj_toSpec' (a : ℕ) (s : Fin (a + 1)) :
    chartProj a s ≫ Proj.projToSpec (Fin (a + 1)) ℂ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))) := by
  unfold chartProj
  rw [Category.assoc, Proj.awayι_projToSpec (Fin (a + 1)) ℂ (X s) (Proj.X_mem_one ℂ s)]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  exact (Proj.dehom ℂ s (X s) rfl).symm.commutes c

theorem chartProj_opensRange' (a : ℕ) (s : Fin (a + 1)) :
    (chartProj a s).opensRange = Proj.basicOpen (projGrading a) (X s) := by
  have := dehomSymm_isIso a s
  unfold chartProj
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- The chart map as a morphism into the `standardProjectiveO1` model of `ℙ^a`. -/
noncomputable def chartProjO1 (a : ℕ) (s : Fin (a + 1)) :
    Spec (CommRingCat.of (chartRing a s)) ⟶ (standardProjectiveO1 a).1.left :=
  chartProj a s

instance chartProjO1_isOpenImmersion (a : ℕ) (s : Fin (a + 1)) :
    IsOpenImmersion (chartProjO1 a s) := by
  change IsOpenImmersion (chartProj a s)
  infer_instance

theorem chartProjO1_toSpec (a : ℕ) (s : Fin (a + 1)) :
    chartProjO1 a s ≫ (standardProjectiveO1 a).1.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))) := by
  change chartProj a s ≫ (standardProjectiveO1 a).1.hom = _
  rw [standardProjectiveO1_hom_eq_projToSpec]
  exact chartProj_toSpec' a s

theorem chartProjO1_opensRange (a : ℕ) (s : Fin (a + 1)) :
    (chartProjO1 a s).opensRange = Proj.basicOpen (projGrading a) (X s) := by
  change (chartProj a s).opensRange = _
  exact chartProj_opensRange' a s

theorem chartProjO1_comp_projMap (a : ℕ) (s : Fin (a + 1)) :
    chartProjO1 a s ≫ Proj.projMap (Fin (a + 1)) (ULift.{0, 0} ℤ) ℂ =
      Spec.map (CommRingCat.ofHom
          ((Proj.dehom ℂ s ((Proj.gradedMap (ULift.{0, 0} ℤ) ℂ) (MvPolynomial.X s))
            (Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ s)).symm.toRingHom.comp
            (HomogeneousLocalization.Away.map (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ)
              (MvPolynomial.X s)))) ≫
        Proj.awayι (homogeneousSubmodule (Fin (a + 1)) (ULift.{0, 0} ℤ))
          (MvPolynomial.X s) (Proj.X_mem_one (ULift.{0, 0} ℤ) s) one_pos := by
  let R₀ := ULift.{0, 0} ℤ
  have hgradedX : (Proj.gradedMap R₀ ℂ) (MvPolynomial.X s) =
      (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) ℂ) :=
    Proj.gradedMap_X R₀ ℂ s
  have hstep : ∀ (g : MvPolynomial (Fin (a + 1)) ℂ) (hg : g = MvPolynomial.X s),
      Spec.map (CommRingCat.ofHom
          (Proj.dehom ℂ s (MvPolynomial.X s) rfl).symm.toRingHom) ≫
        Proj.awayι (projGrading a) (MvPolynomial.X s) (Proj.X_mem_one ℂ s) one_pos =
      Spec.map (CommRingCat.ofHom (Proj.dehom ℂ s g hg).symm.toRingHom) ≫
        Proj.awayι (projGrading a) g (hg ▸ Proj.X_mem_one ℂ s) one_pos := by
    rintro _ rfl
    rfl
  have hmap := Proj.awayι_comp_map (Proj.gradedMap R₀ ℂ)
    (Proj.irrelevant_le_map_gradedMap (Fin (a + 1)) R₀ ℂ)
    one_pos (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) R₀) (Proj.X_mem_one R₀ s)
  change chartProj a s ≫ Proj.map (Proj.gradedMap R₀ ℂ)
      (Proj.irrelevant_le_map_gradedMap (Fin (a + 1)) R₀ ℂ) = _
  unfold chartProj
  rw [hstep _ hgradedX]
  simp only [Category.assoc]
  rw [hmap]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]

/-! ### Charts on `ℙ^a × ℙ^b` -/

/-- The product chart ring on `ℙ^a × ℙ^b` at the pair of coordinates `(s, t)`. -/
abbrev pairChartRing (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :=
  MvPolynomial ({i : Fin (a + 1) // i ≠ s} ⊕ {j : Fin (b + 1) // j ≠ t}) ℂ

/-- The tensor product of the two chart rings is the product chart ring. -/
noncomputable def pairChartTensorEquiv (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    (chartRing a s ⊗[ℂ] chartRing b t) ≃ₐ[ℂ] pairChartRing a b s t :=
  MvPolynomial.tensorEquivSum ℂ {i : Fin (a + 1) // i ≠ s} {j : Fin (b + 1) // j ≠ t} ℂ

/-- Inclusion of the first chart ring into the product chart ring. -/
noncomputable def pairChartInclLeft (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    chartRing a s →+* pairChartRing a b s t :=
  (pairChartTensorEquiv a b s t).toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom :
      chartRing a s →+* (chartRing a s ⊗[ℂ] chartRing b t))

/-- Inclusion of the second chart ring into the product chart ring. -/
noncomputable def pairChartInclRight (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    chartRing b t →+* pairChartRing a b s t :=
  (pairChartTensorEquiv a b s t).toRingHom.comp
    (Algebra.TensorProduct.includeRight :
      chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).toRingHom

theorem pairChartInclLeft_algebraMap (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) (c : ℂ) :
    pairChartInclLeft a b s t (algebraMap ℂ (chartRing a s) c) =
      algebraMap ℂ (pairChartRing a b s t) c := by
  simp only [pairChartInclLeft, RingHom.comp_apply]
  change (pairChartTensorEquiv a b s t)
      ((Algebra.TensorProduct.includeLeft :
        chartRing a s →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t))
        (algebraMap ℂ (chartRing a s) c)) = _
  rw [(Algebra.TensorProduct.includeLeft :
      chartRing a s →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).commutes c,
    AlgEquiv.commutes (pairChartTensorEquiv a b s t) c]

theorem pairChartInclRight_algebraMap (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) (c : ℂ) :
    pairChartInclRight a b s t (algebraMap ℂ (chartRing b t) c) =
      algebraMap ℂ (pairChartRing a b s t) c := by
  simp only [pairChartInclRight, RingHom.comp_apply]
  change (pairChartTensorEquiv a b s t)
      ((Algebra.TensorProduct.includeRight :
        chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t))
        (algebraMap ℂ (chartRing b t) c)) = _
  rw [(Algebra.TensorProduct.includeRight :
      chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).commutes c,
    AlgEquiv.commutes (pairChartTensorEquiv a b s t) c]

/-- The isomorphism of affine charts induced by the tensor product equivalence. -/
noncomputable def pairChartTensorSpecIso (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    Spec (CommRingCat.of (pairChartRing a b s t)) ≅
      Spec (CommRingCat.of ((chartRing a s) ⊗[ℂ] (chartRing b t))) :=
  let f : CommRingCat.of ((chartRing a s) ⊗[ℂ] (chartRing b t)) ⟶
      CommRingCat.of (pairChartRing a b s t) :=
    CommRingCat.ofHom (pairChartTensorEquiv a b s t).toRingHom
  let g : CommRingCat.of (pairChartRing a b s t) ⟶
      CommRingCat.of ((chartRing a s) ⊗[ℂ] (chartRing b t)) :=
    CommRingCat.ofHom (pairChartTensorEquiv a b s t).symm.toRingHom
  { hom := Spec.map f
    inv := Spec.map g
    hom_inv_id := by
      change Spec.map f ≫ Spec.map g = 𝟙 _
      rw [← Spec.map_comp]
      have hfg : g ≫ f = 𝟙 _ := by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun x => ?_
        change (pairChartTensorEquiv a b s t)
          ((pairChartTensorEquiv a b s t).symm x) = x
        simp
      rw [hfg, Spec.map_id]
    inv_hom_id := by
      change Spec.map g ≫ Spec.map f = 𝟙 _
      rw [← Spec.map_comp]
      have hgf : f ≫ g = 𝟙 _ := by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun x => ?_
        change (pairChartTensorEquiv a b s t).symm
          ((pairChartTensorEquiv a b s t) x) = x
        simp
      rw [hgf, Spec.map_id] }

/-- Standard chart `Spec (pairChartRing a b s t) ⟶ ℙ^a × ℙ^b`. -/
noncomputable def pairChart (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    Spec (CommRingCat.of (pairChartRing a b s t)) ⟶ projPair a b :=
  (pairChartTensorSpecIso a b s t).hom ≫
    (pullbackSpecIso ℂ (chartRing a s) (chartRing b t)).inv ≫
      pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing b t))))
        (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
        (chartProjO1 a s) (chartProjO1 b t)
        (𝟙 (Spec (CommRingCat.of ℂ)))
        (by rw [Category.comp_id, chartProjO1_toSpec])
        (by rw [Category.comp_id, chartProjO1_toSpec])

theorem pairChart_eq (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pairChart a b s t =
      (pairChartTensorSpecIso a b s t).hom ≫
        (pullbackSpecIso ℂ (chartRing a s) (chartRing b t)).inv ≫
          pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))))
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing b t))))
            (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
            (chartProjO1 a s) (chartProjO1 b t)
            (𝟙 (Spec (CommRingCat.of ℂ)))
            (by rw [Category.comp_id, chartProjO1_toSpec])
            (by rw [Category.comp_id, chartProjO1_toSpec]) := by
  unfold pairChart
  rfl

instance pairChart_isOpenImmersion (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    IsOpenImmersion (pairChart a b s t) := by
  unfold pairChart
  infer_instance

theorem pullback_map_fst_comp {W X Y Z S T : Scheme.{0}} (f₁ : W ⟶ S) (f₂ : X ⟶ S)
    [HasPullback f₁ f₂] (g₁ : Y ⟶ T) (g₂ : Z ⟶ T) [HasPullback g₁ g₂] (i₁ : W ⟶ Y)
    (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁) (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) :
    pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫ pullback.fst g₁ g₂ =
      pullback.fst f₁ f₂ ≫ i₁ :=
  pullback.lift_fst _ _ _

theorem pullback_map_snd_comp {W X Y Z S T : Scheme.{0}} (f₁ : W ⟶ S) (f₂ : X ⟶ S)
    [HasPullback f₁ f₂] (g₁ : Y ⟶ T) (g₂ : Z ⟶ T) [HasPullback g₁ g₂] (i₁ : W ⟶ Y)
    (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁) (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) :
    pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫ pullback.snd g₁ g₂ =
      pullback.snd f₁ f₂ ≫ i₂ :=
  pullback.lift_snd _ _ _

theorem pairChart_fst (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pairChart a b s t ≫ pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom =
      Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t)) ≫ chartProjO1 a s := by
  have hold : ((pullbackSpecIso ℂ (chartRing a s) (chartRing b t)).inv ≫
      pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing b t))))
        (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
        (chartProjO1 a s) (chartProjO1 b t)
        (𝟙 (Spec (CommRingCat.of ℂ)))
        (by rw [Category.comp_id, chartProjO1_toSpec])
        (by rw [Category.comp_id, chartProjO1_toSpec])) ≫
      pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        chartRing a s →+* (chartRing a s ⊗[ℂ] chartRing b t))) ≫ chartProjO1 a s := by
    rw [Category.assoc, pullback_map_fst_comp, ← Category.assoc, pullbackSpecIso_inv_fst]
  calc
    pairChart a b s t ≫ pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
        = (pairChartTensorSpecIso a b s t).hom ≫
            (((pullbackSpecIso ℂ (chartRing a s) (chartRing b t)).inv ≫
              pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))))
                (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing b t))))
                (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
                (chartProjO1 a s) (chartProjO1 b t)
                (𝟙 (Spec (CommRingCat.of ℂ)))
                (by rw [Category.comp_id, chartProjO1_toSpec])
                (by rw [Category.comp_id, chartProjO1_toSpec])) ≫
              pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) := by
          unfold pairChart
          exact Category.assoc _ _ _
    _ = (pairChartTensorSpecIso a b s t).hom ≫
          (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
            chartRing a s →+* (chartRing a s ⊗[ℂ] chartRing b t))) ≫ chartProjO1 a s) := by
          rw [hold]
    _ = ((pairChartTensorSpecIso a b s t).hom ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
            chartRing a s →+* (chartRing a s ⊗[ℂ] chartRing b t)))) ≫ chartProjO1 a s := by
          rw [← Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t)) ≫ chartProjO1 a s := by
          congr 1
          change Spec.map (CommRingCat.ofHom (pairChartTensorEquiv a b s t).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
              chartRing a s →+* (chartRing a s ⊗[ℂ] chartRing b t))) =
            Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t))
          rw [← Spec.map_comp]
          congr 1

theorem pairChart_snd (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pairChart a b s t ≫ pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom =
      Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t)) ≫ chartProjO1 b t := by
  have hold : ((pullbackSpecIso ℂ (chartRing a s) (chartRing b t)).inv ≫
      pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing b t))))
        (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
        (chartProjO1 a s) (chartProjO1 b t)
        (𝟙 (Spec (CommRingCat.of ℂ)))
        (by rw [Category.comp_id, chartProjO1_toSpec])
        (by rw [Category.comp_id, chartProjO1_toSpec])) ≫
      pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom =
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
        chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).toRingHom)) ≫
        chartProjO1 b t := by
    rw [Category.assoc, pullback_map_snd_comp, ← Category.assoc, pullbackSpecIso_inv_snd]
    congr 1
  calc
    pairChart a b s t ≫ pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
        = (pairChartTensorSpecIso a b s t).hom ≫
            (((pullbackSpecIso ℂ (chartRing a s) (chartRing b t)).inv ≫
              pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing a s))))
                (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing b t))))
                (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
                (chartProjO1 a s) (chartProjO1 b t)
                (𝟙 (Spec (CommRingCat.of ℂ)))
                (by rw [Category.comp_id, chartProjO1_toSpec])
                (by rw [Category.comp_id, chartProjO1_toSpec])) ≫
              pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) := by
          unfold pairChart
          exact Category.assoc _ _ _
    _ = (pairChartTensorSpecIso a b s t).hom ≫
          (Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
            chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).toRingHom)) ≫
            chartProjO1 b t) := by
          rw [hold]
    _ = ((pairChartTensorSpecIso a b s t).hom ≫
          Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
            chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).toRingHom))) ≫
            chartProjO1 b t := by
          rw [← Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t)) ≫ chartProjO1 b t := by
          congr 1
          change Spec.map (CommRingCat.ofHom (pairChartTensorEquiv a b s t).toRingHom) ≫
            Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
              chartRing b t →ₐ[ℂ] (chartRing a s) ⊗[ℂ] (chartRing b t)).toRingHom)) =
            Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t))
          rw [← Spec.map_comp]
          congr 1

theorem pairChart_toBase (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pairChart a b s t ≫ projPairToBase a b =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (pairChartRing a b s t))) := by
  unfold projPairToBase
  rw [← Category.assoc, pairChart_fst, Category.assoc, chartProjO1_toSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun c => ?_
  exact pairChartInclLeft_algebraMap a b s t c

end HodgeAtoms
