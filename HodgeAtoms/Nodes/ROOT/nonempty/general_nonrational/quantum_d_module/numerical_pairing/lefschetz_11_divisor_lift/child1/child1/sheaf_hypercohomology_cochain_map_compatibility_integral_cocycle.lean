module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.analytic_additive_sheaf_instances
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_sigma_hom_description
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
open CochainComplex.HomComplex
open scoped Manifold ContDiff

attribute [local instance]
  HodgeAtoms.analyticAdditiveSheafHasDerivedCategory
  HodgeAtoms.analyticAdditiveSheafHasExt
  HodgeAtoms.analyticAdditiveSheafSmallShiftedHom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Integral cocycle arrow for a specified cocycle: for the singular class `x`, if `z` is a
Hom-complex cocycle from the integer constant single complex to the integral
singular-cochain sheaf complex whose cohomology class is the specified class built from
the raw class of `x` by the top-open sheafification map, the inverse extension-by-zero
homology identification and the inverse global-sections comparisons, then the derived
arrow of the universe-changed singular-to-constant class `β`, postcomposed with the
shifted augmentation, equals the ULift single followed by the shifted hom-map of `z`. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility_integral_cocycle_specified"]
theorem sheafHypercohomologyCochainMapCompatibility_integralCocycleSpecified
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (n : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension n X.hom]
    [T2Space (AlgebraicGeometry.ComplexPoint X)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint X)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint X)]
    [∀ U : Opens (AlgebraicGeometry.ComplexPoint X), ParacompactSpace U]
    (k : ℕ)
    (x : AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k)
    (z : Cocycle (TopCat.Sheaf.integerConstantSingleComplex
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)))
      (singularCochainSheafComplexInt X ℤ) (k : ℤ)) :
    let m : ℤ := k
    let C := AnalyticAdditiveSheaf X
    let Q := DerivedCategory.Q (C := C)
    let u := constantIntegerSheafComplexIntIsoSingle X
    let a := constantsToSingularCochainComplexInt X ℤ
    let ε := u.inv ≫ a
    let S := singularCochainSheafComplexInt X ℤ
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint X)
    let ι := (TopCat.Sheaf.constantFunctor T).map
      (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let p := Q.map ((CochainComplex.singleFunctor C 0).map ι)
    let β : Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor T).obj
        (AddCommGrpCat.of ℤ)) k :=
      Abelian.Ext.chgUniv.{0}
        (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
          n (AlgebraicGeometry.ComplexPoint X) k x)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    let FW := TopCat.Sheaf.forget AddCommGrpCat T
    let EW := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    letI : FW.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.forget AddCommGrpCat.{0} Y).Additive)) T
    letI : EW.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        ((evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).Additive)) T
    let eComp : FW ⋙ EW ≅ G := Iso.refl _
    let A := TopCat.Sheaf.integerConstantSingleComplex T
    let eΓ : TopCat.Sheaf.globalSectionsComplexInt T S ≅
        (globalSingularCochainSheafComplex ℤ T).extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
          ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
            (singularCochainSheafComplex ℤ T)).symm
    let hZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso
      ComplexShape.embeddingUpNat (j := k) rfl
    let cls : CohomologyClass A S m :=
      homologyAddEquiv A S m
        ((HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S) m).symm.addCommGroupIsoToAddEquiv
          ((HomologicalComplex.homologyMapIso eΓ m).symm.addCommGroupIsoToAddEquiv
            (hZ.symm.addCommGroupIsoToAddEquiv
              ((HomologicalComplex.homologyMap
                (topOpenToGlobalSingularCochainSheafComplex ℤ T) k).hom
                (ordinarySingularCohomologyEquivGlobalRaw ℤ T k x)))))
    CohomologyClass.mk z = cls →
      β.hom ≫ (Q.map ε)⟦m⟧' =
        p ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) Q := by
  extract_lets m C Q u a ε S T ι p β G FW EW eComp A eΓ hZ cls
  intro hz
  let : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  have hz' : CohomologyClass.mk z = cls := hz
  let constZ := (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of ℤ)
  let Siso := DerivedCategory.singleFunctorIsoCompQ C 0
  let pre := (DerivedCategory.singleFunctor C 0).map ι ≫ (Siso.app constZ).hom
  -- IsIso (Q.map ε) via Q.map_comp of IsIso(Q.map u.inv) and IsIso(Q.map a).
  let : QuasiIso a := constantsToSingularCochainComplexInt_quasiIso X ℤ
  let : IsIso (Q.map a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := C) a).2 inferInstance
  let : IsIso (Q.map u.inv) := inferInstance
  let : IsIso (Q.map ε) := by
    change IsIso (Q.map (u.inv ≫ a))
    rw [Functor.map_comp]
    infer_instance
  -- Match the ε expression used by singularToConstantSheafCohomology_hom.
  let ε₀ : A ⟶ S :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      constZ 0 0 rfl).inv ≫
      HomologicalComplex.extendMap
        (constantsToSingularCochainSheafComplex ℤ T) ComplexShape.embeddingUpNat
  have hε0 : ε₀ = ε := by
    dsimp only [ε₀, ε, u, a, constZ, A,
      constantIntegerSheafComplexIntIsoSingle,
      constantsToSingularCochainComplexInt]
  let : IsIso (Q.map ε₀) := by
    rw [hε0]
    exact ‹IsIso (Q.map ε)›
  have hhom :
      (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
        n (AlgebraicGeometry.ComplexPoint X) k x).hom =
        pre ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) Q ≫
          (inv (Q.map ε₀) ≫ (Siso.app constZ).inv)⟦m⟧' :=
    HodgeAtoms.SheafSingular.singularToConstantSheafCohomology_hom
      n (AlgebraicGeometry.ComplexPoint X) k x z hz'
  have hβ : β.hom =
      (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
        n (AlgebraicGeometry.ComplexPoint X) k x).hom := by
    dsimp only [β]
    exact Abelian.Ext.homEquiv_chgUniv _
  have hSisoHom : (Siso.app constZ).hom = 𝟙 _ := by
    change Siso.hom.app constZ = 𝟙 _
    exact DerivedCategory.singleFunctorIsoCompQ_hom_app C 0 constZ
  have hSisoInv : (Siso.app constZ).inv = 𝟙 _ := by
    change Siso.inv.app constZ = 𝟙 _
    exact DerivedCategory.singleFunctorIsoCompQ_inv_app C 0 constZ
  have hpre : pre = p := by
    dsimp only [pre, p]
    rw [hSisoHom, Category.comp_id]
    exact (DerivedCategory.Q_map_single_map (C := C) 0 ι).symm
  rw [hβ, hhom, hpre]
  simp only [Category.assoc]
  congr 1
  have hcancel :
      (inv (Q.map ε₀) ≫ (Siso.app constZ).inv)⟦m⟧' ≫ (Q.map ε)⟦m⟧' = 𝟙 _ := by
    rw [← hε0, hSisoInv]
    change (inv (Q.map ε₀) ≫ 𝟙 _)⟦m⟧' ≫ (Q.map ε₀)⟦m⟧' = 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp, IsIso.inv_hom_id]
    exact (shiftFunctor (DerivedCategory C) m).map_id _
  rw [hcancel, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Integral cocycle arrow: for the singular class `x`, the universe-changed
singular-to-constant class `β` has a cocycle representative `z` from the integer constant
single complex to the integral singular-cochain sheaf complex such that the derived arrow of
`β` postcomposed with the shifted augmentation equals the ULift single followed by the shifted
hom-map of `z`. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility_integral_cocycle"]
theorem sheafHypercohomologyCochainMapCompatibility_integralCocycle
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (n : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension n X.hom]
    [T2Space (AlgebraicGeometry.ComplexPoint X)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint X)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint X)]
    [∀ U : Opens (AlgebraicGeometry.ComplexPoint X), ParacompactSpace U]
    (k : ℕ)
    (x : AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k) :
    let m : ℤ := k
    let C := AnalyticAdditiveSheaf X
    let Q := DerivedCategory.Q (C := C)
    let u := constantIntegerSheafComplexIntIsoSingle X
    let a := constantsToSingularCochainComplexInt X ℤ
    let ε := u.inv ≫ a
    let S := singularCochainSheafComplexInt X ℤ
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint X)
    let ι := (TopCat.Sheaf.constantFunctor T).map
      (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let p := Q.map ((CochainComplex.singleFunctor C 0).map ι)
    let β : Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor T).obj
        (AddCommGrpCat.of ℤ)) k :=
      Abelian.Ext.chgUniv.{0}
        (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
          n (AlgebraicGeometry.ComplexPoint X) k x)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    ∃ z : Cocycle (TopCat.Sheaf.integerConstantSingleComplex T) S m,
      β.hom ≫ (Q.map ε)⟦m⟧' =
        p ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) Q := by
  extract_lets m C Q u a ε S T ι p β G
  let : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let A := TopCat.Sheaf.integerConstantSingleComplex T
  let FW := TopCat.Sheaf.forget AddCommGrpCat T
  let EW := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  let : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) T
  let : EW.Additive := by dsimp [EW]; infer_instance
  let eComp : FW ⋙ EW ≅ G := Iso.refl _
  let eΓ : TopCat.Sheaf.globalSectionsComplexInt T S ≅
      (globalSingularCochainSheafComplex ℤ T).extend ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
        ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
          (singularCochainSheafComplex ℤ T)).symm
  let hZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso
      ComplexShape.embeddingUpNat (j := k) rfl
  let cls : CohomologyClass A S m :=
    homologyAddEquiv A S m
      ((HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S) m).symm.addCommGroupIsoToAddEquiv
        ((HomologicalComplex.homologyMapIso eΓ m).symm.addCommGroupIsoToAddEquiv
          (hZ.symm.addCommGroupIsoToAddEquiv
            ((HomologicalComplex.homologyMap
              (topOpenToGlobalSingularCochainSheafComplex ℤ T) k).hom
              (ordinarySingularCohomologyEquivGlobalRaw ℤ T k x)))))
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective (K := A) (L := S) (n := m) cls
  refine ⟨z, ?_⟩
  exact sheafHypercohomologyCochainMapCompatibility_integralCocycleSpecified X n k x z hz

end
