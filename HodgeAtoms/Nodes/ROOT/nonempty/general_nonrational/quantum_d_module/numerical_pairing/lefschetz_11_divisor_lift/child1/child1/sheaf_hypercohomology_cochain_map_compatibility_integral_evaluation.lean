module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat

public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
open CochainComplex.HomComplex

/-- Integral evaluation on a specified class: for any integral raw homology class `v` and any
Hom-complex cocycle `z` whose cohomology class is the specified class built from `v` by the
top-open sheafification map, the inverse extension-by-zero homology identification and the
inverse global-sections comparisons, evaluating `z` at global sections and then applying the
canonical comparison and the extension-by-zero homology identification returns the top-open
sheafification of `v`. This is exactly the integral premise of the raw transport lemma, for
the evaluated class of `z` and the raw class `v`. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility_integral_evaluation"]
theorem sheafHypercohomologyCochainMapCompatibility_integralEvaluation
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (k : ℕ)
    (v : (AlgebraicTopology.Singular.globalRawSingularCochainComplex ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))).homology k)
    (z : Cocycle (TopCat.Sheaf.integerConstantSingleComplex
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)))
      (singularCochainSheafComplexInt X ℤ) (k : ℤ)) :
    let m : ℤ := k
    let T : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint X)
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
    let S := singularCochainSheafComplexInt X ℤ
    let eΓ : TopCat.Sheaf.globalSectionsComplexInt T S ≅
        (globalSingularCochainSheafComplex ℤ T).extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
          ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
            (singularCochainSheafComplex ℤ T)).symm
    let eZ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
      ComplexShape.embeddingUpNat
    let hZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso
      ComplexShape.embeddingUpNat (j := k) rfl
    let cls : CohomologyClass A S m :=
      homologyAddEquiv A S m
        ((HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S) m).symm.addCommGroupIsoToAddEquiv
          ((HomologicalComplex.homologyMapIso eΓ m).symm.addCommGroupIsoToAddEquiv
            (hZ.symm.addCommGroupIsoToAddEquiv
              ((HomologicalComplex.homologyMap
                (topOpenToGlobalSingularCochainSheafComplex ℤ T) k).hom v))))
    CohomologyClass.mk z = cls →
      hZ.hom (HomologicalComplex.homologyMap eZ.hom (k : ℤ)
          (HomologicalComplex.homologyMap
            (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S).hom (k : ℤ)
            ((homologyAddEquiv A S (k : ℤ)).symm (CohomologyClass.mk z)))) =
        HomologicalComplex.homologyMap
          (topOpenToGlobalSingularCochainSheafComplex ℤ T) k v := by
  dsimp only
  intro hz
  let T : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint X)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  haveI : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let FW := TopCat.Sheaf.forget AddCommGrpCat T
  let EW := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  haveI : FW.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} Y).Additive)) T
  haveI : EW.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      ((evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).Additive)) T
  let eComp : FW ⋙ EW ≅ G := Iso.refl _
  let A := TopCat.Sheaf.integerConstantSingleComplex T
  let S := singularCochainSheafComplexInt X ℤ
  let ev := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S
  let eΓ : TopCat.Sheaf.globalSectionsComplexInt T S ≅
      (globalSingularCochainSheafComplex ℤ T).extend ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
        ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
          (singularCochainSheafComplex ℤ T)).symm
  let eZ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
    ComplexShape.embeddingUpNat
  let hZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso
    ComplexShape.embeddingUpNat (j := k) rfl
  let topV := HomologicalComplex.homologyMap
    (topOpenToGlobalSingularCochainSheafComplex ℤ T) k v
  let cls : CohomologyClass A S (k : ℤ) :=
    homologyAddEquiv A S (k : ℤ)
      ((HomologicalComplex.homologyMapIso ev (k : ℤ)).symm.addCommGroupIsoToAddEquiv
        ((HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
          (hZ.symm.addCommGroupIsoToAddEquiv topV)))
  have hz' : CohomologyClass.mk z = cls := hz
  show hZ.hom (HomologicalComplex.homologyMap eZ.hom (k : ℤ)
        (HomologicalComplex.homologyMap ev.hom (k : ℤ)
          ((homologyAddEquiv A S (k : ℤ)).symm (CohomologyClass.mk z)))) = topV
  have hcancel {P Q : AddCommGrpCat} (i : P ≅ Q) (b : Q) :
      i.hom (i.symm.addCommGroupIsoToAddEquiv b) = b := by
    rw [Iso.addCommGroupIsoToAddEquiv_apply, Iso.symm_hom]
    exact i.inv_hom_id_apply b
  -- keym at ℤ: the second factor of eΓ has identity hom, so H(eΓ.hom) = H(eZ.hom).
  let mX := (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (FW ⋙ EW))
      (ComplexShape.up ℕ)).app (singularCochainSheafComplex ℤ T)).symm
  have keym : mX.hom = 𝟙 _ := by
    simp
    exact HomologicalComplex.extendMap_id _ _
  have hΓeq : eΓ = eZ ≪≫ mX := rfl
  have vh : HomologicalComplex.homologyMap eΓ.hom (k : ℤ) =
      HomologicalComplex.homologyMap eZ.hom (k : ℤ) := by
    rw [hΓeq]
    refine Eq.trans (HomologicalComplex.homologyMap_comp _ _ _) ?_
    refine Eq.trans (congrArg
      (fun z => HomologicalComplex.homologyMap eZ.hom (k : ℤ) ≫ z) ?_)
      (Category.comp_id _)
    exact (congrArg (HomologicalComplex.homologyMap · (k : ℤ)) keym).trans
      (HomologicalComplex.homologyMap_id _ _)
  have hEval : HomologicalComplex.homologyMap ev.hom (k : ℤ)
        ((homologyAddEquiv A S (k : ℤ)).symm (CohomologyClass.mk z)) =
      (HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
        (hZ.symm.addCommGroupIsoToAddEquiv topV) := by
    have h0 : (homologyAddEquiv A S (k : ℤ)).symm (CohomologyClass.mk z) =
        (HomologicalComplex.homologyMapIso ev (k : ℤ)).symm.addCommGroupIsoToAddEquiv
          ((HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
            (hZ.symm.addCommGroupIsoToAddEquiv topV)) := by
      rw [hz']
      exact AddEquiv.symm_apply_apply _ _
    rw [h0, ← HomologicalComplex.homologyMapIso_hom]
    exact hcancel _ _
  rw [hEval, ← vh, ← HomologicalComplex.homologyMapIso_hom]
  exact (congrArg (fun w => hZ.hom w)
    (hcancel (HomologicalComplex.homologyMapIso eΓ (k : ℤ))
      (hZ.symm.addCommGroupIsoToAddEquiv topV))).trans (hcancel hZ _)

end
