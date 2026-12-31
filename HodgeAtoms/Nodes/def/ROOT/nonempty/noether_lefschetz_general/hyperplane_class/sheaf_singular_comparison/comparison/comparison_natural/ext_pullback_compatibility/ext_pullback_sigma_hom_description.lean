module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding `singularToConstantSheafCohomology` under `Abelian.Ext.hom` for a cocycle
representative of the associated `HomComplex` cohomology class. -/
@[blueprint "ext_pullback_sigma_hom_description"]
theorem singularToConstantSheafCohomology_hom (n : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (k : ℕ) (a : Cohomology ℤ (TopCat.of Y) k) :
    let X : TopCat.{0} := TopCat.of Y
    let C := TopCat.Sheaf AddCommGrpCat.{0} X
    letI : HasDerivedCategory C := HasDerivedCategory.standard _
    let S := (singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat
    let A := (CochainComplex.singleFunctor C 0).obj (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))
    let ε : A ⟶ S :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ X)
          ComplexShape.embeddingUpNat
    let Siso := DerivedCategory.singleFunctorIsoCompQ C 0
    let ι : TopCat.Sheaf.const X (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const X (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let pre := (DerivedCategory.singleFunctor C 0).map ι ≫
      (Siso.app (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))).hom
    let FW := TopCat.Sheaf.forget AddCommGrpCat X
    let EW := (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let GW := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
    letI : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) X
    letI : EW.Additive := by dsimp [EW]; infer_instance
    letI : GW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) X
    let eComp : FW ⋙ EW ≅ GW := Iso.refl _
    let eΓ : TopCat.Sheaf.globalSectionsComplexInt X S ≅
        (globalSingularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso GW (singularCochainSheafComplex ℤ X)
          ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
            (singularCochainSheafComplex ℤ X)).symm
    let cls : CochainComplex.HomComplex.CohomologyClass A S (k : ℤ) :=
      CochainComplex.HomComplex.homologyAddEquiv A S (k : ℤ)
        ((HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X S) (k : ℤ)).symm.addCommGroupIsoToAddEquiv
          ((HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
            (((globalSingularCochainSheafComplex ℤ X).extendHomologyIso
              ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
              ((HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℤ X) k).hom
                (ordinarySingularCohomologyEquivGlobalRaw ℤ X k a)))))
    ∀ [IsIso (DerivedCategory.Q.map ε)] (z : CochainComplex.HomComplex.Cocycle A S (k : ℤ)),
      CochainComplex.HomComplex.CohomologyClass.mk z = cls →
      (singularToConstantSheafCohomology n Y k a).hom =
        pre ≫ ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
          DerivedCategory.Q ≫
          (inv (DerivedCategory.Q.map ε) ≫
            (Siso.app (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' := by
  intro X C S A ε Siso ι pre FW EW GW eComp eΓ cls _ z hz
  let _ : HasDerivedCategory C := HasDerivedCategory.standard _
  let _ : ∀ K L : CochainComplex C ℤ,
      Localization.HasSmallLocalizedShiftedHom.{1}
        (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ K L := fun _ _ _ _ ↦
    Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
  have hmid : Localization.SmallShiftedHom.equiv _ DerivedCategory.Q cls.toSmallShiftedHom =
      ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
        DerivedCategory.Q := by
    rw [← hz, CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk]
  rw [← hmid]
  unfold singularToConstantSheafCohomology
  exact Abelian.Ext.homAddEquiv.apply_symm_apply _

end HodgeAtoms.SheafSingular
