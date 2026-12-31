module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

/-- The two displayed composites from the derived single-functor image of the target
constant sheaf with coefficient `ULift ℤ` to the localization of the pulled-back
degree-zero constant complex with coefficient `ℤ` are equal. -/
@[blueprint "ext_pullback_derived_prefix"]
theorem ext_pullback_derived_prefix {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(Opens.map g).IsContinuous (Opens.grothendieckTopology Z')
      (Opens.grothendieckTopology Y')]
    [RepresentablyFlat (Opens.map g)]
    [PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} g)]
    [PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} g)]
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let CY := TopCat.Sheaf AddCommGrpCat.{0} Y'
    let CZ := TopCat.Sheaf AddCommGrpCat.{0} Z'
    letI : HasDerivedCategory CY := HasDerivedCategory.standard _
    letI : HasDerivedCategory CZ := HasDerivedCategory.standard _
    let e := Adjunction.leftAdjointUniq
      (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight
          (Iso.refl _))
      (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop)
    let AY := (CochainComplex.singleFunctor CY 0).obj
      (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj
      (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let phiA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let SY_iso := DerivedCategory.singleFunctorIsoCompQ CY 0
    let iY : TopCat.Sheaf.const Y' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Y').map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let iZ : TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Z').map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let leftComposite :=
      (DerivedCategory.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of (ULift ℤ))) ≫
        (DerivedCategory.singleFunctorIsoCompQ CY 0).hom.app
          (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ≫
        F.mapDerivedCategoryFactors.inv.app
          ((CochainComplex.singleFunctor CZ 0).obj
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ≫
        F.mapDerivedCategory.map
          (DerivedCategory.Q.map ((CochainComplex.singleFunctor CZ 0).map iZ)) ≫
        F.mapDerivedCategoryFactors.hom.app AZ
    let rightComposite :=
      SY_iso.hom.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of (ULift ℤ))) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor CY 0).map iY) ≫
        DerivedCategory.Q.map phiA
    leftComposite = rightComposite := by
  letI : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat Y') := HasDerivedCategory.standard _
  letI : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat Z') := HasDerivedCategory.standard _
  let e := Adjunction.leftAdjointUniq
    (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat g)).ofNatIsoRight
        (Iso.refl _))
    (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat isTerminalTop)
  let F := TopCat.Sheaf.pullback AddCommGrpCat g
  let CY := TopCat.Sheaf AddCommGrpCat Y'
  let CZ := TopCat.Sheaf AddCommGrpCat Z'
  let i : AddCommGrpCat.of (ULift ℤ) ⟶ AddCommGrpCat.of ℤ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let iY := (TopCat.Sheaf.constantFunctor Y').map i
  let iZ := (TopCat.Sheaf.constantFunctor Z').map i
  have he : iY ≫ e.inv.app (AddCommGrpCat.of ℤ) =
      e.inv.app (AddCommGrpCat.of (ULift ℤ)) ≫ F.map iZ := by
    simpa only [Functor.comp_map] using e.inv.naturality i
  simp only [e, F, i, iY, iZ] at he
  have hsingleMap :
      (CochainComplex.singleFunctor CY 0).map iY ≫
          (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) =
        (CochainComplex.singleFunctor CY 0).map
            (e.inv.app (AddCommGrpCat.of (ULift ℤ))) ≫
          (CochainComplex.singleFunctor CY 0).map (F.map iZ) := by
    simpa only [Functor.map_comp] using
      congrArg (fun f => (CochainComplex.singleFunctor CY 0).map f) he
  simp only [e, F, i, iY, iZ] at hsingleMap
  have hsm :
      (CochainComplex.singleFunctor CY 0).map (F.map iZ) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) =
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ))) ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((CochainComplex.singleFunctor CZ 0).map iZ)) := by
    simpa only [Functor.comp_map] using
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.naturality iZ
  have hsingle :
      (DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat Y') 0).map
          (e.inv.app (AddCommGrpCat.of (ULift ℤ))) =
        DerivedCategory.Q.map
          ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat Y') 0).map
            (e.inv.app (AddCommGrpCat.of (ULift ℤ)))) := by
    simpa only [DerivedCategory.singleFunctorIsoCompQ_hom_app, Category.id_comp,
      Category.comp_id, Functor.comp_map] using
      (DerivedCategory.singleFunctorIsoCompQ (TopCat.Sheaf AddCommGrpCat Y') 0).hom.naturality
        (e.inv.app (AddCommGrpCat.of (ULift ℤ)))
  simp only [e] at hsingle
  simp only [DerivedCategory.singleFunctorIsoCompQ_hom_app]
  rw [Functor.mapDerivedCategoryFactors_hom_naturality]
  simp
  erw [hsingle]
  simp only [← Functor.map_comp]
  apply congrArg DerivedCategory.Q.map
  erw [← hsm]
  conv_lhs => rw [← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  erw [← hsingleMap]
  rfl

end HodgeAtoms.SheafSingular
