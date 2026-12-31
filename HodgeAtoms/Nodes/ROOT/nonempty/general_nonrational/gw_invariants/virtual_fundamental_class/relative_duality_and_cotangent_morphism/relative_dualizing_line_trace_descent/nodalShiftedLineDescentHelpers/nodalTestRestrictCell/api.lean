module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- Formula for restriction of the test comparison. -/
theorem nodalTestRestrictCell_def
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U V : NodalSchemeChart f)
    {A D : Scheme.{u}} (g : D ⟶ A) (i : A ⟶ U.curve) (j : A ⟶ V.curve)
    (c : Cell(schemeStack A, X; (schemeStackMap i).vcomp U.toCurve,
      (schemeStackMap j).vcomp V.toCurve)) :
    nodalTestRestrictCell U V g i j c =
    (
      let a : Cell(schemeStack D, schemeStack U.curve; schemeStackMap (g ≫ i),
          (schemeStackMap g).vcomp (schemeStackMap i)) := eqToIso (schemeStackMap_comp_eq g i)
      let b : Cell(schemeStack D, schemeStack V.curve; schemeStackMap (g ≫ j),
          (schemeStackMap g).vcomp (schemeStackMap j)) := eqToIso (schemeStackMap_comp_eq g j)
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) a U.toCurve ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap g) (schemeStackMap i) U.toCurve ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap g) c ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap g) (schemeStackMap j) V.toCurve).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b.symm V.toCurve) := by rfl

end HodgeAtoms
