module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.relative_cone_ambient_comparison_data
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard

/-- A compatible change of scheme charts with a smooth map of their ambient schemes. -/
structure NormalSheafChartChange {X S : StackInGroupoids.{0}}
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (schemeMapComp : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g)
    (chart' chart : RelativeConeEmbeddingChart p) where
  ambient : RelativeConeAmbientComparisonData chart chart'
  overX : (normalSheafChartEtaleObject chart').object ⟶ (normalSheafChartEtaleObject chart).object
  overXMap : overX.φ = AlgSpace.ofScheme.map ambient.chartMap
  sourceCell : (show (schemeStack chart'.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor
    from chart'.toSource) ≅ HodgeAtoms.schemeStackMap ambient.chartMap ≫ chart.toSource
  sourceCellApp : ∀ (T : Scheme.{0}ᵒᵖ) (x : T.unop ⟶ chart'.U),
    HEq (overX.α T x).hom
      ((Pseudofunctor.StrongTrans.isoApp sourceCell ⟨T⟩).hom.toNatTrans.app
        (ULift.up (Discrete.mk x)))
  coherent :
    let representedMap {V W : Scheme.{0}} (f : V ⟶ W) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap f
    chart'.overTarget =
      whiskerLeftIso (representedMap chart'.i) ambient.overTarget.symm ≪≫
        (associator (representedMap chart'.i) (representedMap ambient.ambientMap)
          chart.toTarget).symm ≪≫
        whiskerRightIso
          ((schemeMapComp chart'.i ambient.ambientMap).symm ≪≫
            eqToIso (congrArg representedMap ambient.commutingSquare) ≪≫
            schemeMapComp ambient.chartMap chart.i) chart.toTarget ≪≫
        associator (representedMap ambient.chartMap) (representedMap chart.i)
          chart.toTarget ≪≫
        whiskerLeftIso (representedMap ambient.chartMap) chart.overTarget ≪≫
        (associator (representedMap ambient.chartMap) chart.toSource p).symm ≪≫
        whiskerRightIso sourceCell.symm p




-- Keep the dependent chart bindings in their elaborated form for kernel checking.

end HodgeAtoms.Stack
