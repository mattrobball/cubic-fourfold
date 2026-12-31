module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport_unit

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u


/-- Transporting sections to a scheme chart commutes with maps of étale modules. -/
theorem chartEtaleSectionTransport_map
    (X : AlgSpace.{u}) {M N : DifferentialStackModules (ofAlgSpace X)} (v : M ⟶ N)
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
    (W : AlgebraicSpaceEtaleObject (schemeStack U.U).toSchPseudofunctor)
    (s : M.val.obj (op U.object))
    (p : ((sectionPairFunctor U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)).obj
      U.object).obj.obj (op W)) :
    let hX := algebraicSpace_isDeligneMumford X
    let hU := SDM U.U
    let φ := inducedEtaleRingedToposMorphism (X := ofAlgSpace X)
      (X' := ofAlgSpace (AlgSpace.ofScheme.obj U.U)) U.toX hX hU
    let F := Sheaf.modulePullback.{u+1} _ _ φ
    let b : dmModulePullbackObj hX hU U.toX M ⟶ dmModulePullbackObj hX hU U.toX N := F.map v
    chartEtaleSectionTransport X N U W (v.val.app (op U.object) s) p =
      b.val.app (op W) (chartEtaleSectionTransport X M U W s p) := by
  exact etalePullbackUnitOnTypes_map (Y := ofAlgSpace (AlgSpace.ofScheme.obj U.U))
    U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)
    v U.object W p s

end HodgeAtoms.Stack
