module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

theorem chartSheafification_postcompose_app (P : Scheme.{u}) (N : P.Modules)
    (F : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1))
    (G : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1))
    (g : F ⟶ G) (f : (nativeZariskiModuleLift P).obj N ⟶ F) (W : (AsSmall.{u+1} P.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift P).obj N).obj W) :
    (((PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
      ((nativeZariskiPresheafLift P).obj N) G) (f ≫ g)).app W s =
    g.val.app W ((((PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
      ((nativeZariskiPresheafLift P).obj N) F) f).app W s) := by
  erw [Adjunction.homEquiv_naturality_right]
  rfl

end HodgeAtoms.Stack
