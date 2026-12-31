module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.SectionsComparisonSquareNaturality
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentModules
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.polynomial_resolution_map_standardTower

public section

open CategoryTheory Opposite Simplicial
open Stacks.CategoryTheory.Sheaf
open Stacks.CommAlgCat (standardTower standardResolution_obj_eq_standardTower)
open TauCeti.PolynomialResolution (stage)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from polynomial stages to the sheaf resolution
commutes with a varying-base square, section by section. -/
theorem affineObstruction_resolution_square
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J CommRingCat.{u}} (f : A ⟶ B) (r : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (hs : f ≫ b = a ≫ r) (U : Cᵒᵖ) (n : ℕ)
    (h : stage (A.obj.obj U) (sectionsAlgebra J f U) (n+1) =
      standardTower.{u,u} (A.obj.obj U) (sectionsAlgebra J f U) (n+1))
    (h' : stage (A'.obj.obj U) (sectionsAlgebra J r U) (n+1) =
      standardTower.{u,u} (A'.obj.obj U) (sectionsAlgebra J r U) (n+1))
    (x : stage (A.obj.obj U) (sectionsAlgebra J f U) (n+1)) :
    ((resolutionSquareMap.{u,u,u} J a b hs).resolution (op ⦋n⦌)).hom.app U
      ((sectionsResolutionComparison J f (op ⦋n⦌)).app U
        (eqToHom (standardResolution_obj_eq_standardTower.{u,u} _ (sectionsAlgebra J f U) n).symm
          (eqToHom h x))) =
    (sectionsResolutionComparison J r (op ⦋n⦌)).app U
      (eqToHom (standardResolution_obj_eq_standardTower.{u,u} _ (sectionsAlgebra J r U) n).symm
        (eqToHom h' (TauCeti.PolynomialResolution.map
          (B := sectionsAlgebra J f U) (C := sectionsAlgebra J r U)
          (a.hom.app U).hom (b.hom.app U).hom (n+1) x))) := by
  let sq := sectionsSquare.{u,u,u} J a b hs U
  let e := standardResolution_obj_eq_standardTower.{u,u} _ (sectionsAlgebra J f U) n
  let e' := standardResolution_obj_eq_standardTower.{u,u} _ (sectionsAlgebra J r U) n
  let y := eqToHom e.symm (eqToHom h x)
  refine (resolutionSectionsComparison_square.{u,u,u} J a b hs U (op ⦋n⦌) y).trans ?_
  apply congrArg (fun z => ((resolutionSectionsComparison J r U).app (op ⦋n⦌)).hom z)
  refine (Stacks.CommAlgCat.standardResolutionSquareMap_apply.{u,u,u} sq n y).trans ?_
  apply congrArg (fun z => eqToHom e'.symm z)
  obtain ⟨_, _, hm⟩ := polynomialResolution_map_standardTower sq (n+1)
  refine Eq.trans ?_ (hm x).symm
  apply congrArg (Stacks.CommAlgCat.standardTowerMap.{u,u,u} sq (n+1))
  exact Stacks.CommAlgCat.eqToHom_symm_eqToHom_apply e.symm _

end HodgeAtoms.Stack
