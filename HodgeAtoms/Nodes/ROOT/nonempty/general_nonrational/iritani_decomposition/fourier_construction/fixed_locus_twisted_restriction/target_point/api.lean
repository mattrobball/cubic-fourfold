module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_point

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false

/-- Expand the data of the action at the chosen point. -/
theorem bigJFixed_target_point_iff {S : Scheme.{0}} {T J : StackInGroupoids.{0}}
    (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom (schemeStack S) J)
    (K : D[schemeStack S])
    (α : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K)
    (r : StackInGroupoids.Hom (schemeStack S) (schemeStack S))
    (b : (dmStackDerivedPullback r hS hS).obj K ⟶
      (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) hS hS).obj K) :
    bigJFixed_target_point hS hT p a group point K α r b ↔
    ∃ (w : StackInGroupoids.Hom (schemeStack S) T)
      (hp : Cell(schemeStack S,schemeStack S;w.vcomp p,Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))
      (ha : Cell(schemeStack S,schemeStack S;w.vcomp a,r)),
      w.vcomp group = point ∧ bigJFixed_target_coefficient hS hT hS p a w hp ha K α b := Iff.rfl

end HodgeAtoms.Stack
