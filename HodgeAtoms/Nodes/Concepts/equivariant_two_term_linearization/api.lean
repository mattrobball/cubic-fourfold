module

public import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization
import all HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}
variable (hX : IsDeligneMumford X)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]

/-- The source component of the arrow isomorphism induced by a two-term linearization is the
linearization of the degree `-1` term. -/
theorem EquivariantTwoTermLinearization.pullbackArrowIso_hom_left
    {action : DmStackGroupAction (S := S) (G := G) X toBase}
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    (EquivariantTwoTermLinearization.pullbackArrowIso S G hX linearization).hom.left =
      linearization.linNeg.lin.hom := by
  simp [EquivariantTwoTermLinearization.pullbackArrowIso]

/-- The target component of the arrow isomorphism induced by a two-term linearization is the
linearization of the degree `0` term. -/
theorem EquivariantTwoTermLinearization.pullbackArrowIso_hom_right
    {action : DmStackGroupAction (S := S) (G := G) X toBase}
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    (EquivariantTwoTermLinearization.pullbackArrowIso S G hX linearization).hom.right =
      linearization.linZero.lin.hom := by
  simp [EquivariantTwoTermLinearization.pullbackArrowIso]

end HodgeAtoms
