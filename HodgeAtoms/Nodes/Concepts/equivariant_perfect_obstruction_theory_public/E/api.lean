module
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
import all HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
universe u
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY}
variable {hX : IsDeligneMumford X.X} {hY : IsAlgebraicStack Y.X}
variable {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
variable {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X} {hFlat : Flat G.hom}
variable (pot : EquivariantPerfectObstructionTheory m hX hY hGX hGY hFlat)

/-- The derived object of an equivariant perfect obstruction theory is the image in the derived
category of the two-term resolution of its underlying theory. -/
theorem EquivariantPerfectObstructionTheory.E_eq :
    pot.E = DerivedCategory.Q.obj pot.underlying.resolution := rfl

end HodgeAtoms
