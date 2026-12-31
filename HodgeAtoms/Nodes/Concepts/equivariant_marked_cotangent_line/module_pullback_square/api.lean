module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import all HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The comparison of the two composites of pullbacks around a commuting square is made of the two
composition isomorphisms and the comparison of the equal maps. -/
theorem dmModulePullbackSquare_def {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
    (c : StackInGroupoids.Hom A C) (d : StackInGroupoids.Hom C D)
    (comm : a.vcomp b = c.vcomp d) :
    dmModulePullbackSquare hA hB hC hD a b c d comm =
      (dmModulePullbackComp a b hA hB hD).trans
        ((dmModulePullbackCongr hD hA comm).trans (dmModulePullbackComp c d hA hC hD).symm) := by
  unfold dmModulePullbackSquare
  rfl

end HodgeAtoms
