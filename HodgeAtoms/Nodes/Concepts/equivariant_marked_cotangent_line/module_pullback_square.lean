module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Compare the two composites of module pullbacks around a commuting square. -/
@[blueprint "dm_module_pullback_square"]
def dmModulePullbackSquare {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
    (c : StackInGroupoids.Hom A C) (d : StackInGroupoids.Hom C D)
    (comm : a.vcomp b = c.vcomp d) :
    dmModulePullback b hD hB ⋙ dmModulePullback a hB hA ≅
      dmModulePullback d hD hC ⋙ dmModulePullback c hC hA :=
  (dmModulePullbackComp a b hA hB hD).trans
    ((dmModulePullbackCongr hD hA comm).trans (dmModulePullbackComp c d hA hC hD).symm)

end HodgeAtoms
