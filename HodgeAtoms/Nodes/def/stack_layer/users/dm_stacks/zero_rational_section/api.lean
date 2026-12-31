module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zero rational section is the germ represented on the whole point space by the
everywhere-zero family. -/
theorem zeroRationalSection_eq_mk (X : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    zeroRationalSection X M =
      rationalSection.mk
        ⟨⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
            @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩,
          ⟨fun V => (0 : M.val.presheaf.obj (Opposite.op V.unop.1)),
            fun _ => map_zero (M.val.presheaf.map _).hom⟩⟩ := by
  rfl

end HodgeAtoms.Stack
