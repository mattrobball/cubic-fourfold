module

public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import all HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Quasi-compactness is compactness after each affine scheme test. -/
theorem isQuasiCompactHom_iff {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) :
    IsQuasiCompactHom q ↔ ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T),
      CompactSpace (Points (pullback q (yoneda.map s))) :=
  Iff.rfl

end HodgeAtoms.Stack
