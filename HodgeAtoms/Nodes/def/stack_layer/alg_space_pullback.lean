module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.representable_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.etale_atlas

/-!
# Fibre products of algebraic spaces

The fibre product, taken in presheaves on schemes, of two algebraic spaces over a third is an
algebraic space (Stacks Project, Section 65.7, Tag 02X0).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- Fibre products of algebraic spaces are algebraic spaces: if `X`, `Y`, `Z` are algebraic
spaces (TauCeti's `IsAlgebraicSpace`) and `f : X ⟶ Z`, `g : Y ⟶ Z` are morphisms of presheaves
on schemes, then the fibre product presheaf `X ×_Z Y` is an algebraic space. -/
@[blueprint "def.stack_layer.alg_space_pullback"]
theorem isAlgebraicSpace_pullback {X Y Z : SchemePresheaf.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsAlgebraicSpace X) (hY : IsAlgebraicSpace Y) (hZ : IsAlgebraicSpace Z) :
    IsAlgebraicSpace (pullback f g) := by
  exact
    { isSheaf := isSheaf_pullback _ f g hX.isSheaf hY.isSheaf hZ.isSheaf
      representableDiagonal :=
        representableDiagonal_pullback f g hX.representableDiagonal hY.representableDiagonal
      exists_etaleAtlas :=
        exists_etaleAtlas_pullback f g hX.exists_etaleAtlas hY.exists_etaleAtlas
          hZ.representableDiagonal }

end Stack

end HodgeAtoms
