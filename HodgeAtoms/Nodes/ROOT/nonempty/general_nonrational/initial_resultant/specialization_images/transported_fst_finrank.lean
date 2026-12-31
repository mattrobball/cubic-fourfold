module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- The first transported Hodge subspace has the cardinality of any of its bases. -/
theorem transportedHodgeSpaces_fst_finrank (Z : SmoothProjectiveComplexVariety)
    {J : Type} [Fintype J] (φ : Module.Basis J ℂ (hodgeClassSpaces Z).1.1) :
    Module.finrank ℂ (transportedHodgeSpaces Z).1 = Fintype.card J := by
  have hsub : (transportedHodgeSpaces Z).1 =
      (hodgeClassSpaces Z).1.1.map (complexPointULiftToBetti Z.over).toLinearMap :=
    congrArg Prod.fst (transportedHodgeSpaces_eq Z)
  have hmap : Module.finrank ℂ
      ((hodgeClassSpaces Z).1.1.map (complexPointULiftToBetti Z.over).toLinearMap) =
      Module.finrank ℂ (hodgeClassSpaces Z).1.1 :=
    LinearEquiv.finrank_map_eq (complexPointULiftToBetti Z.over) (hodgeClassSpaces Z).1.1
  rw [hsub, hmap, Module.finrank_eq_card_basis φ]

end HodgeAtoms
