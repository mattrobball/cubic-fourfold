module

public import Mathlib.CategoryTheory.Comma.Arrow

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Module and dual transport data for a change of charts: realization commutes
with quasicoherent pullback up to isomorphism, flat restriction pulls the module
map back, and duality commutes with flat restriction to produce the transposed arrow. -/
structure NormalChartModuleChange {Q Q' M M' : Type*}
    [Category* Q] [Category* Q'] [Category* M] [Category* M']
    (pullback : Q ⥤ Q') (realize : Q ⥤ M) (realize' : Q' ⥤ M') (restrict : M ⥤ M')
    (dual : Mᵒᵖ ⥤ M) (dual' : M'ᵒᵖ ⥤ M')
    {d : Arrow Q} {d' : Arrow Q'} (onQC : pullback.mapArrow.obj d ⟶ d')
    (transposed : Arrow M) (transposed' : Arrow M') where
  realization : pullback ⋙ realize' ≅ realize ⋙ restrict
  onFlat : restrict.mapArrow.obj (realize.mapArrow.obj d) ⟶ realize'.mapArrow.obj d'
  onFlatLeft : onFlat.left = realization.inv.app d.left ≫ realize'.map onQC.left
  onFlatRight : onFlat.right = realization.inv.app d.right ≫ realize'.map onQC.right
  dualRestriction : dual ⋙ restrict ≅ restrict.op ⋙ dual'
  transposedLeft : transposed.left = dual.obj (op (realize.obj d.right))
  transposedRight : transposed.right = dual.obj (op (realize.obj d.left))
  transposed'Left : transposed'.left = dual'.obj (op (realize'.obj d'.right))
  transposed'Right : transposed'.right = dual'.obj (op (realize'.obj d'.left))
  transpose : transposed' ⟶ restrict.mapArrow.obj transposed
  transposeLeft : HEq transpose.left (dual'.map onFlat.right.op ≫
    dualRestriction.inv.app (op (realize.obj d.right)))
  transposeRight : HEq transpose.right (dual'.map onFlat.left.op ≫
    dualRestriction.inv.app (op (realize.obj d.left)))

end HodgeAtoms.Stack
