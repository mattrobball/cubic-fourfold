module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import all HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- The total equivariant Chow map sends the `i`-th summand inclusion of a class to the
`degree i` summand inclusion of its image under the degree-`i` map. -/
theorem equivariantChowTotalMap_lof (Z Y : AffineEquivariantDMStack k r) (degree : ℤ → ℤ)
    (F : ∀ i, EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup Y (degree i)) (i : ℤ)
    (x : EquivariantChowGroup Z i) :
    equivariantChowTotalMap Z Y degree F
        (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i x) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Y v) (degree i) (F i x) := by
  simp only [equivariantChowTotalMap]
  exact DirectSum.toModule_lof (M := fun v => EquivariantChowGroup Z v) ℚ i x

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Total flat pullback on the inclusion of a class of degree `i`. -/
theorem equivariantChowTotalFlat_lof (Z Y : AffineEquivariantDMStack k r)
    (h : Z.action.action ⟶ Y.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action h).left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action h).left d) (i : ℤ)
    (x : EquivariantChowGroup Y i) :
    equivariantChowTotalFlat (k := k) (r := r) Z Y h hf d hd
        (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Y v) i x) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) (i + (d : ℤ))
        (equivariantChowFlatPullback Z Y h hf d hd i x) :=
  equivariantChowTotalMap_lof _ _ _ _ _ _

/-- Total refined Gysin on the inclusion of a class of degree `i`. -/
theorem equivariantChowTotalGysin_lof (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ) (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hCartesian : ∀ x, (α.app x).toFunctor.IsEquivalence) (i : ℤ)
    (x : EquivariantChowGroup Z i) :
    equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W j g d hj α hCartesian
        (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i x) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) (i - (d : ℤ))
        (equivariantChowRefinedGysin Y' Y Z W j g d hj α hCartesian i x) :=
  equivariantChowTotalMap_lof _ _ _ _ _ _

end HodgeAtoms.Stack
