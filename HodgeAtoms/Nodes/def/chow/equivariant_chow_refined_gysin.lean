module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin

import HodgeAtoms.Nodes.def.chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.def.chow.eg_gysin_independent
import HodgeAtoms.Nodes.def.chow.eg_mixed_gysin_common

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp







/-- Let `j : Y' → Y` be the given equivariant representable regular closed immersion of
codimension `d`, let `g : Z → Y` be the test map, and let `α` identify `W` equivariantly with
the 2-fibre product `Z ×_Y Y'`. If `Z` and `W` are nonempty and an Edidin–Graham pair is
stable for input degree `i` on `Z` and output degree `i - d` on `W`, then the linear map
`equivariantChowRefinedGysin : A_i^T(Z) →ₗ[ℚ] A_{i-d}^T(W)` equals
`equivariantChowRefinedGysinAtStablePair`. The latter is obtained by applying ordinary refined
Gysin on the mixed spaces and transporting the result through evaluation on `Z` and `W`. -/
theorem equivariantChowRefinedGysin_atAnyStablePair (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : W.toStackOver.chowDimension - (i - (d : ℤ)) < (aZ.codim : ℤ)) :
    equivariantChowRefinedGysin Y' Y Z W j g d hj α hFib i =
      equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW aZ stable := by
  obtain ⟨b, sb, hb⟩ := equivariantChowRefinedGysin_exists_stablePair Y' Y Z W j g d hj α hFib i hZ hW
  exact hb.trans (equivariantChowRefinedGysinAtStablePair_independent Y' Y Z W j g d hj α hFib i
    hZ hW b aZ sb stable (egMixedGysin_common Y' Y Z W j g d hj α hFib i b aZ sb stable))


end HodgeAtoms.Stack
