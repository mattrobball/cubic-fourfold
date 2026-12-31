module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}


/-- Pulling back a coefficient class along an equivariant map gives the same
coefficient on the source. The two structure maps of each test are isomorphic. -/
theorem equivariantChowCoefficientMap_pullback (X Y : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Y.action.action) (a : EquivariantChowCoefficients.{u} r) :
    equivariantOpPullback f (equivariantChowCoefficientMap Y a) = equivariantChowCoefficientMap X a := by
  apply Subtype.ext
  funext ⟨Z, g⟩
  let c := equivariantChowCoefficientRing (k := k) (r := r) a
  change c.val (EquivariantChowTest.mk Z ((g ≫ f) ≫ equivariantChowToPoint Y)) =
    c.val (EquivariantChowTest.mk Z (g ≫ equivariantChowToPoint X))
  apply (equivariantOperationalChow_isNatural _ c).1
  have uniq := Classical.choose_spec ((Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).2.2 Z)
  obtain ⟨eY⟩ := uniq ((g ≫ f) ≫ equivariantChowToPoint Y)
  obtain ⟨eX⟩ := uniq (g ≫ equivariantChowToPoint X)
  exact ⟨eY.symm ≪≫ eX⟩


end HodgeAtoms.Stack
