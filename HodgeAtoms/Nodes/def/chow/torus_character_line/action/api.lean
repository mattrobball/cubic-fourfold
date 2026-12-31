module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
import all HodgeAtoms.Nodes.«def».chow.torus_character_line.action
import HodgeAtoms.Nodes.«def».chow.torus_character_line.character_map_add
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-! # The character unit is additive in the character -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup
open CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}

local notation "T" => Grp.X Tgrp

/-- The character unit of a sum of characters is the product of the character units. -/
theorem charUnit_add (split : Tgrp ≅ splitTorusOver S σ) (χ ψ : σ →₀ ℤ) {U : Over S}
    (g : U ⟶ T) :
    charUnit split (χ + ψ) g = charUnit split χ g * charUnit split ψ g := by
  have hGm : charGmPoint split (χ + ψ) g =
      charGmPoint split χ g * charGmPoint split ψ g := by
    show charPoint split g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (χ + ψ)).hom.hom =
      (charPoint split g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap χ).hom.hom) *
        (charPoint split g ≫ (TauCeti.SplitTorus.characterGroupSchemeMap ψ).hom.hom)
    rw [characterGroupSchemeMap_add, MonObj.comp_mul]
  show multiplicativeGroupSchemePointsAlgΓMulEquiv _ (charGmPoint split (χ + ψ) g) = _
  rw [hGm]
  exact map_mul _ _ _

end HodgeAtoms.Stack
