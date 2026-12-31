module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class.api

/-!
# Virtual classes of the weight-zero arrow
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

/-- A componentwise class of the weight-zero arrow is a fixed virtual class. -/
theorem MovingBundleResolution.fixedTruncatedVirtualClass_of_fixedArrow (R : MovingBundleResolution D)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X
      D.inclusion.isDM.1 (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack)
      (R.moving.weights.summand 1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack) D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack) D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (hd : IsEquivariantDerivedHom D.inclusion.isDM.1
      (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack) d R.moving.descent
      (R.moving.weights.split 1).i)
    (z : (equivariantChowTotalModule D.fixed : Type _))
    (hz : ComponentwiseTruncatedVirtualClass D.fixed Spl(k, 1)
      (splitTorusOverSpecIso k (ULift (Fin 1))).inv
      (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack) C (R.fixedArrow C) d z) :
    FixedTruncatedVirtualClass R z := by
  refine (fixedTruncatedVirtualClass_iff R z).mpr ⟨C, d, hd, ?_⟩
  convert hz using 3
  rw [R.fixedArrow_eq, restrictTruncatedArrow_eq, D.inclusionCell_eq]
  congr

end HodgeAtoms
