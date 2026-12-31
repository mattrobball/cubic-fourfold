module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
  (x : (equivariantChowTotalModule D.fixed : Type _))

/-- The fixed truncated virtual class is the componentwise virtual class of the canonical
obstruction morphism of the fixed stack. -/
theorem fixedTruncatedVirtualClass_iff_arrow : FixedTruncatedVirtualClass R x ↔
  let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
  let F := D.fixed.toStackOver
  let hF := D.inclusion.isDM.1
  let W := R.moving.weights
  let a := trivialDmStackGroupAction T D.inclusion.stack
  ∃ (C : RelativeDmCotangentPresentation F.toBase)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) T.X hF a (W.summand 1)
      (groupSchemeActionProduct_isDeligneMumford T F hF) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford T F hF) (smallEtaleHasDerivedCategory _)),
    IsEquivariantDerivedHom hF a d R.moving.descent (W.split 1).i ∧
    ComponentwiseTruncatedVirtualClass D.fixed T (splitTorusOverSpecIso k (ULift (Fin 1))).inv
      a C (fixedObstructionArrow R C) d x := by
  delta FixedTruncatedVirtualClass fixedObstructionArrow
  -- Compare the propositions directly after unfolding only the two definitions.
  set_option backward.isDefEq.respectTransparency true in
    with_unfolding_none
      apply Iff.of_eq
      apply_rfl

end HodgeAtoms
