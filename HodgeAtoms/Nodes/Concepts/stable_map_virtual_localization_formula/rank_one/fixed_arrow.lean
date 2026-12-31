module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization

/-!
# The truncated weight-zero obstruction arrow on the fixed stack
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
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

/-- The inclusion of the fixed stack commutes with the structure maps. -/
noncomputable def TorusObstructionFixedData.inclusionCell (D : TorusObstructionFixedData k) :
    (D.underlyingInclusion.left ≫ D.space.toStackOver.toBase :
      D.fixed.toStackOver.X.toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      D.fixed.toStackOver.toBase ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor :=
  eqc (Over.w D.underlyingInclusion) ≪≫
    (Pseudofunctor.StrongTrans.rightUnitor D.fixed.toStackOver.toBase).symm

/-- The defining equation of `TorusObstructionFixedData.inclusionCell`. -/
theorem TorusObstructionFixedData.inclusionCell_eq (D : TorusObstructionFixedData k) :
    D.inclusionCell = eqc (Over.w D.underlyingInclusion) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor D.fixed.toStackOver.toBase).symm :=
  (rfl)

/-- The truncated obstruction arrow on the weight-zero summand of the restriction to the fixed
stack. -/
noncomputable def MovingBundleResolution.fixedArrow (R : MovingBundleResolution D)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase) :
    R.moving.weights.summand 1 ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (C.cotangentObject D.inclusion.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) :=
  (R.moving.weights.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom ≫
    restrictTruncatedArrow D.space.isDM.1 D.inclusion.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      D.underlyingInclusion.left D.inclusionCell D.theory.presentation C D.theory.phi

/-- The defining equation of `MovingBundleResolution.fixedArrow`. -/
theorem MovingBundleResolution.fixedArrow_eq (R : MovingBundleResolution D)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase) :
    R.fixedArrow C = (R.moving.weights.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom ≫
      restrictTruncatedArrow D.space.isDM.1 D.inclusion.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
        D.underlyingInclusion.left D.inclusionCell D.theory.presentation C D.theory.phi :=
  (rfl)

end HodgeAtoms
