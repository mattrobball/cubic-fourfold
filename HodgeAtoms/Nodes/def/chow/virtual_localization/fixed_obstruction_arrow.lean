module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion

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

/-- The canonical obstruction morphism of the fixed stack: the part of weight zero of the restricted
complex `Li^*E`, followed by the restriction of the obstruction morphism of `X` and the truncated
cotangent morphism of the inclusion `i`. -/
@[blueprint "fixed_obstruction_arrow"]
def fixedObstructionArrow (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase) :
    R.moving.weights.summand 1 ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (C.cotangentObject D.inclusion.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) :=
  let F := D.fixed.toStackOver
  let X := D.ambient.toStackOver
  let i := D.underlyingInclusion
  let hF := D.inclusion.isDM.1
  let hX := D.space.isDM.1
  let hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
  let W := R.moving.weights
  let cell : (i.left ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (Base k).X.toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 _ := eqToIso (Over.w i) ≪≫ (Pseudofunctor.StrongTrans.rightUnitor F.toBase).symm
  let cot := (RelativeDmCotangentDescent hX hF hS hS X.toBase F.toBase i.left
    (𝟙 (Base k).X.toSchPseudofunctor) cell D.theory.presentation C).val
  let ψ := (W.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom ≫
    dmTruncatedPullback i.left hX hF D.theory.phi ≫
    (DerivedCategory.TStructure.t.truncGE (-1)).map cot
  ψ

end HodgeAtoms
