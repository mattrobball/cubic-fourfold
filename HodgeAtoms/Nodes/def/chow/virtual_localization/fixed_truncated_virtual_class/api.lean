module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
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
  (x : (equivariantChowTotalModule D.fixed : Type _))

theorem fixedTruncatedVirtualClass_iff : FixedTruncatedVirtualClass R x ↔
  let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
  let F := D.fixed.toStackOver
  let X := D.ambient.toStackOver
  let i := D.underlyingInclusion
  let hF := D.inclusion.isDM.1
  let hX := D.space.isDM.1
  let hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
  let W := R.moving.weights
  let a := trivialDmStackGroupAction T D.inclusion.stack
  let cell : (i.left ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (Base k).X.toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 _ := eqToIso (Over.w i) ≪≫ (Pseudofunctor.StrongTrans.rightUnitor F.toBase).symm
  ∃ (C : RelativeDmCotangentPresentation F.toBase)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) T.X hF a (W.summand 1)
      (groupSchemeActionProduct_isDeligneMumford T F hF) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford T F hF) (smallEtaleHasDerivedCategory _)),
    let cot := (RelativeDmCotangentDescent hX hF hS hS X.toBase F.toBase i.left
      (𝟙 (Base k).X.toSchPseudofunctor) cell D.theory.presentation C).val
    let ψ := (W.split 1).i ≫ (eqToIso D.restrictedComplex_spec).hom ≫
      dmTruncatedPullback i.left hX hF D.theory.phi ≫
      (DerivedCategory.TStructure.t.truncGE (-1)).map cot
    IsEquivariantDerivedHom hF a d R.moving.descent (W.split 1).i ∧
    ComponentwiseTruncatedVirtualClass D.fixed T (splitTorusOverSpecIso k (ULift (Fin 1))).inv
      a C ψ d x := by
  delta FixedTruncatedVirtualClass
  -- Compare the propositions directly after unfolding only the defining predicate.
  set_option backward.isDefEq.respectTransparency true in
    with_unfolding_none
      apply Iff.of_eq
      apply_rfl

end HodgeAtoms
