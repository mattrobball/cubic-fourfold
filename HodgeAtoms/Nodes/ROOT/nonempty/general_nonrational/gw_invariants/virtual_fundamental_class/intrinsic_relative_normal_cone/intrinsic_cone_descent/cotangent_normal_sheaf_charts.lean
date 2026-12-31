module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option genInjectivity false in
set_option genSizeOf false in
/-- The cotangent translation quotients and conormal atlases, identified
equivariantly with the restrictions of one normal stack. -/
@[blueprint "HodgeAtoms.Stack.CotangentNormalSheafCharts"]
structure CotangentNormalSheafCharts
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    {B : Scheme.{u}} (pX : StackInGroupoids.Hom X (schemeStack B)) where
  targetAlgebraic : IsAlgebraicStack S
  targetAtlas : SmoothAtlas S.toSchPseudofunctor
  normal : StackInGroupoids.{u}
  projection : StackInGroupoids.Hom normal X
  action : HodgeAtoms.Cones.PointedContractingA1Action X normal projection pX
  cotangent : (c : RelativeConeEmbeddingChart p) → QuasicoherentSheaf c.U
  conormalQC : ∀ c : RelativeConeEmbeddingChart p,
    ((@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj).IsQuasicoherent
  differential : ∀ c : RelativeConeEmbeddingChart p,
    (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ (cotangent c).1
  cotangentModel : ∀ c : RelativeConeEmbeddingChart p,
    IsChartCotangentDifferential targetAlgebraic targetAtlas c (cotangent c).1 (differential c)
  quotient : (c : RelativeConeEmbeddingChart p) → StackOver c.U
  ground : ∀ c : RelativeConeEmbeddingChart p, c.U ⟶ B
  baseOver : ∀ c : RelativeConeEmbeddingChart p,
    (c.toSource ≫ pX : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor) ≅ schemeStackMap (ground c)
  atlas : ∀ c : RelativeConeEmbeddingChart p,
    let I : QuasicoherentSheaf c.U :=
      ⟨(@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj, conormalQC c⟩
    (schemeStack ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X.left).toSchPseudofunctor ⟶
      (quotient c).X.toSchPseudofunctor
  atlasModel : ∀ c : RelativeConeEmbeddingChart p,
    let I : QuasicoherentSheaf c.U :=
      ⟨(@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj, conormalQC c⟩
    isConormalQuotientAtlas (⟨differential c⟩ : I ⟶ cotangent c) (quotient c) (atlas c)
  equivalence : ∀ c : RelativeConeEmbeddingChart p,
    Bicategory.Equivalence (quotient c).X.toSchPseudofunctor
      (twoFibreProductStack projection c.toSource).toSchPseudofunctor
  quotientAction : ∀ c : RelativeConeEmbeddingChart p,
    HodgeAtoms.Cones.PointedContractingA1Action (schemeStack c.U) (quotient c).X
      (quotient c).toBase (schemeStackMap (ground c))
  equivariant : ∀ c : RelativeConeEmbeddingChart p,
    HodgeAtoms.Cones.EquivariantMorphism (quotientAction c)
      (action.pullback c.toSource (schemeStackMap (ground c)) (baseOver c))
  equivariantEquivalence : ∀ c, (equivariant c).φ = (equivalence c).hom

end HodgeAtoms.Stack
