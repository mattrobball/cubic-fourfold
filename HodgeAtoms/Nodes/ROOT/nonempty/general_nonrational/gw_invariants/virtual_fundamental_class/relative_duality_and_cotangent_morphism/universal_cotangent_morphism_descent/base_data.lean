module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.core_data
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- The geometric and trace data on a comparison of the universal stable-map square,
including the absolute target map and the hypotheses needed for nodal trace duality. -/
@[blueprint "universal_cotangent_morphism_descent_base_data"]
structure UniversalCotangentMorphismDescentBaseData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) extends
    UniversalCotangentMorphismDescentCoreData Y n β p q h iU eAbs where
  proper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q)
  flat : IsRepresentableWith (HoldsViaSome @Flat) (TauCeti.Stack.twoFiberProduct.fst p q)
  locallyOfFinitePresentation :
    IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation)
      (TauCeti.Stack.twoFiberProduct.fst p q)
  hFlatQ : IsRepresentableWith (HoldsViaSome @Flat) q
  hPullback : twoFibreProductObjectwiseCartesian p q

end HodgeAtoms.Stack
