module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- The absolute target map and normalized nodal trace data on a comparison of the universal
stable-map square. -/
@[blueprint "universal_cotangent_morphism_descent_core_data"]
structure UniversalCotangentMorphismDescentCoreData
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
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) where
  hM : IsDeligneMumford (stableMapDMRealization Y n β).X
  hU : IsDeligneMumford (twoFibreProductStack p q)
  hB : IsAlgebraicStack B
  hC : IsAlgebraicStack C
  hY : IsDeligneMumford (schemeStack Y.scheme)
  hS : IsDeligneMumford (schemeStack (Spec (.of ℂ)))
  hp' : IsRepresentableWith (fun _ _ _ => True)
    (TauCeti.Stack.twoFiberProduct.snd p q : StackInGroupoids.Hom (twoFibreProductStack p q) C)
  F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)
  eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := (twoFibreProductStack p q).toSchPseudofunctor)
    (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor))
    (F.vcomp (schemeStackMap Y.structureMap))
      ((TauCeti.Stack.twoFiberProduct.snd p q : StackInGroupoids.Hom (twoFibreProductStack p q) C).vcomp h)
  tr : SchemeNodalTraceFamily.{0}
  system : NodalTraceDescentSystem tr
  hc : let π : StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst p q
    hasAffineNodalSchemeCharts π
  absoluteLiftComparison :
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F
  normalizedTrace : IsNormalizedSchemeTraceFamily tr

end HodgeAtoms.Stack
