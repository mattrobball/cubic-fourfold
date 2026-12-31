module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The universal curve `π : U ⟶ M` and the universal map `f : U ⟶ Y` over the stable-map stack
`M = M_{0,n}(Y, β)`, as morphisms of Deligne–Mumford stacks. The curve `U` is presented as the
two-fibre product of the forgetful morphism `p : M ⟶ B` and the universal prestable curve
`q : C ⟶ B`; `isLift` says that `U`, its projections and `f` restrict on the slice over `Spec ℂ`
to the tautological curve with its projections and its universal target map. The projection `π` is
proper, flat and of finite presentation, with prestable geometric fibres of genus zero. -/
@[blueprint "stable_map_universal_curve"]
structure StableMapUniversalCurve (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) where
  /-- The stack of prestable curves. -/
  base : StackInGroupoids.{0}
  /-- The universal prestable curve. -/
  family : StackInGroupoids.{0}
  /-- The forgetful morphism. -/
  p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X base
  /-- The projection of the universal prestable curve. -/
  q : StackInGroupoids.Hom family base
  /-- The structure morphism of the universal prestable curve. -/
  h : StackInGroupoids.Hom family (schemeStack (Spec (.of ℂ)))
  /-- The universal map. -/
  f : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)
  isLift : IsUniversalStableMapTargetAbsoluteLift Y n β p q h f
  isDeligneMumford : IsDeligneMumford (twoFibreProductStack p q)
  isProper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q :
    StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X)
  isFlat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
    (TauCeti.Stack.twoFiberProduct.fst p q :
      StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X)
  geometricFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X),
    ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X) x)
      (D : Scheme.{0}) (d : D ⟶ Spec (.of k)) (e : R.space ≅ yoneda.obj D),
      e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d

namespace StableMapUniversalCurve




end StableMapUniversalCurve

end HodgeAtoms.Stack
