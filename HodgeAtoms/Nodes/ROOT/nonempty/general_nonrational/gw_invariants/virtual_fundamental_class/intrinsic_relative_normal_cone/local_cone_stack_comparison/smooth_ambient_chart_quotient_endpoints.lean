module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_comparison_providers_public.RelativeConeSmoothAmbientComparisonProvider
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_cotangent_transition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

/-- Transport the provider's quotient map from its source quotient to its target
quotient along the recorded refinement equality, yielding a map between the
source and target quotients over `T`. -/
def RelativeConeSmoothAmbientComparisonProvider.quotientMapOn
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    D.sourceOn ⟶ D.targetOn :=
  Eq.rec (motive := fun W e =>
    (show Quotient W from e ▸ D.source) ⟶ (show Quotient W from e ▸ D.target))
    D.quotientMap D.refinement

/-- The target chart-pullback compatibility predicate records the provider
presentation, chart endpoint identifications, pullback square, and specified
torsor transport as data that must hold together. -/
@[no_expose] def RelativeConeSmoothAmbientComparisonProvider.TargetIsChartPullback
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T))
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c)
    (h : T ⟶ c.U) (equiv : Bicategory.Equivalence ((OverMap h).comp P.quotient) D.targetOn)
    (Qon : SmoothAmbientConeQuotientPresentation T D.sourceOn D.targetOn)
    (transport : ConeQuotientPullbackTransport h P.inclusion Qon.targetInclusion equiv.hom) : Prop :=
  let W := D.U'.left
  let I : Scheme.Modules _ := (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj
  let C :=
    letI := c.isClosedImmersion
    Over.mk c.i.normalConeToBase
  ∃ (r : W ⟶ c.U) (Q : SmoothAmbientConeQuotientPresentation W D.source D.target),
    HEq r h ∧ D.isPresentation Q ∧ HEq Q Qon ∧
    ∃ (hv : Q.V = (Scheme.Modules.pullback r).obj P.tangentDual.obj)
      (hi : Q.I = (Scheme.Modules.pullback r).obj I)
      (j : ∀ V : Over W, (V ⟶ (Over.pullback r).obj C) → Q.B.obj.obj (op V))
      (e : Bicategory.Equivalence ((OverMap r).comp P.quotient) D.target),
      Q.targetCone = yoneda.obj ((Over.pullback r).obj C) ∧ HEq Q.targetConeMap j ∧ HEq e equiv ∧
      ∃ tr, P.IsPullbackWith r Q.δ (hv ▸ Q.formsA) (hi ▸ Q.formsB) (Iso.refl _) j
        Q.targetInclusion e tr ∧ HEq tr transport

local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Compatibility at the source of a smooth-ambient comparison over the
identity on the chart. The presentation must satisfy `D.isPresentation`, and
`P.IsPullbackWith` identifies the chart's degree-one cone map and torsor
transport with the source data. -/
@[no_expose] def RelativeConeSmoothAmbientComparisonProvider.SourceIsChartPullback
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T))
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c)
    (h : T ⟶ c.U) (_hId : HEq h (𝟙 c.U))
    (equiv : Bicategory.Equivalence ((OverMap h).comp P.quotient) D.sourceOn)
    (Qon : SmoothAmbientConeQuotientPresentation T D.sourceOn D.targetOn)
    (transport : ConeQuotientPullbackTransport h P.inclusion Qon.sourceInclusion equiv.hom) : Prop :=
  let U := c.U
  let I : Scheme.Modules _ := (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj
  let C :=
    letI := c.isClosedImmersion
    Over.mk c.i.normalConeToBase
  let idPull := Scheme.Modules.pullback (𝟙 U)
  let moduleUnit := Scheme.Modules.pullbackId U
  HEq h (𝟙 U) ∧ ∃ (F G : Quotient U) (Q : SmoothAmbientConeQuotientPresentation U F G)
    (providerPresentation : SmoothAmbientConeQuotientPresentation D.U'.left D.source D.target),
    D.isPresentation providerPresentation ∧ HEq Q providerPresentation ∧ HEq Qon providerPresentation ∧
    ∃ (hv : Q.V' = P.tangentDual.obj) (hi : Q.I' = I)
      (eA : Q.A'.obj ⋙ forget AddCommGrpCat ≅ Forms (idPull.obj P.tangentDual.obj) (𝟙_ U.Modules))
      (eB : Q.B'.obj ⋙ forget AddCommGrpCat ≅ Forms (idPull.obj I) (𝟙_ U.Modules))
      (chartConeMap : ∀ V : Over U, (V ⟶ C) → Q.B'.obj.obj (op V))
      (e : Bicategory.Equivalence ((OverMap (𝟙 U)).comp P.quotient) F),
      Q.sourceCone = yoneda.obj C ∧ HEq Q.sourceConeMap chartConeMap ∧ HEq e equiv ∧
      (∀ (V : Over U) (v : Q.A'.obj.obj (op V)),
        eA.hom.app (op V) v = (Scheme.Modules.pullback V.hom).map (moduleUnit.hom.app _) ≫
          (hv ▸ Q.formsA').hom.app (op V) v) ∧
      (∀ (V : Over U) (b : Q.B'.obj.obj (op V)),
        eB.hom.app (op V) b = (Scheme.Modules.pullback V.hom).map (moduleUnit.hom.app _) ≫
          (hi ▸ Q.formsB').hom.app (op V) b) ∧
      ∃ chartTransport,
        P.IsPullbackWith (𝟙 U) Q.δ' eA eB (Over.pullbackId.app C) chartConeMap
          Q.sourceInclusion e chartTransport ∧ HEq chartTransport transport

set_option genInjectivity false in
/-- The endpoint identifications for a smooth-ambient leg with a fixed embedded
refinement chart and a fixed original chart. -/
structure RelativeConeAmbientLegEndpoints
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T))
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c c' : RelativeConeEmbeddingChart p}
    (P : RelativeConeChartQuotientPresentation c)
    (P' : RelativeConeChartQuotientPresentation c')
    (h : T ⟶ c.U) (h' : T ⟶ c'.U) where
  source : Bicategory.Equivalence ((OverMap h').comp P'.quotient) D.sourceOn
  target : Bicategory.Equivalence ((OverMap h).comp P.quotient) D.targetOn
  presentation : SmoothAmbientConeQuotientPresentation T D.sourceOn D.targetOn
  sourceTransport : ConeQuotientPullbackTransport h' P'.inclusion presentation.sourceInclusion source.hom
  targetTransport : ConeQuotientPullbackTransport h P.inclusion presentation.targetInclusion target.hom
  sourceChartId : HEq h' (𝟙 c'.U)
  sourcePullback : D.SourceIsChartPullback P' h' sourceChartId source presentation sourceTransport
  targetPullback : D.TargetIsChartPullback P h target presentation targetTransport
  /-- The presentation uses the actual cotangent transition in the fixed models.
  Identifying the underlying modules alone does not fix the map on inertia. -/
  fixedTangent :
    ∃ (Q : SmoothAmbientConeQuotientPresentation D.U'.left D.source D.target)
      (H : D.U.left.Modules) (e : Q.V = (Scheme.Modules.pullback D.h.left).obj H)
      (dq : (Scheme.Modules.pullback D.h.left).obj H ⟶ Q.V'),
      HEq Q presentation ∧
      IsInducedCotangentTransition hS a D.i.left D.i'.left D.h.left D.q.left
        D.p D.p' D.hp D.hp' D.overS (congrArg Over.Hom.left D.commutingSquare) H Q.V' dq ∧
      IsDualLinearFormsMap dq Q.formsA' (e ▸ Q.formsA) Q.tangent

/-- The smooth-ambient pushforward, expressed on the fixed chart quotients. -/
def RelativeConeAmbientLegEndpoints.pushforward
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    {D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)}
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c c' : RelativeConeEmbeddingChart p}
    {P : RelativeConeChartQuotientPresentation c}
    {P' : RelativeConeChartQuotientPresentation c'}
    {h : T ⟶ c.U} {h' : T ⟶ c'.U} (E : RelativeConeAmbientLegEndpoints D P P' h h') :
    (OverMap h').comp P'.quotient ⟶ (OverMap h).comp P.quotient :=
  E.source.hom ≫ D.quotientMapOn ≫ E.target.inv

end HodgeAtoms.Stack
