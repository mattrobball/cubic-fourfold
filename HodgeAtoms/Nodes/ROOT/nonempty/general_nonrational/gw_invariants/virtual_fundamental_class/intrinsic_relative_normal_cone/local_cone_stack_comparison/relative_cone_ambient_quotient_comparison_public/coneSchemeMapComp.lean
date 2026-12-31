module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_generator_homotopy

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_span_pasting
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Biequivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientPresentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.IsEquivariantQuotientCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeComparisonPresentsActions
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option maxRecDepth 4096 in

universe u

set_option quotPrecheck false in
local notation "chartStackMap" =>
  (fun {V W : Scheme.{0}} (f : V ⟶ W) =>
    (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor
      from HodgeAtoms.schemeStackMap f))

/-- The scheme-stack image of a composite, compared to the composite of its images. -/
def coneSchemeMapComp {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) :
    chartStackMap (f ≫ g) ≅ chartStackMap f ≫ chartStackMap g :=
  eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
    (yoneda.map_comp f g)) ≪≫
  CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g)

/-- The canonical reindexing of a lift along a composite to the successive
restriction, from the represented scheme-map compositor and associator. -/
@[no_expose] def coneChartLiftCompositeReindex {X : StackInGroupoids.{0}} {T W V : Scheme.{0}}
    (r : W ⟶ T) (s : V ⟶ W) (t : StackInGroupoids.Hom (schemeStack T) X) :
    (chartStackMap (s ≫ r) ≫ t) ≅ chartStackMap s ≫ (chartStackMap r ≫ t) :=
  Bicategory.whiskerRightIso (coneSchemeMapComp s r) t ≪≫
    Bicategory.associator (chartStackMap s) (chartStackMap r) t

/-- Change the specified map to the source by postcomposing the lift's identification. -/
@[no_expose] def RelativeConeChartLift.reindex {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{u}} {t t' : StackInGroupoids.Hom (schemeStack T) X}
    (b : RelativeConeChartLift (p := p) t) (e : (show (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor from t) ≅ t') :
    RelativeConeChartLift (p := p) t' :=
  ⟨b.chart, b.map, b.etale, b.overSource ≪≫ e⟩

/-- Restrict a lift by pasting its specified isomorphism over the source. -/
def restrictConeChartLift
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) :
    RelativeConeChartLift (p := p) (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) :=
  letI := hr
  letI := b.etale
  let schemeMap {V T : Scheme.{0}} (f : V ⟶ T) :
      (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    schemeStackMap f
  let compIso : schemeMap (r ≫ b.map) ≅ schemeMap r ≫ schemeMap b.map :=
    coneSchemeMapComp r b.map
  let source : (schemeStack b.chart.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    b.chart.toSource
  ⟨b.chart, r ≫ b.map, inferInstance,
    Bicategory.whiskerRightIso compIso source ≪≫
      Bicategory.associator (schemeMap r) (schemeMap b.map) source ≪≫
      Bicategory.whiskerLeftIso (schemeMap r) b.overSource⟩

abbrev coneQuotientOn {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) :=
  (Over.map b.map).op.toPseudofunctor.comp (chartQ b.chart)

/-- The compositor comparing restriction along a composite to successive chart pullback. -/
def coneQuotientPullbackComparison {U W V : Scheme.{0}}
    (Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) (b : W ⟶ U) (r : V ⟶ W) :
    (OverMap (r ≫ b)).comp Q ⟶ (OverMap r).comp ((OverMap b).comp Q) :=
  eqToHom (congrArg (fun f : Over V ⥤ Over U => f.op.toPseudofunctor.comp Q)
    (Over.mapComp_eq r b)) ≫ Q.pullbackCompHom (Over.map r).op (Over.map b).op

def coneQuotientRestriction {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S}
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) :
    coneQuotientOn chartQ (restrictConeChartLift b r hr) ⟶
      (Over.map r).op.toPseudofunctor.comp (coneQuotientOn chartQ b) :=
  coneQuotientPullbackComparison (chartQ b.chart) b.map r

/-- Compatibility of the two induced identifications of the lifts over the
source stack. The equality of chart maps is an input to this condition; it does
not by itself imply that the specified identifications agree. -/
@[no_expose] def RelativeConeLiftProjectionAgrees
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (refined original : RelativeConeChartLift (p := p) t)
    (change : NormalSheafChartChange p coneSchemeMapComp refined.chart original.chart)
    (triangle : refined.map ≫ change.ambient.chartMap = original.map) : Prop :=
  let f := chartStackMap refined.map
  let g := chartStackMap change.ambient.chartMap
  let u := original.chart.toSource
  Bicategory.whiskerRightIso (coneSchemeMapComp refined.map change.ambient.chartMap) u ≪≫
      Bicategory.associator f g u ≪≫
      Bicategory.whiskerLeftIso f change.sourceCell.symm ≪≫ refined.overSource =
    Bicategory.whiskerRightIso (eqToIso (congrArg
      (fun k : T ⟶ original.chart.U => chartStackMap k) triangle)) u ≪≫
      original.overSource

/-- A relative-cone quotient comparison over `B` with overlap equivalences
identified by the smooth-ambient quotient maps. -/
structure RelativeConeAmbientQuotientComparisonData
    (B : Scheme.{0})
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (chartQuotient₀ : LocallyDiscrete (Over b₀.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (chartQuotient₁ : LocallyDiscrete (Over b₁.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (commonTarget : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}) where
  /-- The single embedding of this piece of the refinement. -/
  refinementLift : RelativeConeChartLift (p := p) t
  refinementScheme : refinementLift.chart.U = T
  refinementIdentity : HEq refinementLift.map (𝟙 T)
  projection₀ : NormalSheafChartChange p coneSchemeMapComp refinementLift.chart b₀.chart
  projection₁ : NormalSheafChartChange p coneSchemeMapComp refinementLift.chart b₁.chart
  triangle₀ : refinementLift.map ≫ projection₀.ambient.chartMap = b₀.map
  triangle₁ : refinementLift.map ≫ projection₁.ambient.chartMap = b₁.map
  sourceAgreement₀ : RelativeConeLiftProjectionAgrees refinementLift b₀ projection₀ triangle₀
  sourceAgreement₁ : RelativeConeLiftProjectionAgrees refinementLift b₁ projection₁ triangle₁
  equivalence₀ :
    Bicategory.Equivalence ((OverMap b₀.map).comp chartQuotient₀) commonTarget
  equivalence₁ :
    Bicategory.Equivalence ((OverMap b₁.map).comp chartQuotient₁) commonTarget
  baseStack : StackOver B
  baseTarget : baseStack.X = S
  algebraic : IsAlgebraicStack baseStack.X
  smooth : IsSmoothOver baseStack
  finiteType : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack baseStack
  atlas : SmoothAtlas baseStack.X.toSchPseudofunctor
  provider₀ : RelativeConeSmoothAmbientComparisonProvider B baseStack algebraic smooth finiteType
    atlas (T := T)
  provider₁ : RelativeConeSmoothAmbientComparisonProvider B baseStack algebraic smooth finiteType
    atlas (T := T)
  chartProviders :
    HEq provider₀.P.left b₀.chart.P ∧
    HEq provider₀.U.left b₀.chart.U ∧
    HEq provider₀.p b₀.chart.toTarget ∧
    HEq provider₀.i.left b₀.chart.i ∧
    HEq provider₀.h.left projection₀.ambient.chartMap ∧
    HEq provider₀.q.left projection₀.ambient.ambientMap ∧
    HEq provider₀.overS projection₀.ambient.overTarget ∧
    HEq (congrArg Over.Hom.left provider₀.commutingSquare) projection₀.ambient.commutingSquare ∧
    HEq provider₁.P.left b₁.chart.P ∧
    HEq provider₁.U.left b₁.chart.U ∧
    HEq provider₁.p b₁.chart.toTarget ∧
    HEq provider₁.i.left b₁.chart.i ∧
    HEq provider₁.h.left projection₁.ambient.chartMap ∧
    HEq provider₁.q.left projection₁.ambient.ambientMap ∧
    HEq provider₁.overS projection₁.ambient.overTarget ∧
    HEq (congrArg Over.Hom.left provider₁.commutingSquare) projection₁.ambient.commutingSquare
  commonRefinement :
    HEq provider₀.P'.left refinementLift.chart.P ∧
    HEq provider₀.U'.left refinementLift.chart.U ∧
    HEq provider₀.p' refinementLift.chart.toTarget ∧
    HEq provider₀.i'.left refinementLift.chart.i ∧
    provider₀.P' = provider₁.P' ∧
    provider₀.U' = provider₁.U' ∧
    HEq provider₀.p' provider₁.p' ∧
    HEq provider₀.i' provider₁.i'
  presentation₀ : RelativeConeChartQuotientPresentation b₀.chart
  presentation₁ : RelativeConeChartQuotientPresentation b₁.chart
  refinementPresentation : RelativeConeChartQuotientPresentation refinementLift.chart
  quotient₀ : chartQuotient₀ = presentation₀.quotient
  quotient₁ : chartQuotient₁ = presentation₁.quotient
  refinementQuotient : commonTarget = (OverMap refinementLift.map).comp refinementPresentation.quotient
  originalCotangent₀ :
    IsChartCotangentDifferential (baseTarget ▸ algebraic) (baseTarget ▸ atlas)
      b₀.chart presentation₀.tangentDual.obj presentation₀.differential
  originalCotangent₁ :
    IsChartCotangentDifferential (baseTarget ▸ algebraic) (baseTarget ▸ atlas)
      b₁.chart presentation₁.tangentDual.obj presentation₁.differential
  refinementCotangent :
    IsChartCotangentDifferential (baseTarget ▸ algebraic) (baseTarget ▸ atlas)
      refinementLift.chart refinementPresentation.tangentDual.obj refinementPresentation.differential
  chosenPresentation₀ : presentation₀ = chosenRelativeConeChartQuotientPresentation
    (baseTarget ▸ algebraic) (baseTarget ▸ atlas) b₀.chart
  chosenPresentation₁ : presentation₁ = chosenRelativeConeChartQuotientPresentation
    (baseTarget ▸ algebraic) (baseTarget ▸ atlas) b₁.chart
  chosenRefinementPresentation : refinementPresentation = chosenRelativeConeChartQuotientPresentation
    (baseTarget ▸ algebraic) (baseTarget ▸ atlas) refinementLift.chart
  leg₀ : RelativeConeAmbientLegEndpoints provider₀ presentation₀ refinementPresentation
    b₀.map refinementLift.map
  leg₁ : RelativeConeAmbientLegEndpoints provider₁ presentation₁ refinementPresentation
    b₁.map refinementLift.map
  equivalence₀Provider : HEq equivalence₀.inv leg₀.pushforward
  equivalence₁Provider : HEq equivalence₁.inv leg₁.pushforward

/-- Transport the modification of the actual provider pushforwards through the
specified endpoint comparisons. -/
@[no_expose] def RelativeConeAmbientDifferenceProvider.inducesTransportedCell
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeAmbientDifferenceProvider B S hS smoothS finiteS a (T := T))
    (homotopy : RelativeAmbientConeHomotopy D.firstLeg.U'.left)
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c c' : RelativeConeEmbeddingChart p}
    {P : RelativeConeChartQuotientPresentation c} {P' : RelativeConeChartQuotientPresentation c'}
    {h : T ⟶ c.U} {h' : T ⟶ c'.U}
    (E₀ : RelativeConeAmbientLegEndpoints (D.leg false) P P' h h')
    (E₁ : RelativeConeAmbientLegEndpoints (D.leg true) P P' h h')
    {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {f₀ f₁ : F ⟶ G} (cell : f₀ ≅ f₁) : Prop :=
  HodgeAtoms.Stack.RelativeConeAmbientDifferenceProvider.IsGeometricHomotopy D homotopy ∧
  ∃ normalized : E₀.pushforward ≅ E₁.pushforward,
    HEq normalized cell ∧
    IsRelativeConeGeneratorHomotopy E₀ E₁ (D.firstLeg.refinement ▸ homotopy) normalized

/-- The geometrically induced change of ambient maps for a fixed local embedding. -/
structure RelativeConeAmbientChoiceComparison
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (chartQuotient₀ : LocallyDiscrete (Over b₀.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (chartQuotient₁ : LocallyDiscrete (Over b₁.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (commonTarget : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (ambientComparison ambientChoiceComparison :
      RelativeConeAmbientQuotientComparisonData B b₀ b₁ chartQuotient₀ chartQuotient₁
        commonTarget) where
  /-- The two choices use the ambient-map difference provider on the first
  chart leg. -/
  differenceProvider₀ :
    RelativeConeAmbientDifferenceProvider B ambientComparison.baseStack
      ambientComparison.algebraic ambientComparison.smooth
      ambientComparison.finiteType
      ambientComparison.atlas (T := T)
  /-- The two choices use the ambient-map difference provider on the second
  chart leg. -/
  differenceProvider₁ :
    RelativeConeAmbientDifferenceProvider B ambientComparison.baseStack
      ambientComparison.algebraic ambientComparison.smooth
      ambientComparison.finiteType
      ambientComparison.atlas (T := T)
  /-- Each difference square uses both complete geometric inputs on its leg. -/
  differenceChoices₀ :
    differenceProvider₀.leg false = ambientComparison.provider₀ ∧
    HEq (differenceProvider₀.leg true) ambientChoiceComparison.provider₀
  differenceChoices₁ :
    differenceProvider₁.leg false = ambientComparison.provider₁ ∧
    HEq (differenceProvider₁.leg true) ambientChoiceComparison.provider₁
  differenceHomotopy₀ : RelativeAmbientConeHomotopy differenceProvider₀.firstLeg.U'.left
  differenceHomotopy₁ : RelativeAmbientConeHomotopy differenceProvider₁.firstLeg.U'.left
  /-- The change-of-choice cell on each inverse leg restricts the quotient
  modification of the corresponding difference homotopy. -/
  choiceLeg₀ : ambientComparison.equivalence₀.inv ≅ ambientChoiceComparison.equivalence₀.inv
  choiceLeg₁ : ambientComparison.equivalence₁.inv ≅ ambientChoiceComparison.equivalence₁.inv
  /-- These transported-cell endpoints use the first comparison's chart
  presentation on this leg, refinement presentation, and refinement map; they
  are heterogeneously identified with the stored endpoints of both comparisons. -/
  choiceLeg₀Induced :
    ∃ (E₀ : RelativeConeAmbientLegEndpoints (differenceProvider₀.leg false)
        ambientComparison.presentation₀ ambientComparison.refinementPresentation
        b₀.map ambientComparison.refinementLift.map)
      (E₁ : RelativeConeAmbientLegEndpoints (differenceProvider₀.leg true)
        ambientComparison.presentation₀ ambientComparison.refinementPresentation
        b₀.map ambientComparison.refinementLift.map),
      HEq E₀ ambientComparison.leg₀ ∧ HEq E₁ ambientChoiceComparison.leg₀ ∧
        differenceProvider₀.inducesTransportedCell differenceHomotopy₀ E₀ E₁ choiceLeg₀
  /-- As on the first leg, these endpoints use the first comparison's presentation
  and refinement data and are identified with both stored endpoints. -/
  choiceLeg₁Induced :
    ∃ (E₀ : RelativeConeAmbientLegEndpoints (differenceProvider₁.leg false)
        ambientComparison.presentation₁ ambientComparison.refinementPresentation
        b₁.map ambientComparison.refinementLift.map)
      (E₁ : RelativeConeAmbientLegEndpoints (differenceProvider₁.leg true)
        ambientComparison.presentation₁ ambientComparison.refinementPresentation
        b₁.map ambientComparison.refinementLift.map),
      HEq E₀ ambientComparison.leg₁ ∧ HEq E₁ ambientChoiceComparison.leg₁ ∧
        differenceProvider₁.inducesTransportedCell differenceHomotopy₁ E₀ E₁ choiceLeg₁
  /-- The cell comparing the chosen composites is the paste of the two leg cells,
  using the mate on the first leg. -/
  choiceComparison :
    (ambientComparison.equivalence₀.hom ≫ ambientComparison.equivalence₁.inv) ≅
      (ambientChoiceComparison.equivalence₀.hom ≫ ambientChoiceComparison.equivalence₁.inv)
  choiceComparisonInduced :
    choiceComparison = ambientSpanChange ambientComparison.equivalence₀ ambientComparison.equivalence₁
      ambientChoiceComparison.equivalence₀ ambientChoiceComparison.equivalence₁ choiceLeg₀ choiceLeg₁

/-- Fixed equivariant presentations of the composites of the actual smooth-ambient
quotient legs for a pair of chart lifts. -/
def RelativeConeAmbientSpanActions
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (Q₀ : LocallyDiscrete (Over b₀.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (Q₁ : LocallyDiscrete (Over b₁.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (A₀ : RelativeConePointedActionData ((OverMap b₀.map).comp Q₀))
    (A₁ : RelativeConePointedActionData ((OverMap b₁.map).comp Q₁)) :=
  ∀ {G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (span : RelativeConeAmbientQuotientComparisonData B b₀ b₁ Q₀ Q₁ G),
    RelativeConeEquivariantComparisonData _ _ A₀ A₁
      (span.equivalence₀.hom ≫ span.equivalence₁.inv)

/-- One pointed scalar action for each lifted chart quotient. -/
def RelativeConeChartActions
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (Q : (c : RelativeConeEmbeddingChart p) →
      LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) :=
  ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b : RelativeConeChartLift (p := p) t), RelativeConePointedActionData (coneQuotientOn Q b)

/-- The equivariant presentation of each ambient span for the fixed chart actions. -/
def RelativeConeSpanActions
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {Q : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (A : RelativeConeChartActions Q) :=
  ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t),
      RelativeConeAmbientSpanActions (B := B) b₀ b₁ (Q b₀.chart) (Q b₁.chart) (A b₀) (A b₁)

/-- The given comparison is an equivariant pointwise equivalence geometrically induced
on an étale cover by the two smooth-ambient quotient legs of an embedded refinement,
with geometric isomorphisms for changes of choice on each cover member. -/
@[no_expose] def RelativeConeComparisonHasAmbientCover
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (baseStack : StackOver B) (baseTarget : baseStack.X = S)
    (algebraic : IsAlgebraicStack baseStack.X)
    (atlas : SmoothAtlas S.toSchPseudofunctor)
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (chartQuotient₀ : LocallyDiscrete (Over b₀.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (chartQuotient₁ : LocallyDiscrete (Over b₁.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : (OverMap b₀.map).comp chartQuotient₀ ⟶ (OverMap b₁.map).comp chartQuotient₁) :
    Prop :=
    IsSmoothOver baseStack ∧
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack baseStack ∧
    IsRelativeConeChartQuotient (baseTarget ▸ algebraic) b₀.chart
      (baseTarget ▸ atlas) chartQuotient₀ ∧
    IsRelativeConeChartQuotient (baseTarget ▸ algebraic) b₁.chart
      (baseTarget ▸ atlas) chartQuotient₁ ∧
    RelativeConeComparisonPresentsActions b₀ b₁
      ((OverMap b₀.map).comp chartQuotient₀) ((OverMap b₁.map).comp chartQuotient₁)
      comparison (baseTarget ▸ algebraic) (baseTarget ▸ atlas) ∧
    (∀ U, (comparison.app U).toFunctor.IsEquivalence) ∧
    ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T,
    ∀ i : cover.I₀,
      let r := cover.f i
      ∃ hr : Etale r,
        let b₀' := restrictConeChartLift b₀ r hr
        let b₁' := restrictConeChartLift b₁ r hr
        ∃ (commonTarget : LocallyDiscrete (Over (cover.X i))ᵒᵖ ⥤ᵖ Cat.{1, 1})
          (ambient : RelativeConeAmbientQuotientComparisonData B b₀' b₁'
            chartQuotient₀ chartQuotient₁ commonTarget),
        ambient.baseStack = baseStack ∧ HEq ambient.atlas atlas ∧
        Nonempty (coneQuotientPullbackComparison chartQuotient₀ b₀.map r ≫
            (OverMap r).whiskerLeft comparison ≅
          (ambient.equivalence₀.hom ≫ ambient.equivalence₁.inv) ≫
            coneQuotientPullbackComparison chartQuotient₁ b₁.map r) ∧
        ∃ (A₀ : RelativeConePointedActionData ((OverMap b₀'.map).comp chartQuotient₀))
          (A₁ : RelativeConePointedActionData ((OverMap b₁'.map).comp chartQuotient₁))
          (spanActions : RelativeConeAmbientSpanActions (B := B)
            b₀' b₁' chartQuotient₀ chartQuotient₁ A₀ A₁),
          A₀.PresentsChart (baseTarget ▸ algebraic) atlas b₀' ∧
          A₁.PresentsChart (baseTarget ▸ algebraic) atlas b₁' ∧
          ∀ other : RelativeConeAmbientQuotientComparisonData B b₀' b₁'
              chartQuotient₀ chartQuotient₁ commonTarget,
            other.baseStack = ambient.baseStack →
            HEq other.atlas ambient.atlas →
            other.refinementLift = ambient.refinementLift →
            ∃ choice : RelativeConeAmbientChoiceComparison b₀' b₁' chartQuotient₀ chartQuotient₁
              commonTarget ambient other,
              IsEquivariantQuotientCell A₀ A₁ (spanActions ambient) (spanActions other)
                choice.choiceComparison


end HodgeAtoms.Stack
