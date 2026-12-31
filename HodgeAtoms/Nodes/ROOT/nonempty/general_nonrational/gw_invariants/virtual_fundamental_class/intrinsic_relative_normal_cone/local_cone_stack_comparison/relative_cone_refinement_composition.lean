module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_leg_compositor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_span_pasting_public.ambientSpanPullback

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "StackMap" f:arg => (HodgeAtoms.schemeStackMap f)

set_option backward.isDefEq.respectTransparency false in
/-- The direct chart map, ambient map, target compatibility, and source cell
are required to agree with their specified composites and pastings. -/
def IsRelativeConeAmbientProjectionComposite
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c₀ c₁ c₂ : RelativeConeEmbeddingChart p}
    (first : NormalSheafChartChange p coneSchemeMapComp c₀ c₁)
    (second : NormalSheafChartChange p coneSchemeMapComp c₁ c₂)
    (direct : NormalSheafChartChange p coneSchemeMapComp c₀ c₂) : Prop :=
  ∃ (h : direct.ambient.chartMap = first.ambient.chartMap ≫ second.ambient.chartMap)
    (q : direct.ambient.ambientMap = first.ambient.ambientMap ≫ second.ambient.ambientMap),
    let w : (schemeStack c₂.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := c₂.toTarget
    let a₀ : (schemeStack c₀.P).toSchPseudofunctor ⟶ (schemeStack c₁.P).toSchPseudofunctor :=
      StackMap first.ambient.ambientMap
    let a₁ : (schemeStack c₁.P).toSchPseudofunctor ⟶ (schemeStack c₂.P).toSchPseudofunctor :=
      StackMap second.ambient.ambientMap
    direct.ambient.overTarget =
      whiskerRightIso (eqToIso (congrArg (fun v : c₀.P ⟶ c₂.P =>
        (show (schemeStack c₀.P).toSchPseudofunctor ⟶ (schemeStack c₂.P).toSchPseudofunctor
          from StackMap v)) q) ≪≫
        coneSchemeMapComp first.ambient.ambientMap second.ambient.ambientMap) w ≪≫
      associator a₀ a₁ w ≪≫ whiskerLeftIso a₀ second.ambient.overTarget ≪≫ first.ambient.overTarget ∧
    let u : (schemeStack c₂.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := c₂.toSource
    let f : (schemeStack c₀.U).toSchPseudofunctor ⟶ (schemeStack c₁.U).toSchPseudofunctor :=
      StackMap first.ambient.chartMap
    let g : (schemeStack c₁.U).toSchPseudofunctor ⟶ (schemeStack c₂.U).toSchPseudofunctor :=
      StackMap second.ambient.chartMap
    direct.sourceCell = first.sourceCell ≪≫ whiskerLeftIso f second.sourceCell ≪≫
      (associator f g u).symm ≪≫
      whiskerRightIso ((coneSchemeMapComp first.ambient.chartMap second.ambient.chartMap).symm ≪≫
        eqToIso (congrArg (fun v : c₀.U ⟶ c₂.U =>
          (show (schemeStack c₀.U).toSchPseudofunctor ⟶ (schemeStack c₂.U).toSchPseudofunctor
            from StackMap v)) h.symm)) u

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

/-- Compare an ambient span with the span obtained by composing both its
projections with a single further smooth ambient projection. -/
def IsRelativeConeRefinementSpanCell {B : Scheme.{0}}
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    {b₀ b₁ : RelativeConeChartLift (p := p) t}
    {Q₀ : Quotient b₀.chart.U} {Q₁ : Quotient b₁.chart.U} {G : Quotient T} {H : Quotient W}
    (A : RelativeConeAmbientQuotientComparisonData B b₀ b₁ Q₀ Q₁ G)
    (s : W ⟶ T) (hs : Etale s)
    (C : RelativeConeAmbientQuotientComparisonData B (restrictConeChartLift b₀ s hs)
      (restrictConeChartLift b₁ s hs) Q₀ Q₁ H)
    (projection : NormalSheafChartChange p coneSchemeMapComp C.refinementLift.chart A.refinementLift.chart)
    {L : Type 1} (leg : L)
    (cell : coneQuotientPullbackComparison Q₀ b₀.map s ≫
        (OverMap s).whiskerLeft (A.equivalence₀.hom ≫ A.equivalence₁.inv) ≅
      (C.equivalence₀.hom ≫ C.equivalence₁.inv) ≫ coneQuotientPullbackComparison Q₁ b₁.map s) : Prop :=
  IsRelativeConeAmbientProjectionComposite projection A.projection₀ C.projection₀ ∧
  IsRelativeConeAmbientProjectionComposite projection A.projection₁ C.projection₁ ∧
  let Provider := RelativeConeSmoothAmbientComparisonProvider B A.baseStack A.algebraic A.smooth
    A.finiteType A.atlas (T := W)
  ∃ (D D₀ D₁ : Provider)
    (R : RelativeConeAmbientLegEndpoints D A.refinementPresentation C.refinementPresentation
      (s ≫ A.refinementLift.map) C.refinementLift.map)
    (E₀ : RelativeConeAmbientLegEndpoints D₀ A.presentation₀ C.refinementPresentation
      (s ≫ b₀.map) C.refinementLift.map)
    (E₁ : RelativeConeAmbientLegEndpoints D₁ A.presentation₁ C.refinementPresentation
      (s ≫ b₁.map) C.refinementLift.map),
    HEq R leg ∧ HEq E₀ C.leg₀ ∧ HEq E₁ C.leg₁ ∧
    let k₀ := coneQuotientPullbackComparison Q₀ b₀.map s
    let k₁ := coneQuotientPullbackComparison Q₁ b₁.map s
    let kG := coneQuotientPullbackComparison A.refinementPresentation.quotient A.refinementLift.map s
    let P := (OverMap s).precomposition Cat.{1, 1}
    ∃ (l : H ⟶ (OverMap s).comp G)
      (a₀ : C.equivalence₀.inv ≫ k₀ ≅ l ≫ P.map A.equivalence₀.inv)
      (a₁ : C.equivalence₁.inv ≫ k₁ ≅ l ≫ P.map A.equivalence₁.inv),
      HEq l (R.pushforward ≫ kG) ∧
      (∃ e, IsRelativeConeAmbientLegCompositor s R A.leg₀ E₀ e ∧
        HEq a₀ (e ≪≫ (associator R.pushforward kG (P.map A.leg₀.pushforward)).symm)) ∧
      (∃ e, IsRelativeConeAmbientLegCompositor s R A.leg₁ E₁ e ∧
        HEq a₁ (e ≪≫ (associator R.pushforward kG (P.map A.leg₁.pushforward)).symm)) ∧
      cell = ambientSpanPullback P A.equivalence₀ A.equivalence₁ C.equivalence₀ C.equivalence₁
        k₀ k₁ l a₀ a₁

end HodgeAtoms.Stack
