module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_localizations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_equivariant_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.IsEquivariantRelativeConeChartCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.comp

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

variable {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}

/-- Three ambient quotient comparison records over the same base scheme use the same
embedded refinement, smooth projections, ambient legs, and induced quotient equivalences. -/
structure RelativeConeAmbientTriple (B : Scheme.{0})
    {W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack W) X}
    (b₀ b₁ b₂ : RelativeConeChartLift (p := p) t)
    (Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U) (G : Quotient W) where
  span₀₁ : RelativeConeAmbientQuotientComparisonData B b₀ b₁ (Q b₀.chart) (Q b₁.chart) G
  span₁₂ : RelativeConeAmbientQuotientComparisonData B b₁ b₂ (Q b₁.chart) (Q b₂.chart) G
  span₀₂ : RelativeConeAmbientQuotientComparisonData B b₀ b₂ (Q b₀.chart) (Q b₂.chart) G
  refinement : span₀₁.refinementLift = span₁₂.refinementLift ∧
    span₀₁.refinementLift = span₀₂.refinementLift
  projections : HEq span₀₁.projection₀ span₀₂.projection₀ ∧
    HEq span₀₁.projection₁ span₁₂.projection₀ ∧ HEq span₁₂.projection₁ span₀₂.projection₁
  legs : HEq span₀₁.leg₀ span₀₂.leg₀ ∧ HEq span₀₁.leg₁ span₁₂.leg₀ ∧ HEq span₁₂.leg₁ span₀₂.leg₁
  equivalences : span₀₁.equivalence₀ = span₀₂.equivalence₀ ∧
    span₀₁.equivalence₁ = span₁₂.equivalence₀ ∧ span₁₂.equivalence₁ = span₀₂.equivalence₁

/-- The specified composition cell is equivariant and, étale locally, its three pairwise
ambient comparison data form a `RelativeConeAmbientTriple` over the fixed base stack and atlas.
The associated localized cells satisfy composition coherence by cancellation through the
shared middle ambient equivalence. -/
def RelativeConeCompositionIsGeometric
    {B : Scheme.{0}} {base : StackOver B} (hS : IsAlgebraicStack S)
    {atlas : SmoothAtlas S.toSchPseudofunctor}
    {Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U}
    {comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁}
    (localize : RelativeConeComparisonLocalizations base atlas Q comparison)
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ b₂ : RelativeConeChartLift (p := p) t)
    {A₀ : RelativeConePointedActionData (coneQuotientOn Q b₀)}
    {A₁ : RelativeConePointedActionData (coneQuotientOn Q b₁)}
    {A₂ : RelativeConePointedActionData (coneQuotientOn Q b₂)}
    (data₀₁ : RelativeConeEquivariantComparisonData _ _ A₀ A₁ (comparison b₀ b₁))
    (data₁₂ : RelativeConeEquivariantComparisonData _ _ A₁ A₂ (comparison b₁ b₂))
    (data₀₂ : RelativeConeEquivariantComparisonData _ _ A₀ A₂ (comparison b₀ b₂))
    (cell : comparison b₀ b₁ ≫ comparison b₁ b₂ ≅ comparison b₀ b₂) : Prop :=
  IsEquivariantRelativeConeChartCell hS atlas b₀ b₂ A₀ A₂ (data₀₁.comp data₁₂) data₀₂ cell ∧
  ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T,
    ∀ i : cover.I₀,
      let r := cover.f i
      ∃ hr : Etale r,
        let b₀' := restrictConeChartLift b₀ r hr
        let b₁' := restrictConeChartLift b₁ r hr
        let b₂' := restrictConeChartLift b₂ r hr
        ∃ (G : Quotient (cover.X i)) (A : RelativeConeAmbientTriple B b₀' b₁' b₂' Q G)
          (h₀₁ : A.span₀₁.baseStack = base) (j₀₁ : HEq A.span₀₁.atlas atlas)
          (h₁₂ : A.span₁₂.baseStack = base) (j₁₂ : HEq A.span₁₂.atlas atlas)
          (h₀₂ : A.span₀₂.baseStack = base) (j₀₂ : HEq A.span₀₂.atlas atlas),
          let k₀ := coneQuotientRestriction Q b₀ r hr
          let k₁ := coneQuotientRestriction Q b₁ r hr
          let k₂ := coneQuotientRestriction Q b₂ r hr
          let e₀ := A.span₀₁.equivalence₀
          let e₁ := A.span₀₁.equivalence₁
          let e₂ := A.span₁₂.equivalence₁
          ∃ (c₁₂ : k₁ ≫ (OverMap r).whiskerLeft (comparison b₁ b₂) ≅ (e₁.hom ≫ e₂.inv) ≫ k₂)
            (c₀₂ : k₀ ≫ (OverMap r).whiskerLeft (comparison b₀ b₂) ≅ (e₀.hom ≫ e₂.inv) ≫ k₂),
            HEq c₁₂ (localize b₁ b₂ r hr A.span₁₂ h₁₂ j₁₂) ∧
            HEq c₀₂ (localize b₀ b₂ r hr A.span₀₂ h₀₂ j₀₂) ∧
            IsRelativeConeCompositionOnRefinement r k₀ k₁ k₂ e₀ e₁ e₂ cell
              (localize b₀ b₁ r hr A.span₀₁ h₀₁ j₀₁) c₁₂ c₀₂

/-- The restriction cell is geometric under further étale restriction precisely when it is
equivariant and, on every embedded refinement of the smaller scheme with the fixed base stack
and atlas, the two ways to restrict use matching ambient provider legs and give the specified
compatibility equation. -/
def RelativeConeRestrictionIsGeometric
    {B : Scheme.{0}} {base : StackOver B}
    {atlas : SmoothAtlas S.toSchPseudofunctor}
    {Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U}
    {comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁}
    (localize : RelativeConeComparisonLocalizations base atlas Q comparison)
    {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (r : W ⟶ T) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) t)
    {A₀ : RelativeConePointedActionData (coneQuotientOn Q b₀)}
    {A₁ : RelativeConePointedActionData (coneQuotientOn Q b₁)}
    {A₀' : RelativeConePointedActionData (coneQuotientOn Q (restrictConeChartLift b₀ r hr))}
    {A₁' : RelativeConePointedActionData (coneQuotientOn Q (restrictConeChartLift b₁ r hr))}
    {data : RelativeConeEquivariantComparisonData _ _ A₀ A₁ (comparison b₀ b₁)}
    {h₀ : A₀.PullbackCoherent r} {h₁ : A₁.PullbackCoherent r}
    (pullback : RelativeConeEquivariantPullbackData r h₀ h₁ data)
    (restricted : RelativeConeEquivariantComparisonData _ _ A₀' A₁'
      (comparison (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr)))
    (sourceTransport : RelativeConeEquivariantComparisonData _ _ A₀' (A₀.pullback r h₀)
      (coneQuotientRestriction Q b₀ r hr))
    (targetTransport : RelativeConeEquivariantComparisonData _ _ A₁' (A₁.pullback r h₁)
      (coneQuotientRestriction Q b₁ r hr))
    (cell : coneQuotientRestriction Q b₀ r hr ≫ (OverMap r).whiskerLeft (comparison b₀ b₁) ≅
        comparison (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr) ≫
          coneQuotientRestriction Q b₁ r hr) : Prop :=
  let b₀' := restrictConeChartLift b₀ r hr
  let b₁' := restrictConeChartLift b₁ r hr
  IsEquivariantQuotientCell A₀' (A₁.pullback r h₁)
    (sourceTransport.comp pullback.data) (restricted.comp targetTransport) cell ∧
  ∀ {V : Scheme.{0}} (s : V ⟶ W) (hs : Etale s) {G : Quotient V}
    (A : RelativeConeAmbientQuotientComparisonData B
      (restrictConeChartLift b₀' s hs) (restrictConeChartLift b₁' s hs) (Q b₀.chart) (Q b₁.chart) G)
    (hA : A.baseStack = base) (aA : HEq A.atlas atlas),
    letI := hr
    letI := hs
    let hsr : Etale (s ≫ r) := inferInstance
    ∃ (D : RelativeConeAmbientQuotientComparisonData B
        (restrictConeChartLift b₀ (s ≫ r) hsr) (restrictConeChartLift b₁ (s ≫ r) hsr)
          (Q b₀.chart) (Q b₁.chart) G)
      (hD : D.baseStack = base) (aD : HEq D.atlas atlas),
      D.refinementLift.reindex (coneChartLiftCompositeReindex r s t) = A.refinementLift ∧
      HEq D.provider₀ A.provider₀ ∧ HEq D.provider₁ A.provider₁ ∧
      HEq D.leg₀ A.leg₀ ∧ HEq D.leg₁ A.leg₁ ∧
      HEq D.equivalence₀ A.equivalence₀ ∧ HEq D.equivalence₁ A.equivalence₁ ∧
      let M₀ := coneQuotientOn Q (restrictConeChartLift b₀' s hs)
      let M₁ := coneQuotientOn Q (restrictConeChartLift b₁' s hs)
      let a := A.equivalence₀.hom ≫ A.equivalence₁.inv
      ∃ (j₀ : M₀ ⟶ (OverMap (s ≫ r)).comp (coneQuotientOn Q b₀))
        (j₁ : M₁ ⟶ (OverMap (s ≫ r)).comp (coneQuotientOn Q b₁))
        (direct : j₀ ≫ (OverMap (s ≫ r)).whiskerLeft (comparison b₀ b₁) ≅ a ≫ j₁),
        HEq j₀ (coneQuotientRestriction Q b₀ (s ≫ r) hsr) ∧
        HEq j₁ (coneQuotientRestriction Q b₁ (s ≫ r) hsr) ∧
        HEq direct (localize b₀ b₁ (s ≫ r) hsr D hD aD) ∧
        IsRelativeConeRestrictionOnRefinement r s
          (coneQuotientRestriction Q b₀ r hr) (coneQuotientRestriction Q b₁ r hr)
          (coneQuotientRestriction Q b₀' s hs) (coneQuotientRestriction Q b₁' s hs)
          j₀ j₁ cell direct (localize b₀' b₁' s hs A hA aA)

end HodgeAtoms.Stack
