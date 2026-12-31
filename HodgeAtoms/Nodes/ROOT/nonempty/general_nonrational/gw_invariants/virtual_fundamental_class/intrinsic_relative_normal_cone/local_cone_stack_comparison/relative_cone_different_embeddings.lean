module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_localizations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_equivariant_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_refinement_composition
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

/-- Compare the restriction along `(f ≫ r) ≫ s` with the successive restriction
first along `f` and then along `s ≫ r`. The comparison for `f` and `s ≫ r` has
source indexed by `f ≫ (s ≫ r)`; transport that source along `Category.assoc s r f`.
Reindexing the lift over the source stack leaves its chart and chart map unchanged. -/
def coneQuotientCompositeRestriction {U T W V : Scheme.{0}}
    (Q : Quotient U) (f : T ⟶ U) (r : W ⟶ T) (s : V ⟶ W) :
    (OverMap (s ≫ (r ≫ f))).comp Q ⟶ (OverMap (s ≫ r)).comp ((OverMap f).comp Q) :=
  let target := (OverMap (s ≫ r)).comp ((OverMap f).comp Q)
  cast (congrArg (fun g : V ⟶ U => (OverMap g).comp Q ⟶ target) (Category.assoc s r f))
    (coneQuotientPullbackComparison Q f (s ≫ r))

variable {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}

/-- A further ambient refinement comparing the successive and direct localizations
of an overlap. The direct restriction maps are transported to the quotients of
the successively restricted chart lifts, and the branch compositor cell lifts to
an equivariant 2-isomorphism for the fixed span pullback, chart transports, and
common-refinement span presentation under the prescribed reindexing. -/
def RelativeConeLocalizationRefinementBranch {B : Scheme.{0}} {base : StackOver B}
    {atlas : SmoothAtlas S.toSchPseudofunctor}
    {Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U}
    {comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁}
    {actions : RelativeConeChartActions Q} (spans : RelativeConeSpanActions (B := B) actions)
    (localize : RelativeConeComparisonLocalizations base atlas Q comparison)
    {T W V : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (r : W ⟶ T) (hr : Etale r) (s : V ⟶ W) (hs : Etale s) (hsr : Etale (s ≫ r))
    {G : Quotient W} {H : Quotient V}
    (A : RelativeConeAmbientQuotientComparisonData B
      (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr) (Q b₀.chart) (Q b₁.chart) G)
    (hA : A.baseStack = base) (aA : HEq A.atlas atlas)
    (D : RelativeConeAmbientQuotientComparisonData B
      (restrictConeChartLift b₀ (s ≫ r) hsr) (restrictConeChartLift b₁ (s ≫ r) hsr)
        (Q b₀.chart) (Q b₁.chart) H)
    (hD : D.baseStack = base) (aD : HEq D.atlas atlas)
    {h₀ : (actions (restrictConeChartLift b₀ r hr)).PullbackCoherent s}
    {h₁ : (actions (restrictConeChartLift b₁ r hr)).PullbackCoherent s}
    (spanPullback : RelativeConeEquivariantPullbackData s h₀ h₁
      (spans (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr) A))
    (sourceTransport : RelativeConeEquivariantComparisonData _ _
      (actions (restrictConeChartLift (restrictConeChartLift b₀ r hr) s hs))
      ((actions (restrictConeChartLift b₀ r hr)).pullback s h₀)
      (coneQuotientRestriction Q (restrictConeChartLift b₀ r hr) s hs))
    (targetTransport : RelativeConeEquivariantComparisonData _ _
      (actions (restrictConeChartLift (restrictConeChartLift b₁ r hr) s hs))
      ((actions (restrictConeChartLift b₁ r hr)).pullback s h₁)
      (coneQuotientRestriction Q (restrictConeChartLift b₁ r hr) s hs))
    {projectionChart : RelativeConeEmbeddingChart p}
    (projection : NormalSheafChartChange p coneSchemeMapComp projectionChart A.refinementLift.chart)
    {Leg : Type 1} (leg : Leg) : Prop :=
  let b₀' := restrictConeChartLift b₀ r hr
  let b₁' := restrictConeChartLift b₁ r hr
  let b₀'' := restrictConeChartLift b₀' s hs
  let b₁'' := restrictConeChartLift b₁' s hs
  let d₀ := restrictConeChartLift b₀ (s ≫ r) hsr
  let d₁ := restrictConeChartLift b₁ (s ≫ r) hsr
  ∃ (C : RelativeConeAmbientQuotientComparisonData B b₀'' b₁'' (Q b₀.chart) (Q b₁.chart) H)
    (proj : NormalSheafChartChange p coneSchemeMapComp C.refinementLift.chart A.refinementLift.chart),
    HEq C.refinementLift.chart projectionChart ∧ HEq proj projection ∧
    d₀.reindex (coneChartLiftCompositeReindex r s t) = b₀'' ∧
    d₁.reindex (coneChartLiftCompositeReindex r s t) = b₁'' ∧
    D.refinementLift.reindex (coneChartLiftCompositeReindex r s t) = C.refinementLift ∧
    HEq C.leg₀ D.leg₀ ∧ HEq C.leg₁ D.leg₁ ∧
    HEq C.equivalence₀ D.equivalence₀ ∧ HEq C.equivalence₁ D.equivalence₁ ∧
    HEq (actions b₀'') (actions d₀) ∧ HEq (actions b₁'') (actions d₁) ∧
    HEq (spans b₀'' b₁'' C) (spans d₀ d₁ D) ∧
    let M₀ := coneQuotientOn Q b₀''
    let M₁ := coneQuotientOn Q b₁''
    let span := C.equivalence₀.hom ≫ C.equivalence₁.inv
    let l₀ := coneQuotientRestriction Q b₀' s hs
    let l₁ := coneQuotientRestriction Q b₁' s hs
    ∃ (via : l₀ ≫ (OverMap s).whiskerLeft (A.equivalence₀.hom ≫ A.equivalence₁.inv) ≅ span ≫ l₁)
      (j₀ : M₀ ⟶ (OverMap (s ≫ r)).comp (coneQuotientOn Q b₀))
      (j₁ : M₁ ⟶ (OverMap (s ≫ r)).comp (coneQuotientOn Q b₁))
      (direct : j₀ ≫ (OverMap (s ≫ r)).whiskerLeft (comparison b₀ b₁) ≅ span ≫ j₁),
      IsRelativeConeRefinementSpanCell A s hs C proj leg via ∧
      IsEquivariantQuotientCell (actions b₀'') ((actions b₁').pullback s h₁)
        (sourceTransport.comp spanPullback.data) ((spans b₀'' b₁'' C).comp targetTransport) via ∧
      j₀ = coneQuotientCompositeRestriction (Q b₀.chart) b₀.map r s ∧
      j₁ = coneQuotientCompositeRestriction (Q b₁.chart) b₁.map r s ∧
      HEq direct (localize b₀ b₁ (s ≫ r) hsr D hD aD) ∧
      IsRelativeConeRestrictionOnRefinement r s
        (coneQuotientRestriction Q b₀ r hr) (coneQuotientRestriction Q b₁ r hr) l₀ l₁ j₀ j₁
        (localize b₀ b₁ r hr A hA aA) direct via

/-- The local compatibility data respect refinements when, for every pair of
ambient comparison data, an étale cover admits a common comparison refinement
whose branch compatibilities hold (equivariantly for the shared span pullbacks
and chart transports) and whose choice comparison identifies the two
localizations. -/
def RelativeConeLocalizationsRespectRefinements {B : Scheme.{0}} {base : StackOver B}
    {atlas : SmoothAtlas S.toSchPseudofunctor}
    {Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U}
    {comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁}
    {actions : RelativeConeChartActions Q} (spans : RelativeConeSpanActions (B := B) actions)
    {pullbackCoherent : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (b : RelativeConeChartLift (p := p) t), (actions b).PullbackCoherent r}
    (spanPullbacks : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (b₀ b₁ : RelativeConeChartLift (p := p) t)
        {G : Quotient T}
        (span : RelativeConeAmbientQuotientComparisonData B b₀ b₁ (Q b₀.chart) (Q b₁.chart) G),
        RelativeConeEquivariantPullbackData r (pullbackCoherent r b₀) (pullbackCoherent r b₁)
          (spans b₀ b₁ span))
    (transports : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (hr : Etale r) (b : RelativeConeChartLift (p := p) t),
        RelativeConeEquivariantComparisonData _ _ (actions (restrictConeChartLift b r hr))
          ((actions b).pullback r (pullbackCoherent r b)) (coneQuotientRestriction Q b r hr))
    (localize : RelativeConeComparisonLocalizations base atlas Q comparison) : Prop :=
  ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t) (r : W ⟶ T) (hr : Etale r) {G G' : Quotient W},
    let b₀' := restrictConeChartLift b₀ r hr
    let b₁' := restrictConeChartLift b₁ r hr
    ∀ (A : RelativeConeAmbientQuotientComparisonData B b₀' b₁' (Q b₀.chart) (Q b₁.chart) G)
      (A' : RelativeConeAmbientQuotientComparisonData B b₀' b₁' (Q b₀.chart) (Q b₁.chart) G')
      (hA : A.baseStack = base) (aA : HEq A.atlas atlas)
      (hA' : A'.baseStack = base) (aA' : HEq A'.atlas atlas),
    ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage W,
      ∀ i : cover.I₀,
        let s := cover.f i
        ∃ hs : Etale s,
          letI := hr
          letI := hs
          let hsr : Etale (s ≫ r) := inferInstance
          let b₀'' := restrictConeChartLift b₀ (s ≫ r) hsr
          let b₁'' := restrictConeChartLift b₁ (s ≫ r) hsr
          ∃ (H : Quotient (cover.X i))
            (J : RelativeConeAmbientQuotientComparisonData B (restrictConeChartLift A.refinementLift s hs)
              (restrictConeChartLift A'.refinementLift s hs) A.refinementPresentation.quotient
              A'.refinementPresentation.quotient H)
            (D D' : RelativeConeAmbientQuotientComparisonData B b₀'' b₁'' (Q b₀.chart) (Q b₁.chart) H)
            (hD : D.baseStack = base) (aD : HEq D.atlas atlas)
            (hD' : D'.baseStack = base) (aD' : HEq D'.atlas atlas),
            J.baseStack = base ∧ HEq J.atlas atlas ∧
            D.refinementLift.reindex (coneChartLiftCompositeReindex r s t) = J.refinementLift ∧
            D'.refinementLift.reindex (coneChartLiftCompositeReindex r s t) = J.refinementLift ∧
            RelativeConeLocalizationRefinementBranch spans localize b₀ b₁ r hr s hs hsr A hA aA D hD aD
              (spanPullbacks s b₀' b₁' A) (transports s hs b₀') (transports s hs b₁')
              J.projection₀ J.leg₀ ∧
            RelativeConeLocalizationRefinementBranch spans localize b₀ b₁ r hr s hs hsr A' hA' aA' D' hD' aD'
              (spanPullbacks s b₀' b₁' A') (transports s hs b₀') (transports s hs b₁')
              J.projection₁ J.leg₁ ∧
            ∃ c : RelativeConeAmbientChoiceComparison b₀'' b₁'' (Q b₀.chart) (Q b₁.chart) H D D',
              IsEquivariantQuotientCell (actions b₀'') (actions b₁'')
                (spans b₀'' b₁'' D) (spans b₀'' b₁'' D') c.choiceComparison ∧
              localize b₀ b₁ (s ≫ r) hsr D' hD' aD' = localize b₀ b₁ (s ≫ r) hsr D hD aD ≪≫
                whiskerRightIso c.choiceComparison (coneQuotientRestriction Q b₁ (s ≫ r) hsr)

end HodgeAtoms.Stack
