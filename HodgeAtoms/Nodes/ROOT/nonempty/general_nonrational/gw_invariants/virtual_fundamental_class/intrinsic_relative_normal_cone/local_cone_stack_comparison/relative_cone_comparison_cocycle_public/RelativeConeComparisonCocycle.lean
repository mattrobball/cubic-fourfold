module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_geometric_cocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_different_embeddings
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Biequivalence
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

section RestrictionCoherence

universe u

open Bicategory





end RestrictionCoherence

/-- Chart quotient pseudofunctors are pulled back along each chart lift, and the
comparison, restriction and composition cells satisfy the specified reindexing,
unit, associativity and refinement pasting equations. -/
def RelativeConeComparisonCocycle
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (base : StackOver B) (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    (Q : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁) :
    Prop :=
    let F := fun {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b : RelativeConeChartLift (p := p) t) => coneQuotientOn Q b
    let pullLift := fun {T T' : Scheme.{0}}
        {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : T' ⟶ T) (hr : Etale r) (b : RelativeConeChartLift (p := p) t) =>
      restrictConeChartLift b r hr
    let κ := fun {T T' : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : T' ⟶ T) (hr : Etale r) (b : RelativeConeChartLift (p := p) t) =>
      coneQuotientRestriction Q b r hr
    (∀ {T : Scheme.{0}} {t t' : StackInGroupoids.Hom (schemeStack T) X}
        (e : (show (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor from t) ≅ t') (b₀ b₁ : RelativeConeChartLift (p := p) t),
      HEq (comparison (b₀.reindex e) (b₁.reindex e)) (comparison b₀ b₁)) ∧
    ∃ actions : RelativeConeChartActions Q,
    (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b : RelativeConeChartLift (p := p) t), (actions b).PresentsChart hS atlas b) ∧
    ∃ comparisons : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t),
        RelativeConeEquivariantComparisonData _ _ (actions b₀) (actions b₁) (comparison b₀ b₁),
    ∃ pullbackCoherent : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (b : RelativeConeChartLift (p := p) t), (actions b).PullbackCoherent r,
    ∃ pullbacks : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (b₀ b₁ : RelativeConeChartLift (p := p) t),
        RelativeConeEquivariantPullbackData r (pullbackCoherent r b₀) (pullbackCoherent r b₁)
          (comparisons b₀ b₁),
    ∃ transports : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (hr : Etale r) (b : RelativeConeChartLift (p := p) t),
        RelativeConeEquivariantComparisonData _ _ (actions (pullLift r hr b))
          ((actions b).pullback r (pullbackCoherent r b)) (κ r hr b),
    ∃ spans : RelativeConeSpanActions (B := B) actions,
    ∃ spanPullbacks : ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (b₀ b₁ : RelativeConeChartLift (p := p) t)
        {G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
        (span : RelativeConeAmbientQuotientComparisonData B b₀ b₁ (Q b₀.chart) (Q b₁.chart) G),
        RelativeConeEquivariantPullbackData r (pullbackCoherent r b₀) (pullbackCoherent r b₁)
          (spans b₀ b₁ span),
    ∃ localize : RelativeConeComparisonLocalizations base atlas Q comparison,
    (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t),
      ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T,
        ∀ i : cover.I₀,
          let r := cover.f i
          ∃ hr : Etale r,
            ∃ (G : LocallyDiscrete (Over (cover.X i))ᵒᵖ ⥤ᵖ Cat.{1, 1})
              (span : RelativeConeAmbientQuotientComparisonData B (pullLift r hr b₀)
                (pullLift r hr b₁) (Q b₀.chart) (Q b₁.chart) G),
              span.baseStack = base ∧ HEq span.atlas atlas) ∧
    RelativeConeLocalizationsRespectAmbientMaps spans localize ∧
    RelativeConeLocalizationsRespectRefinements spans spanPullbacks transports localize ∧
    (∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t) (r : W ⟶ T) (hr : Etale r)
        {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
        (span : RelativeConeAmbientQuotientComparisonData B (pullLift r hr b₀)
          (pullLift r hr b₁) (Q b₀.chart) (Q b₁.chart) G)
        (hBase : span.baseStack = base) (hAtlas : HEq span.atlas atlas),
      IsEquivariantQuotientCell (actions (pullLift r hr b₀)) ((actions b₁).pullback r (pullbackCoherent r b₁))
        ((transports r hr b₀).comp (pullbacks r b₀ b₁).data)
        ((spans (pullLift r hr b₀) (pullLift r hr b₁) span).comp (transports r hr b₁))
        (localize b₀ b₁ r hr span hBase hAtlas)) ∧
    ∃ identityLift successiveLift identityKappa successiveKappa
      identityComparison successiveComparison,
    ∃ restrict : ∀ {T T' : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : T' ⟶ T) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) t),
        κ r hr b₀ ≫ (OverMap r).whiskerLeft (comparison b₀ b₁) ≅
          comparison (pullLift r hr b₀) (pullLift r hr b₁) ≫ κ r hr b₁,
    RelativeConeRestrictionCoherenceWitness F pullLift κ comparison
      identityLift successiveLift identityKappa successiveKappa
      identityComparison successiveComparison restrict ∧
    (∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : W ⟶ T) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) t),
      RelativeConeRestrictionIsGeometric localize r hr b₀ b₁
        (pullbacks r b₀ b₁) (comparisons (pullLift r hr b₀) (pullLift r hr b₁))
        (transports r hr b₀) (transports r hr b₁)
        (restrict r hr b₀ b₁)) ∧
    (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b : RelativeConeChartLift (p := p) t),
      (identityLift b).hom =
        eqToHom (congrArg
          (fun (m : T ⟶ b.chart.U) => (OverMap m).comp (Q b.chart))
          (Category.id_comp b.map))) ∧
    (∀ {T T₁ T₂ : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁) (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂)
        (b : RelativeConeChartLift (p := p) t),
      letI := hr₁
      letI := hr₂
      (successiveLift r₁ hr₁ r₂ hr₂ b).hom =
        eqToHom (congrArg
          (fun (m : T₂ ⟶ b.chart.U) => (OverMap m).comp (Q b.chart))
          (Category.assoc r₂ r₁ b.map))) ∧
    (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t),
      let b₀' := pullLift (𝟙 T) inferInstance b₀
      let b₁' := pullLift (𝟙 T) inferInstance b₁
      let target : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor := t
      let cell := Bicategory.whiskerRightIso (coneSchemeMapId T) target ≪≫
        Bicategory.leftUnitor target
      let f := comparison b₀ b₁
      b₀'.reindex cell = b₀ ∧ b₁'.reindex cell = b₁ ∧
      HEq (identityComparison b₀ b₁)
        (Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm)) ∧
    (∀ {T T₁ T₂ : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁) (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂)
        (b₀ b₁ : RelativeConeChartLift (p := p) t),
      letI := hr₁
      letI := hr₂
      let b₀' := pullLift r₂ hr₂ (pullLift r₁ hr₁ b₀)
      let b₁' := pullLift r₂ hr₂ (pullLift r₁ hr₁ b₁)
      let cell := coneChartLiftCompositeReindex r₁ r₂ t
      let f := comparison b₀' b₁'
      (pullLift (r₂ ≫ r₁) inferInstance b₀).reindex cell = b₀' ∧
      (pullLift (r₂ ≫ r₁) inferInstance b₁).reindex cell = b₁' ∧
      HEq (successiveComparison r₁ hr₁ r₂ hr₂ b₀ b₁)
        (Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm)) ∧
    (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b : RelativeConeChartLift (p := p) t) (U : LocallyDiscrete (Over T)ᵒᵖ),
      HEq ((identityKappa b).hom.as.app U) (𝟙 (𝟙 ((F b).obj U)))) ∧
    (∀ {T T₁ T₂ : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁) (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂)
        (b : RelativeConeChartLift (p := p) t) (U : LocallyDiscrete (Over T₂)ᵒᵖ),
      let b' := pullLift r₂ hr₂ (pullLift r₁ hr₁ b)
      HEq ((successiveKappa r₁ hr₁ r₂ hr₂ b).hom.as.app U) (𝟙 (𝟙 ((F b').obj U)))) ∧
    ∃ compose : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ b₂ : RelativeConeChartLift (p := p) t),
        comparison b₀ b₁ ≫ comparison b₁ b₂ ≅ comparison b₀ b₂,
      (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ b₂ : RelativeConeChartLift (p := p) t),
        RelativeConeCompositionIsGeometric hS localize b₀ b₁ b₂
          (comparisons b₀ b₁) (comparisons b₁ b₂) (comparisons b₀ b₂) (compose b₀ b₁ b₂)) ∧
      (∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ b₂ b₃ : RelativeConeChartLift (p := p) t),
        (Bicategory.whiskerRightIso (compose b₀ b₁ b₂) (comparison b₂ b₃)) ≪≫
          compose b₀ b₂ b₃ =
        (Bicategory.associator (comparison b₀ b₁) (comparison b₁ b₂)
          (comparison b₂ b₃)) ≪≫
          (Bicategory.whiskerLeftIso (comparison b₀ b₁) (compose b₁ b₂ b₃)) ≪≫
            compose b₀ b₁ b₃) ∧
      ∀ {T T' : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (r : T' ⟶ T) (hr : Etale r) (b₀ b₁ b₂ : RelativeConeChartLift (p := p) t),
        let ρ := OverMap r
        let b₀' := pullLift r hr b₀
        let b₁' := pullLift r hr b₁
        let b₂' := pullLift r hr b₂
        let e₀₁ := comparison b₀ b₁
        let e₁₂ := comparison b₁ b₂
        let e₀₁' := comparison b₀' b₁'
        let e₁₂' := comparison b₁' b₂'
        let k₀ := κ r hr b₀
        let k₁ := κ r hr b₁
        let k₂ := κ r hr b₂
        let h := ((ρ.precomposition Cat.{1, 1}).toPrelaxFunctor.mapFunctor (F b₀) (F b₂)).mapIso (compose b₀ b₁ b₂)
        (Bicategory.associator k₀ (ρ.whiskerLeft e₀₁) (ρ.whiskerLeft e₁₂)) ≪≫
          Bicategory.whiskerLeftIso k₀ ((ρ.whiskerLeftComp e₀₁ e₁₂).symm ≪≫ h) ≪≫
          restrict r hr b₀ b₂ =
        Bicategory.whiskerRightIso (restrict r hr b₀ b₁) (ρ.whiskerLeft e₁₂) ≪≫
          Bicategory.associator e₀₁' k₁ (ρ.whiskerLeft e₁₂) ≪≫
          Bicategory.whiskerLeftIso e₀₁' (restrict r hr b₁ b₂) ≪≫
          (Bicategory.associator e₀₁' e₁₂' k₂).symm ≪≫
          Bicategory.whiskerRightIso (compose b₀' b₁' b₂') k₂

end HodgeAtoms.Stack
