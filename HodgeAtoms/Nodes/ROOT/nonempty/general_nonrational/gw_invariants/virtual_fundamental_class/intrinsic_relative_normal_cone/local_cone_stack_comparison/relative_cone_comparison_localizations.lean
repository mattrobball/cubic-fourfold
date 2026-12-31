module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_span_pasting_public.ambientSpanCompose

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

variable {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}

/-- For each embedded étale refinement and each ambient comparison datum with
the fixed base stack and atlas, specify a 2-isomorphism from the source quotient
restriction followed by the pulled-back comparison to the first ambient
equivalence followed by the inverse of the second and the target quotient
restriction. -/
def RelativeConeComparisonLocalizations {B : Scheme.{0}} (base : StackOver B)
    (atlas : SmoothAtlas S.toSchPseudofunctor)
    (Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U)
    (comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁) :=
  ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t) (r : W ⟶ T) (hr : Etale r) {G : Quotient W}
    (ambient : RelativeConeAmbientQuotientComparisonData B
      (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr) (Q b₀.chart) (Q b₁.chart) G)
    (_ : ambient.baseStack = base) (_ : HEq ambient.atlas atlas),
      coneQuotientRestriction Q b₀ r hr ≫ (OverMap r).whiskerLeft (comparison b₀ b₁) ≅
        (ambient.equivalence₀.hom ≫ ambient.equivalence₁.inv) ≫ coneQuotientRestriction Q b₁ r hr

/-- The chosen family of local comparison isomorphisms is compatible with
ambient changes of comparison datum when, for the same embedded refinement,
the two isomorphisms differ by the chart comparison pasted from the difference
homotopy on each leg. This is an imposed condition on the family, not a
consequence of the existence of its individual isomorphisms. -/
@[no_expose] def RelativeConeLocalizationsRespectAmbientMaps {B : Scheme.{0}} {base : StackOver B}
    {atlas : SmoothAtlas S.toSchPseudofunctor}
    {Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U}
    {comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁}
    {A : RelativeConeChartActions Q} (spans : RelativeConeSpanActions (B := B) A)
    (localize : RelativeConeComparisonLocalizations base atlas Q comparison) : Prop :=
  ∀ {T W : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t) (r : W ⟶ T) (hr : Etale r) {G : Quotient W}
    (a a' : RelativeConeAmbientQuotientComparisonData B
      (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr) (Q b₀.chart) (Q b₁.chart) G)
    (hb : a.baseStack = base) (ha : HEq a.atlas atlas)
    (hb' : a'.baseStack = base) (ha' : HEq a'.atlas atlas),
    a.refinementLift = a'.refinementLift →
    ∃ c : RelativeConeAmbientChoiceComparison (restrictConeChartLift b₀ r hr)
          (restrictConeChartLift b₁ r hr) (Q b₀.chart) (Q b₁.chart) G a a',
      let b₀' := restrictConeChartLift b₀ r hr
      let b₁' := restrictConeChartLift b₁ r hr
      IsEquivariantQuotientCell (A b₀') (A b₁') (spans b₀' b₁' a) (spans b₀' b₁' a')
        c.choiceComparison ∧
      localize b₀ b₁ r hr a' hb' ha' = localize b₀ b₁ r hr a hb ha ≪≫
        whiskerRightIso c.choiceComparison (coneQuotientRestriction Q b₁ r hr)

/-- Compatibility of three chosen comparison modifications in the bicategory of
Cat-valued pseudofunctors on the opposite of the slice of schemes. Restriction
along `r` is precomposition with `(Over.map r).op`. The direct and successive
pastings must agree, using the restriction compositor and the counit of the
middle equivalence. -/
@[no_expose] def IsRelativeConeCompositionOnRefinement
    {T W : Scheme.{0}} (r : W ⟶ T)
    {F₀ F₁ F₂ : Quotient T} {L₀ L₁ L₂ G : Quotient W}
    (k₀ : L₀ ⟶ (OverMap r).comp F₀) (k₁ : L₁ ⟶ (OverMap r).comp F₁)
    (k₂ : L₂ ⟶ (OverMap r).comp F₂)
    (e₀ : L₀ ≌ G) (e₁ : L₁ ≌ G) (e₂ : L₂ ≌ G)
    {f₀₁ : F₀ ⟶ F₁} {f₁₂ : F₁ ⟶ F₂} {f₀₂ : F₀ ⟶ F₂} (cell : f₀₁ ≫ f₁₂ ≅ f₀₂)
    (c₀₁ : k₀ ≫ (OverMap r).whiskerLeft f₀₁ ≅ (e₀.hom ≫ e₁.inv) ≫ k₁)
    (c₁₂ : k₁ ≫ (OverMap r).whiskerLeft f₁₂ ≅ (e₁.hom ≫ e₂.inv) ≫ k₂)
    (c₀₂ : k₀ ≫ (OverMap r).whiskerLeft f₀₂ ≅ (e₀.hom ≫ e₂.inv) ≫ k₂) : Prop :=
  let R := Pseudofunctor.precomp Cat.{1, 1} (OverMap r)
  let a₀₁ := e₀.hom ≫ e₁.inv
  let a₁₂ := e₁.hom ≫ e₂.inv
  let geom := ambientSpanCompose e₀ e₁ e₂
  let pullCell := (R.toPrelaxFunctor.mapFunctor F₀ F₂).mapIso cell
  associator k₀ (R.map f₀₁) (R.map f₁₂) ≪≫
      whiskerLeftIso k₀ ((R.mapComp f₀₁ f₁₂).symm ≪≫ pullCell) ≪≫ c₀₂ =
    whiskerRightIso c₀₁ (R.map f₁₂) ≪≫
      associator a₀₁ k₁ (R.map f₁₂) ≪≫ whiskerLeftIso a₀₁ c₁₂ ≪≫
      (associator a₀₁ a₁₂ k₂).symm ≪≫ whiskerRightIso geom k₂

/-- Compare restriction to a common embedded chart directly and by way of an
intermediate scheme. Here `Quotient T` is the bicategory of Cat-valued
pseudofunctors on the opposite of the category of schemes over `T`, with strong
transformations and modifications. `OverMap r` is precomposition along the
induced functor on slice categories. The compositor identifies restriction
along the composite `V ⟶ W ⟶ T` with successive restriction, and `u₀`, `u₁`
have identity components under these source and target identifications. -/
@[no_expose] def IsRelativeConeRestrictionOnRefinement
    {T W V : Scheme.{0}} (r : W ⟶ T) (s : V ⟶ W)
    {F₀ F₁ : Quotient T} {L₀ L₁ : Quotient W} {M₀ M₁ : Quotient V}
    (k₀ : L₀ ⟶ (OverMap r).comp F₀) (k₁ : L₁ ⟶ (OverMap r).comp F₁)
    (l₀ : M₀ ⟶ (OverMap s).comp L₀) (l₁ : M₁ ⟶ (OverMap s).comp L₁)
    (j₀ : M₀ ⟶ (OverMap (s ≫ r)).comp F₀) (j₁ : M₁ ⟶ (OverMap (s ≫ r)).comp F₁)
    {f : F₀ ⟶ F₁} {g : L₀ ⟶ L₁} {a : M₀ ⟶ M₁}
    (cell : k₀ ≫ (OverMap r).whiskerLeft f ≅ g ≫ k₁)
    (direct : j₀ ≫ (OverMap (s ≫ r)).whiskerLeft f ≅ a ≫ j₁)
    (localCell : l₀ ≫ (OverMap s).whiskerLeft g ≅ a ≫ l₁) : Prop :=
  let R := Pseudofunctor.precomp Cat.{1, 1} (OverMap r)
  let P := Pseudofunctor.precomp Cat.{1, 1} (OverMap s)
  let C := Pseudofunctor.precomp Cat.{1, 1} (OverMap (s ≫ r))
  let compositor : C ⟶ R.comp P :=
    eqToHom (congrArg (fun v => Pseudofunctor.precomp Cat v.op.toPseudofunctor)
      (Over.mapComp_eq s r)) ≫
      Pseudofunctor.precompCompHom Cat (Over.map s).op (Over.map r).op
  let χ₀ := compositor.app F₀
  let χ₁ := compositor.app F₁
  let cf := C.map f
  let prf := P.map (R.map f)
  let pg := P.map g
  let pk₀ := P.map k₀
  let pk₁ := P.map k₁
  ∃ (u₀ : j₀ ≫ χ₀ ≅ l₀ ≫ pk₀) (u₁ : j₁ ≫ χ₁ ≅ l₁ ≫ pk₁),
    (∀ U, ∃ h : (j₀ ≫ χ₀).app U = (l₀ ≫ pk₀).app U,
      u₀.hom.as.app U = eqToHom h) ∧
    (∀ U, ∃ h : (j₁ ≫ χ₁).app U = (l₁ ≫ pk₁).app U,
      u₁.hom.as.app U = eqToHom h) ∧
    let pullCell := (P.mapComp k₀ (R.map f)).symm ≪≫
      (P.toPrelaxFunctor.mapFunctor _ _).mapIso cell ≪≫ P.mapComp g k₁
    whiskerRightIso direct χ₁ =
      associator j₀ cf χ₁ ≪≫ whiskerLeftIso j₀ (compositor.naturality f) ≪≫
      (associator j₀ χ₀ prf).symm ≪≫ whiskerRightIso u₀ prf ≪≫
      associator l₀ pk₀ prf ≪≫ whiskerLeftIso l₀ pullCell ≪≫
      (associator l₀ pg pk₁).symm ≪≫ whiskerRightIso localCell pk₁ ≪≫
      associator a l₁ pk₁ ≪≫ whiskerLeftIso a u₁.symm ≪≫ (associator a j₁ χ₁).symm

end HodgeAtoms.Stack
