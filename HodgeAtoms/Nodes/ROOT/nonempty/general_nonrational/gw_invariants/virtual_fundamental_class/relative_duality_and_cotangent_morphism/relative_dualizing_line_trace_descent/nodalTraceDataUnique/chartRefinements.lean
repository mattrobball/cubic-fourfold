module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The curve chart map of a nodal scheme chart is representable étale whenever its base chart
map is representable étale. -/
theorem nodalChart_toCurve_isRepresentableEtale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U : NodalSchemeChart f) (hBase : IsRepresentableWith (HoldsViaSome @Etale) U.toBase) :
    IsRepresentableWith (HoldsViaSome @Etale) U.toCurve :=
  HodgeAtoms.Stack.isRepresentableWith_etale_of_twoCartesian U.family f U.toCurve U.toBase hBase
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩

/-- Pulling back a nodal scheme chart along any morphism from a quasi-compact quasi-separated
scheme yields a nodal scheme chart and a canonical refinement. -/
theorem exists_pullbackNodalChart
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U : NodalSchemeChart f) (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T]
    (g : T ⟶ U.base) :
    ∃ (sq : Square[(schemeStack (pullback U.family g)).toSchPseudofunctor;
        (schemeStackMap (pullback.fst U.family g)).vcomp U.toCurve,
        schemeStackMap (pullback.snd U.family g);
        f, (schemeStackMap g).vcomp U.toBase]),
      letI : PrestableFamily U.family := U.prestable
      let V : NodalSchemeChart f :=
        { base := T
          baseCompact := inferInstance
          baseQuasiSeparated := inferInstance
          curve := pullback U.family g
          toBase := (schemeStackMap g).vcomp U.toBase
          toCurve := (schemeStackMap (pullback.fst U.family g)).vcomp U.toCurve
          family := pullback.snd U.family g
          prestable := TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd U.family g
          cartesian := sq }
      ∃ r : NodalChartRefinement U V,
        r.baseMap = g ∧ r.curveMap = pullback.fst U.family g ∧
        HEq r.baseCell (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack T).toSchPseudofunctor) (G := S.toSchPseudofunctor)) V.toBase) ∧
        HEq r.curveCell (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack V.curve).toSchPseudofunctor) (G := X.toSchPseudofunctor)) V.toCurve) := by
  letI : PrestableFamily U.family := U.prestable
  let sqSch : IsPullback (pullback.fst U.family g) (pullback.snd U.family g) U.family g :=
    IsPullback.of_hasPullback U.family g
  obtain ⟨Qsch, hapexSch, hfstSch, hsndSch⟩ := Stack.schemePullbackIsTwoCartesian sqSch
  let sqAtSch : Square[(schemeStack (pullback U.family g)).toSchPseudofunctor;
      schemeStackMap (pullback.fst U.family g), schemeStackMap (pullback.snd U.family g);
      schemeStackMap U.family, schemeStackMap g] :=
    TwoCartesianSquareAt.mk Qsch hapexSch hfstSch hsndSch
  have hcellSch : (cartesianSquareCell sqAtSch).hom = (schemeNodalSquareCell sqSch).hom := by
    ext i x
    exact Discrete.hom_eq
  obtain ⟨sq, hsq⟩ := HodgeAtoms.Stack.exists_cartesianSquareCell_hcomp U.cartesian sqAtSch
  let V : NodalSchemeChart f :=
    { base := T
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := pullback U.family g
      toBase := (schemeStackMap g).vcomp U.toBase
      toCurve := (schemeStackMap (pullback.fst U.family g)).vcomp U.toCurve
      family := pullback.snd U.family g
      prestable := TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd U.family g
      cartesian := sq }
  refine ⟨sq, ⟨g, pullback.fst U.family g, sqSch,
    @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack T).toSchPseudofunctor) (G := S.toSchPseudofunctor)) V.toBase,
    @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack V.curve).toSchPseudofunctor) (G := X.toSchPseudofunctor)) V.toCurve,
    ?_⟩, rfl, rfl, HEq.rfl, HEq.rfl⟩
  apply Iso.ext
  dsimp only [V]
  simp only [Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.id_whiskerRight, Category.id_comp, asIso_hom]
  have hw := Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u})
    (schemeStackMap (pullback.snd U.family g)) ((schemeStackMap g).vcomp U.toBase)
  erw [hw, Category.comp_id]
  exact hsq.trans (congrArg (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
    (cartesianSquareCell U.cartesian).hom) hcellSch)

/-- Given two nodal scheme charts and maps from a quasi-compact quasi-separated scheme `T`
into their bases together with a 2-isomorphism over `S`, there is a common nodal chart
refinement over `T` whose base maps and base 2-cells are the prescribed ones. -/
theorem exists_common_nodalChartRefinement
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U₁ U₂ : NodalSchemeChart f) (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T]
    (g₁ : T ⟶ U₁.base) (g₂ : T ⟶ U₂.base)
    (α : Cell(schemeStack T, S; (schemeStackMap g₂).vcomp U₂.toBase,
      (schemeStackMap g₁).vcomp U₁.toBase)) :
    ∃ (V : NodalSchemeChart f) (r₁ : NodalChartRefinement U₁ V) (r₂ : NodalChartRefinement U₂ V),
      V.base = T ∧
      HEq r₁.baseMap g₁ ∧ HEq r₂.baseMap g₂ ∧
      HEq r₁.baseCell (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((schemeStackMap g₁).vcomp U₁.toBase)) ∧
      HEq r₂.baseCell α := by
  letI : PrestableFamily U₁.family := U₁.prestable
  obtain ⟨sq₁, r₁, hr₁b, -, hr₁bc, -⟩ := exists_pullbackNodalChart U₁ T g₁
  let V₁ : NodalSchemeChart f :=
    { base := T
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := pullback U₁.family g₁
      toBase := (schemeStackMap g₁).vcomp U₁.toBase
      toCurve := (schemeStackMap (pullback.fst U₁.family g₁)).vcomp U₁.toCurve
      family := pullback.snd U₁.family g₁
      prestable := TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd U₁.family g₁
      cartesian := sq₁ }
  obtain ⟨k₂, hpb₂, cCell₂, hcoheres₂⟩ :=
    exists_nodalChartRefinement_of_baseMap U₂ V₁ g₂ α
  let r₂ : NodalChartRefinement U₂ V₁ := ⟨g₂, k₂, hpb₂, α, cCell₂, hcoheres₂⟩
  exact ⟨V₁, r₁, r₂, rfl, heq_of_eq hr₁b, HEq.rfl, hr₁bc, HEq.rfl⟩

end HodgeAtoms
