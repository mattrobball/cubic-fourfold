module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeQuotientScalarActionData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal


set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The scalar action is presented on the pullback of the chart quotient presentation for
the given algebraicity proof and smooth atlas. For every cone point the degree-one section
determines the quotient substack, and the chart presentation satisfies its explicit
pullback compatibility predicate. -/
def RelativeConeQuotientScalarActionData.PresentsChart
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (D : RelativeConeQuotientScalarActionData F)
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    (b : RelativeConeChartLift (p := p) t) : Prop :=
  letI := b.chart.isClosedImmersion
  let PB := Scheme.Modules.pullback b.map
  let I : Scheme.Modules _ := (Scheme.Hom.conormal b.chart.i).obj
  let C := (Over.pullback b.map).obj ((Over.mk b.chart.i.normalConeToBase))
  let J := Scheme.fppfTopology.over T
  ∃ P : RelativeConeChartQuotientPresentation b.chart,
    P.algebraicBase = hS ∧
    P.smoothAtlas = atlas ∧
    IsChartCotangentDifferential hS atlas b.chart P.tangentDual.obj P.differential ∧
    ∃ (eQ : F = (OverMap b.map).comp P.quotient)
      (eM : D.scalarModule = PB.obj P.tangentDual.obj) (eI : D.degreeModule = PB.obj I)
      (degreeOneSection : ∀ V : Over T, (V ⟶ C) → D.degreeOne.obj.obj (op V)),
      let formsA : D.scalars.obj ⋙ forget AddCommGrpCat ≅
          Forms (PB.obj P.tangentDual.obj) (𝟙_ (Scheme.Modules T)) := eM ▸ D.scalarForms
      let formsB : D.degreeOne.obj ⋙ forget AddCommGrpCat ≅
          Forms (PB.obj I) (𝟙_ (Scheme.Modules T)) := eI ▸ D.degreeForms
      let Q' := normalConeQuotientSubstack J D.scalars D.degreeOne D.presentation
        (yoneda.obj C) degreeOneSection
      let property := normalConeObjectProperty J D.scalars D.degreeOne D.presentation
        (yoneda.obj C) degreeOneSection
      letI : property.IsClosedUnderMapObj :=
        ⟨fun {_ _ x} hx m =>
          (normalConeObjectProperty_prop J D.scalars D.degreeOne
            D.presentation (yoneda.obj C) degreeOneSection _ _).mpr
            (NormalConeFactors_pullback J D.scalars D.degreeOne
              D.presentation (yoneda.obj C) degreeOneSection m.as.unop x
              ((normalConeObjectProperty_prop J D.scalars D.degreeOne
                D.presentation (yoneda.obj C) degreeOneSection _ _).mp hx))⟩
      let inclusion : Q' ⟶ abelianQuotientStack J D.scalars D.degreeOne D.presentation :=
        property.ι
      ∃ e : Bicategory.Equivalence ((OverMap b.map).comp P.quotient) Q',
        P.IsPullback b.map D.presentation formsA formsB (Iso.refl _)
          degreeOneSection inclusion e ∧
        D.inclusion = eqToHom eQ ≫ e.hom ≫ inclusion














end HodgeAtoms.Stack
