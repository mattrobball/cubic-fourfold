module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_of_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_points_flat_square

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- An action on a normal cone induces the corresponding translation action after a flat
cartesian base change whenever the finite locally free coefficient module and conormal
differential are identified by the square. -/
theorem normalConeTangentActionFlatBaseChange
    {U U' P P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'}
    {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i)
    {W : FiniteLocallyFreeSheaf U} {W' : FiniteLocallyFreeSheaf U'}
    {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
    (β : (Scheme.Modules.pullback g).obj W.obj ≅ W'.obj)
    (hsquare : (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d')
    {degreeOne : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯
      (Over.mk i.normalConeToBase) ⟶ (Over.mk i.normalConeToBase)}
    (haction : IsNormalConeTangentAction i
      (HodgeAtoms.normalConeAmbientGluingIso i) degreeOne W d act)
    (hcanonical : ∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase),
      degreeOne.app (op T) c =
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
          (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) :
    ∃ degreeOne' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
        LinearForms i'.conormal.obj (UnitModule U'),
      ∃ act' : Total (FiniteLocallyFreeSheaf.dual W') ⨯
        (Over.mk i'.normalConeToBase) ⟶ (Over.mk i'.normalConeToBase),
        (∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
          degreeOne'.app (op T) c =
            relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
              (c ≫ (MorphismProperty.Over.forget _ _ U').map
                i'.normalConeToNormalSheafOver) ≫
              (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ∧
        (∀ (T : Over U'), Function.Injective (degreeOne'.app (op T))) ∧
        (∀ (T : Over U') (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
            (c : T ⟶ Over.mk i'.normalConeToBase),
          (show (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
            (Scheme.Modules.pullback T.hom).obj (UnitModule U') from
            degreeOne'.app (op T) (prod.lift v c ≫ act')) =
            ((Scheme.Modules.pullback T.hom).map d' ≫
              totalSpaceDualHomEquiv W' T v ≫
              (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
            (show (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
              (Scheme.Modules.pullback T.hom).obj (UnitModule U') from
              degreeOne'.app (op T) c)) ∧
        IsNormalConeTangentAction i'
          (HodgeAtoms.normalConeAmbientGluingIso i') degreeOne' W' d' act' := by
  have hdeg : degreeOne = normalConeCanonicalDegreeOne i := by
    ext T c
    obtain ⟨T⟩ := T
    exact (hcanonical T c).trans (normalConeCanonicalDegreeOne_app i T c).symm
  subst hdeg
  obtain ⟨-, q, hpb, hq⟩ := normalConeFlatCartesianComparison sq
  have hpts := normalConeTangentPoints_flat sq β hsquare q hq hpb
    (fun T v c => ⟨prod.lift v c ≫ act,
      isNormalConeTangentAction_translation i _ _ W d act haction T v c⟩)
  obtain ⟨act', htr, hlaws'⟩ := normalConeTangentActionOfPoints i'
    (HodgeAtoms.normalConeAmbientGluingIso i') W' d'
    (isNormalConeDegreeOneEmbedding_canonical i') hpts
  exact ⟨normalConeCanonicalDegreeOne i', act',
    fun T c => normalConeCanonicalDegreeOne_app i' T c,
    fun T => normalConeCanonicalDegreeOne_injective i' T, htr, hlaws'⟩

end HodgeAtoms.Stack
