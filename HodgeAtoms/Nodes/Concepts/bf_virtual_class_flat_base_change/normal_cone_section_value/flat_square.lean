module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Along a flat base change of the ambient scheme the values of a section of the conormal module at the points of
the normal cone are the values of its pullback at the corresponding points. -/
theorem exists_normalConeSectionValue_square {U U' P P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U}
    {r : P' ⟶ P} [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (hr : AlgebraicGeometry.Flat r) (sq : IsPullback i' g r i) :
    ∃ q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase,
      IsPullback q.left i'.normalConeToBase i.normalConeToBase g ∧
      ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase) (w : Γ(i.conormal.obj, ⊤)),
        normalConeSectionValue i ((Over.map g).obj T) ((Over.map g).map c ≫ q) w =
          normalConeSectionValue i' T c
            (Scheme.Modules.Hom.app (conormalCartesianMap sq) ⊤ (g.pullbackSections i.conormal.obj ⊤ w)) := by
  haveI := hr
  obtain ⟨-, q, hq, h⟩ := normalConeFlatCartesianComparison sq
  refine ⟨q, hq, fun T c w => ?_⟩
  have h1 := h T c
  dsimp only at h1
  have hu : (Scheme.Modules.pullbackObjUnitIso (T.hom ≫ g)).inv ≫
      (Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ U.Modules) ≫
        (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp T.hom g)))
  have h2 : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj T)
        (((Over.map g).map c ≫ q) ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
            (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) := by
    refine (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).inv).mp ?_
    refine (congrArg (_ ≫ ·) hu.symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans h1).trans ?_
    simp only [Category.assoc]
  rw [normalConeSectionValue_def, normalConeSectionValue_def, conePointSectionValue_eq, conePointSectionValue_eq, h2]
  refine (congrArg (fun a => (relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver)).app ⊤
      (((Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq)).app ⊤ a))
      (Scheme.Hom.pullbackSections_comp g i.conormal.obj ⊤ T.hom w)).trans ?_
  exact congrArg (fun a => (relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver)).app ⊤ a)
      (Scheme.Hom.pullbackSections_naturality T.hom _ ⊤ (conormalCartesianMap sq)
        (g.pullbackSections i.conormal.obj ⊤ w))

end HodgeAtoms.Stack
