module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_translation
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.translation_label.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_lift
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_comparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_total
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.mixed_section_arrow
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget

/-- A natural isomorphism of action section diagrams with the torus label induces an isomorphism between the moved and projected marked units whose torsor map is right translation by that label. -/
theorem mixedMarkedTranslationLabel {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    let P := stackActionQuotientSlicePresentation T X.stack X.action
    let I := sliceExtensionTotalComparison X.stack.val
    let N := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let L := trivialTorsorFunctor T
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase),
    let D := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
    let proj := groupSchemeActionProjectionPseudofunctor T.X M
    let point := map proj ⋙ I
    let moved := map act.smul ⋙ I
    let U := actionSectionFunctor X.action X.stack.property.1
    let forgetA := Pseudofunctor.Grothendieck.forget X.action.action
    let labels := (yonedaGrp.obj T).singleObjSection.toFunctor
    ∀ (δ : point.op ⋙ U ≅ moved.op ⋙ U), (∀ z : D.CoGrothendieck,
      ∃ (g : (point.obj z).base ⟶ T.X) (p : (point.obj z).base.left = z.base),
      g.left = eqToHom p ≫ ((actFst (G := T.X) M.toBase).app ⟨op z.base⟩ |>.toFunctor.obj z.fiber).down.as ∧
      let t := labels.obj (op (point.obj z).base)
      ∃ h h', forgetA.map (δ.hom.app (op z)) = eqToHom h ≫ (⟨𝟙 (op (point.obj z).base), g⟩ : t ⟶ t) ≫ eqToHom h') →
    ∃ (α : moved ⋙ N.functor ≅ point ⋙ N.functor), (∀ z : D.CoGrothendieck,
      ∃ (g : (point.obj z).base ⟶ T.X) (p : (point.obj z).base.left = z.base),
      g.left = eqToHom p ≫ ((actFst (G := T.X) M.toBase).app ⟨op z.base⟩ |>.toFunctor.obj z.fiber).down.as ∧
      ∃ h : (moved.obj z).base = (point.obj z).base,
        (α.hom.app z).base ≫ eqToHom (Functor.congr_obj N.functor_forget (point.obj z)) =
          eqToHom (Functor.congr_obj N.functor_forget (moved.obj z)) ≫
          L.map (eqToHom h) ≫ trivialTorsorRightTranslation T g) := by
  intro S T M q F A P I N W L act D proj point moved U forgetA labels δ hδ
  have H := mixedMarkedUnitTranslation X act δ hδ
  revert N
  with_unfolding_all generalize (stackActionQuotient_unit_marked_exists
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).choose_spec.2.choose = N at H ⊢
  intro _
  exact H
end
end HodgeAtoms
