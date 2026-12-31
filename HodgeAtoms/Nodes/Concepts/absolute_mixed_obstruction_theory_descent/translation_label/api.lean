module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.lift_with_marking
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.translation_transport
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

/-- For a neutral square compatible with the total markings, a cell lifting a total comparison over the specified right translation has the prescribed atlas group label. -/
theorem mixedTranslationLabel {k : Type} [Field k] {r : ℕ}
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
    ∀ (eK : map A ⋙ W ≅ I ⋙ N.functor)
      (eQ : map q.left ⋙ sliceExtensionTotalComparison F ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T),
    ∀ (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n) (_hw : W.IsEquivalence) (α : moved ⋙ N.functor ≅ point ⋙ N.functor),
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (I.obj x).base = (schemeStackTotalFunctor S).obj ((map M.toBase).obj x),
          eQ.inv.app ((map A).obj x) ≫
            (sliceExtensionTotalComparison F).map (totalModificationComponent β x).hom ≫
            E.hom.app ((map M.toBase).obj x) =
              (eK.hom.app x).base ≫ eqToHom (Functor.congr_obj N.functor_forget (I.obj x)) ≫ L.map (eqToHom h)) →
      (∀ z : D.CoGrothendieck,
      ∃ (g : (point.obj z).base ⟶ T.X) (p : (point.obj z).base.left = z.base),
      g.left = eqToHom p ≫ ((actFst (G := T.X) M.toBase).app ⟨op z.base⟩ |>.toFunctor.obj z.fiber).down.as ∧
      ∃ h : (moved.obj z).base = (point.obj z).base,
        (α.hom.app z).base ≫ eqToHom (Functor.congr_obj N.functor_forget (point.obj z)) =
          eqToHom (Functor.congr_obj N.functor_forget (moved.obj z)) ≫
          L.map (eqToHom h) ≫ trivialTorsorRightTranslation T g) →
    ∃ (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
      AtlasGroupLabel T M act A q.left n E β actAtlasCell := by
  intro S T M q F A P I N W L act D proj point moved eK eQ n E β hw α hβ hα
  let lift := mixedLiftWithMarking (D := D) (B := M.X.toSchPseudofunctor)
    (Q := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor)
    (H := sliceExtension F) (Y := (schemeStack S).toSchPseudofunctor)
    act.smul proj A q.left M.toBase n β I N.functor W hw
    (Pseudofunctor.CoGrothendieck.forget _) (sliceExtensionTotalComparison F)
    (schemeStackTotalFunctor S ⋙ L) eK eQ E α
  refine ⟨lift.choose, ?_⟩
  intro V y
  let z : D.CoGrothendieck := ⟨V, y⟩
  refine (hβ ((map act.smul).obj z)).elim fun hx hmx => ?_
  refine (hβ ((map proj).obj z)).elim fun hy hmy => ?_
  refine (hα z).elim fun g h => h.elim fun p hp => hp.2.elim fun e he => ?_
  let i := eqToHom (Functor.congr_obj N.functor_forget (moved.obj z))
  let j := eqToHom (Functor.congr_obj N.functor_forget (point.obj z))
  refine (mixedTranslationTransport T hx hy e
    (((actFst (G := T.X) M.toBase).app ⟨op V⟩ |>.toFunctor.obj y).down.as)
    g p hp.1 i j (α.hom.app z).base he).elim fun h hd => hd.elim fun d hd => hd.elim fun g' hgg => ?_
  exact ⟨h,d,g',hgg.1,lift.choose_spec z (i ≫ L.map (eqToHom hx)) (j ≫ L.map (eqToHom hy))
    hmx hmy (trivialTorsorRightTranslation T g' ≫ L.map (eqToHom d)) hgg.2⟩
end
end HodgeAtoms
