module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_lift
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_total
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit_fixed
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_stack
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cancel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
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

/-- Comparisons of the total atlas with the chosen marked unit and the forgetful map with torsor projection give a Cartesian neutral square whose components identify these two trivializations over each test. -/
theorem mixedMarkedAtlasSquare {k : Type} [Field k] {r : ℕ}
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
    ∀ (eK : map A ⋙ W ≅ I ⋙ N.functor)
      (eQ : map q.left ⋙ sliceExtensionTotalComparison F ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (totalProj F).map (E.hom.app x) = eqToHom h),
    ∃ (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n),
      IsTwoCartesianWithCell (F := (stackActionQuotient T X.stack X.action).X)
        (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X) (F' := M.X) (X' := schemeStack S)
        q.left n A M.toBase β ∧
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (I.obj x).base = (schemeStackTotalFunctor S).obj ((map M.toBase).obj x),
          eQ.inv.app ((map A).obj x) ≫
            (sliceExtensionTotalComparison F).map (totalModificationComponent β x).hom ≫
            E.hom.app ((map M.toBase).obj x) =
              (eK.hom.app x).base ≫ eqToHom (Functor.congr_obj N.functor_forget (I.obj x)) ≫ L.map (eqToHom h)) := by
  intro S T M q F A P I N W L eK eQ n E _
  have hfull := markedUnit_cartesian_fixed T X.stack X.action
  have hi : I.IsEquivalence := sliceExtensionTotalComparison_isEquivalence X.stack.val
  have hw : W.IsEquivalence :=
    have := sliceExtensionTotalComparison_isEquivalence P.1
    Functor.isEquivalence_trans (sliceExtensionTotalComparison P.1) P.2.val.functor
  have hj : (sliceExtensionTotalComparison F).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence F
  have ep := exists_toBase_marking X.stack.val X.stack.property.1 X.stack.property.2
  have hy : (schemeStackTotalFunctor S).IsEquivalence := inferInstance
  let D := ((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T X.action).toPseudofunctor.comp
    (𝟭 Cat.{1,1}).toPseudofunctor'
  have step := @mixedSquareStackModel S M.X (stackActionQuotient T X.stack X.action).X
    (quotientStackOver T.X (Over.mk (𝟙 S))).X (schemeStack S)
    q.left M.toBase A n F.CoGrothendieck _ X.stack.val D N.functor L I W
    (sliceExtensionTotalComparison F) (schemeStackTotalFunctor S) hi hw hj hy
  with_reducible
    have s1 := step eQ
    have s2 := s1 ep.choose
    have s3 := s2 eK
    have s4 := s3 E
    have s5 := s4 N.functor_forget
    have s6 := s5 ep.choose_spec
    have s7 := s6 hfull.1
    have s8 := s7 hfull.2
    exact s8
end
end HodgeAtoms
