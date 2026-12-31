module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.face_drop
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.assoc_equiv
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.act_whisker
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mul_whisker
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Flatness of the three faces of the action nerve. -/
theorem actionFacePullbacksExact
    (T : Grp (Over (Spec (.of ℂ)))) [IsAffineHom T.X.hom] [Smooth T.X.hom]
    [LocallyOfFinitePresentation T.X.hom]
    (M : StackOver (Spec (.of ℂ))) (hM : IsDeligneMumford M.X)
    (a : DmStackGroupAction (G := T.X) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a.mulWhisker ∧
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a.faceDrop ∧
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (a.assoc.vcomp a.actWhisker) := by
  have hFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (groupToBase (G := T.X)) :=
    schemeStackMap_representableFlat T.X.hom
  have hmul : IsTwoCartesian a.mulWhisker
      ((tripFst M.toBase).vcomp (gSqFst (G := T.X)))
      ((actFst M.toBase).vcomp (groupToBase (G := T.X))) (groupToBase (G := T.X)) :=
    actionMulWhisker_isTwoCartesian a
  have hface : IsTwoCartesian a.faceDrop
      ((tripFst M.toBase).vcomp (gSqFst (G := T.X)))
      ((actFst M.toBase).vcomp (groupToBase (G := T.X))) (groupToBase (G := T.X)) :=
    actionFaceDrop_isTwoCartesian a
  have hact : IsTwoCartesian (a.assoc.vcomp a.actWhisker)
      ((tripFst M.toBase).vcomp (gSqSnd (G := T.X)))
      ((actFst M.toBase).vcomp (groupToBase (G := T.X))) (groupToBase (G := T.X)) := by
    have h := isTwoCartesian_vcomp_fiberwiseEquiv (actionAssoc_isFiberwiseEquiv a)
      (actionActWhisker_isTwoCartesian a)
    have hsnd : a.assoc.vcomp
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (groupToBase (G := T.X))
          (Stack.groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).toBase).vcomp
            (actFst M.toBase)) =
        (tripFst M.toBase).vcomp (gSqSnd (G := T.X)) :=
      (strongTrans_vcomp_assoc a.assoc _ _).symm.trans a.assoc_snd_fst
    rwa [hsnd] at h
  exact ⟨isRepresentableWith_fst_of_isTwoCartesian hmul hFlat,
    isRepresentableWith_fst_of_isTwoCartesian hface hFlat,
    isRepresentableWith_fst_of_isTwoCartesian hact hFlat⟩

end HodgeAtoms
