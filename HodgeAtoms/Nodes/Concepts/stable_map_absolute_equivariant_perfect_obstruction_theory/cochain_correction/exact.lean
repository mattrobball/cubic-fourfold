module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude


import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_equalizer
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback


public noncomputable section
open CategoryTheory Pretriangulated Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Module pullback along any morphism of Deligne–Mumford stacks preserves finite colimits
and hence epimorphisms. -/
theorem dmModulePullback_preservesFiniteColimits
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    PreservesFiniteColimits (dmModulePullback g hZ hY) := by
  rw [dmModulePullback_def]
  exact Sheaf.modulePullback_preservesFiniteColimits
    (structureSheafCommRing Z.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hZ hY)

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)


variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- For a flat group scheme action, module pullback along the projection, the action,
and the triple-product projection to `X` all preserve finite limits and finite colimits. -/
theorem actionPullback_exact
    (hT : IsDeligneMumford (tripDom (G := G) toBase)) :
    (PreservesFiniteLimits (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG) ∧
      PreservesFiniteColimits (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG)) ∧
    (PreservesFiniteLimits (dmModulePullback a.smul hX hG) ∧
      PreservesFiniteColimits (dmModulePullback a.smul hX hG)) ∧
    (PreservesFiniteLimits (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp a.faceDrop
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)) hX hT) ∧
      PreservesFiniteColimits (dmModulePullback
        (Pseudofunctor.StrongTrans.vcomp a.faceDrop
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)) hX hT)) := by
  have hg : IsRepresentableWith (HoldsViaSome @Flat) (groupToBase (G := G)) :=
    schemeStackMap_representableFlat G.hom
  refine ⟨?_, ?_, ?_⟩
  · rw [dmModulePullback_def]
    have he := isRepresentableWith_fst_of_isTwoCartesian
      (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := toBase)) hg
    exact representableFlat_modulePullback_exact _ hX hG he
  · rw [dmModulePullback_def]
    have he := isRepresentableWith_fst_of_isTwoCartesian
      (isTwoCartesian_groupSchemeAction a) hg
    exact representableFlat_modulePullback_exact _ hX hG he
  · rw [dmModulePullback_def]
    have hsq : IsRepresentableWith (HoldsViaSome @Flat) (gSqToS (S := S) (G := G)) :=
      gSqToS_flat (S := S) (G := G) inferInstance
    have hcart := isTwoCartesian_snd_fst (gSqToS (S := S) (G := G)) toBase
    have he : IsRepresentableWith (HoldsViaSome @Flat)
        (Pseudofunctor.StrongTrans.vcomp a.faceDrop
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)) := by
      rw [a.faceDrop_snd]
      exact isRepresentableWith_fst_of_isTwoCartesian hcart hsq
    exact representableFlat_modulePullback_exact _ hX hT he



/-- Heterogeneous equality of morphisms is equality after conjugation by the
identity morphisms taken along object equalities. -/
theorem heq_iff_comp_eqToHom {C : Type*} [CategoryTheory.Category C]
    {X1 Y1 X2 Y2 : C} (e1 : X1 = X2) (e2 : Y1 = Y2) (x : X1 ⟶ Y1) (y : X2 ⟶ Y2) :
    HEq x y ↔ x ≫ eqToHom e2 = eqToHom e1 ≫ y := by
  subst e1; subst e2
  simp only [eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  exact ⟨eq_of_heq, heq_of_eq⟩

/-- Pullback of a morphism commutes with the identity morphism along an equality
of stack morphisms, for the induced maps on objects. -/
theorem dmModulePullback_eqToHom_map {T : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    {k1 k2 : StackInGroupoids.Hom T X} (h : k1 = k2)
    {A B : DifferentialStackModules X} (f : A ⟶ B) :
    (dmModulePullback k1 hX hT).map f ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj B) h) =
      eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj A) h) ≫
        (dmModulePullback k2 hX hT).map f := by
  subst h
  simp


/-- Heterogeneous equality of morphisms between pullbacks is equality after
conjugation by congr isomorphisms. -/
theorem heq_iff_dmModulePullbackCongr_comp {T : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T)
    {k1 k2 l1 l2 : StackInGroupoids.Hom T X} (e1 : k1 = k2) (e2 : l1 = l2)
    {A B : DifferentialStackModules X}
    (x : (dmModulePullback k1 hX hT).obj A ⟶ (dmModulePullback l1 hX hT).obj B)
    (y : (dmModulePullback k2 hX hT).obj A ⟶ (dmModulePullback l2 hX hT).obj B) :
    HEq x y ↔ x ≫ (dmModulePullbackCongr hX hT e2).hom.app B =
      (dmModulePullbackCongr hX hT e1).hom.app A ≫ y := by
  subst e1; subst e2
  simp only [dmModulePullbackCongr_hom_app]
  exact heq_iff_comp_eqToHom _ _ _ _

end HodgeAtoms
