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

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- The unit law transfers to a subobject via any monomorphism intertwining the linearizations. -/
theorem twoTermUnitLaw_of_mono
    {M N : DifferentialStackModules X} (ι : N ⟶ M) [Mono ι]
    (linM : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj M ≅
      (dmModulePullback a.smul hX hG).obj M)
    (hunitM : twoTermUnitLaw S G hX a hG linM)
    (linN : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj N ≅
      (dmModulePullback a.smul hX hG).obj N)
    (hcomm : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).map ι ≫ linM.hom =
      linN.hom ≫ (dmModulePullback a.smul hX hG).map ι) :
    twoTermUnitLaw S G hX a hG linN := by
  let pr : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  have h : CommSq ((dmModulePullback pr hX hG).map ι) linN.hom linM.hom
      ((dmModulePullback a.smul hX hG).map ι) := ⟨hcomm⟩
  haveI : Mono ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).map ι) := by
    have hcomp : Mono ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).map ι ≫
        (dmModulePullbackId hX).hom.app M) := by
      rw [(dmModulePullbackId hX).hom.naturality, Functor.id_map]
      infer_instance
    exact CategoryTheory.mono_of_mono _ ((dmModulePullbackId hX).hom.app M)
  refine twoTermUnitLaw_of_pullbackHom_heq_id hX a hG linN ?_
  exact unitLawAlongMono (fun k : StackInGroupoids.Hom X X => dmModulePullback k hX hX) ι
    a.unitMap_snd.symm a.one_smul
    (dmModulePullbackHom_naturality a.unitMap hX hG hX ι linN.hom linM.hom h)
    (twoTermUnitLaw_pullbackHom hX a hG linM hunitM)

/-- The unit law transfers to a quotient via any epimorphism intertwining the linearizations. -/
theorem twoTermUnitLaw_of_epi
    {M Q : DifferentialStackModules X} (π : M ⟶ Q) [Epi π]
    (linM : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj M ≅
      (dmModulePullback a.smul hX hG).obj M)
    (hunitM : twoTermUnitLaw S G hX a hG linM)
    (linQ : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj Q ≅
      (dmModulePullback a.smul hX hG).obj Q)
    (hcomm : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).map π ≫ linQ.hom =
      linM.hom ≫ (dmModulePullback a.smul hX hG).map π) :
    twoTermUnitLaw S G hX a hG linQ := by
  let pr : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  have h : CommSq ((dmModulePullback pr hX hG).map π) linM.hom linQ.hom
      ((dmModulePullback a.smul hX hG).map π) := ⟨hcomm⟩
  haveI : (dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (dmModulePullbackAdj _ hX hX)
  refine twoTermUnitLaw_of_pullbackHom_heq_id hX a hG linQ ?_
  exact unitLawAlongEpi π (fun k : StackInGroupoids.Hom X X => dmModulePullback k hX hX)
    a.unitMap_snd.symm a.one_smul
    (dmModulePullbackHom_naturality a.unitMap hX hG hX π linM.hom linQ.hom h)
    (twoTermUnitLaw_pullbackHom hX a hG linM hunitM)


end HodgeAtoms
