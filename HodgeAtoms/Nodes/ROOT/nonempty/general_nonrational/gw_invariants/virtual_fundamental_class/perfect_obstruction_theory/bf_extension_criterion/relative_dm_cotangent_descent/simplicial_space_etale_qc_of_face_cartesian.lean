module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_slice_counit_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_degree_restr_slice_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_space_etale_qc_of_cartesian_degreewise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

/-- A module on the total small etale site of a semisimplicial algebraic space is
quasi-coherent if it is quasi-coherent in every degree and cartesian along every face. -/
@[blueprint "simplicial_space_etale_qc_of_face_cartesian"]
theorem simplicialSpaceEtale_isQuasicoherent_of_faceCartesian
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (hrestr : ∀ n : SemiSimplexCategoryᵒᵖ,
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj N).IsQuasicoherent)
    (hcart : ∀ (k n : SemiSimplexCategoryᵒᵖ) (φ : k ⟶ n), simplicialFaceCartesian φ N) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) N := by
  have hdeg : ∀ (n : SemiSimplexCategoryᵒᵖ)
      (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (N.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent := by
    intro n V
    refine simplicialDegreeRestrSlice_isQuasicoherent N n V (hrestr n) ?_
    have : (SimplicialSpaceEtaleSite.degreeInclusion D n).IsContinuous
        (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.topology D) :=
      ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
        (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
    have hc := Stacks.CategoryTheory.Functor.isContinuous_overPost
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D)
      (SimplicialSpaceEtaleSite.degreeInclusion D n) V
    obtain ⟨p, adj, hcomponent⟩ := simplicialSlice_counit_component D n V hc
    refine ⟨hc, p, adj, ?_⟩
    apply Stacks.SheafOfModules.isIso_of_isIso_val_app
    intro T
    exact hcomponent N T.unop ((simplicialFaceCartesian_iff _ N).1 (hcart _ _ _))
  exact simplicialSpaceEtale_isQuasicoherent_of_cartesian_and_degreewise (D := D) N hdeg
    (fun _ n _ _ => ⟨identityChart (D.obj n), hdeg n _⟩)

end HodgeAtoms.Stack
