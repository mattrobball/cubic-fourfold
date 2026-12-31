module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_disjoint_assemble.finite_disjoint_union

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Assembly step: from a finite affine cover with presentations one can build a single affine
cover with a presentation, via the finite disjoint union. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_disjoint_assemble"]
theorem affineEtaleQcohDisjointAssemble (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (n : ℕ) (W' : Fin n → Over U) (j' : ∀ k, W' k ⟶ Over.mk (𝟙 U))
    (hcov : Sieve.ofArrows W' j' ∈ ((etaleTopology X).over U) (Over.mk (𝟙 U)))
    (haff : ∀ k, IsAffineEtaleObject (W' k).left)
    (hpres : ∀ k, Nonempty (F.over (W' k)).Presentation) :
    ∃ V : Over U, IsAffineEtaleObject V.left ∧
      Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
        ((etaleTopology X).over U) (Over.mk (𝟙 U)) ∧
      Nonempty (F.over V).Presentation := by
  obtain ⟨V, ι, hVaff, hVcov, hmono, hdisj⟩ :=
    affineEtale_finiteDisjointUnion X U A e n W' haff
  -- Assembly.
  refine ⟨V, hVaff, ?_, nonempty_presentation_over_of_disjointCover F ι hVcov hmono hdisj hpres⟩
  refine ((etaleTopology X).over U).superset_covering ?_ hcov
  rintro Y f ⟨Z, h, g, hg, rfl⟩
  obtain ⟨k⟩ := hg
  exact ⟨V, h ≫ ι k, _, Presieve.singleton_self _, Over.mkIdTerminal.hom_ext _ _⟩

end HodgeAtoms.Stack
