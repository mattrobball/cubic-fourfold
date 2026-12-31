module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A full subcategory containing the étale charts given by affine
schemes is cover-dense, even without closure under isomorphisms. -/
theorem coverDense_affine_scheme_charts {X : SchPseudofunctor.{u}}
    (P : ObjectProperty (AlgebraicSpaceEtaleObject X))
    (h : ∀ (A : Scheme.{u}) [IsAffine A] (v : (schemeStack A).toSchPseudofunctor ⟶ X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
      P ⟨AlgSpace.ofScheme.obj A, v, hv⟩) :
    P.ι.IsCoverDense (etaleTopology X) := by
  constructor
  intro W
  refine (etaleTopology X).superset_covering ?_ (affineEtale_coversByProperty X W)
  rintro Z f ⟨V, a, b, hV, rfl⟩
  obtain ⟨A, hA, ⟨e⟩⟩ := (isAffineEtaleObject_iff V).1 hV
  let v : (schemeStack A).toSchPseudofunctor ⟶ X :=
    (ofPresheafHom e.inv.hom).vcomp V.v
  have hv : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale (ofPresheafHom e.inv.hom) V.v
      ((isEtaleSpaceHom_iff e.inv).1 (iso_isEtaleSpaceHom e.symm)) V.isEtale
  let U : AlgebraicSpaceEtaleObject X := ⟨AlgSpace.ofScheme.obj A, v, hv⟩
  let m : U ⟶ V := (⟨e.inv, Iso.refl _⟩ : EtaleSiteHom U V)
  haveI : IsIso (EtaleSiteHom.φ m) := inferInstanceAs (IsIso e.inv)
  haveI : IsIso m := etaleSiteHom_isIso_of_underlying_isIso m
  exact ⟨⟨⟨U, h A v hv⟩, a ≫ inv m, m ≫ b, by
    rw [Category.assoc, IsIso.inv_hom_id_assoc]⟩⟩

end HodgeAtoms.Stack
