module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The identity chart of an algebraic space `A` in its small étale site: the algebraic
space `A` itself with the identity morphism to the stack of `A`. -/
@[blueprint "etale_identity_chart"]
def identityChart (A : AlgSpace.{u}) :
    AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor :=
  let φ : A ⟶ A := 𝟙 A
  ⟨A, CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom,
    (isEtaleSpaceHom_iff φ).mp (iso_isEtaleSpaceHom (Iso.refl A))⟩

/-- Sections of a sheaf of modules on the small étale site of an algebraic space `A` over
the identity chart of `A`. This is a pure renaming of the sections type at the identity
chart, transparent so that chart-section types unify with section types. -/
@[blueprint "etale_chart_sections"]
abbrev chartSections {A : AlgSpace.{u}}
    (F : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor))) :
    Type (u + 1) :=
  ↥(F.val.obj (op (identityChart A)))

end HodgeAtoms.Stack
