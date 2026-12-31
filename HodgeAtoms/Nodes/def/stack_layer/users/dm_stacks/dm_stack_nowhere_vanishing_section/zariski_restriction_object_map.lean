module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Open restriction preserves a representable étale morphism to a pseudofunctor on schemes:
for `u : h_U ⟶ Y` representable étale and an open `W ⊆ U`, the composite `h_W ⟶ h_U ⟶ Y` is
representable étale. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.open_etale"]
theorem openRestriction_isEtale (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (W : U.Opens) :
    IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).vcomp u) :=
  compositionRepresentableEtale _ u
    ((isEtaleSpaceHom_iff _).1 ((schemeYoneda_morphism_isEtale_iff U _ W.ι).1 inferInstance)) hu


/-- The object `(W, h_W ⟶ h_U ⟶ Y)` of the small étale site `Y_et` attached to an open
`W ⊆ U`, for a representable étale `u : h_U ⟶ Y`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map"]
def zariskiRestrictionObj (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) :
    U.Opens → AlgebraicSpaceEtaleObject Y :=
  fun W =>
    { V := AlgSpace.ofScheme.obj ((U.restrictFunctor ⋙ Over.forget U).obj W)
      v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).vcomp u
      isEtale := openRestriction_isEtale Y U u hu W }


end HodgeAtoms.Stack
