module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Cancellation for etale morphisms of algebraic spaces: if `b` is etale and the
composite `a` followed by `b` is etale, then `a` is etale. -/
theorem isEtaleSpaceHom_of_comp {A B C : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (hb : IsEtaleSpaceHom b) (hab : IsEtaleSpaceHom (a ≫ b)) : IsEtaleSpaceHom a := by
  rw [isEtaleSpaceHom_iff] at hb hab
  exact isEtaleSpaceHom_of_stackMaps_repEtale (W := (ofAlgSpace C).toSchPseudofunctor) _ _ _
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u+1} a.hom b.hom) hab hb

end HodgeAtoms.Stack
