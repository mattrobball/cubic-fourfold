module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_kernel_cokernel

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe u v w

set_option linter.style.haveILetI false

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [Abelian (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- An isomorphism of arrows of abelian sheaves induces an additive equivalence on the chosen
additive quotient pushforwards along its inverse. -/
theorem additiveQuotientPushforward_isEquivalence_of_arrowIso
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (eIso : d ≅ e) :
    PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J eIso.inv) := by
  haveI : IsIso eIso.inv := eIso.isIso_inv
  haveI hL : IsIso eIso.inv.left := Arrow.isIso_left eIso.inv
  haveI hR : IsIso eIso.inv.right := Arrow.isIso_right eIso.inv
  have hker : IsIso (Limits.kernel.map e.hom d.hom
      eIso.inv.left eIso.inv.right eIso.inv.w.symm) := by
    let p : e.left ≅ d.left := asIso eIso.inv.left
    let q : e.right ≅ d.right := asIso eIso.inv.right
    haveI : IsIso (CategoryTheory.Limits.kernel.mapIso e.hom d.hom p q
      eIso.inv.w.symm).hom := inferInstance
    simpa only [CategoryTheory.Limits.kernel.mapIso_hom, p, q, asIso_hom] using this
  have hcoker : IsIso (Limits.cokernel.map e.hom d.hom
      eIso.inv.left eIso.inv.right eIso.inv.w) := by
    let p : e.left ≅ d.left := asIso eIso.inv.left
    let q : e.right ≅ d.right := asIso eIso.inv.right
    haveI : IsIso (CategoryTheory.Limits.cokernel.mapIso e.hom d.hom p q
      eIso.inv.w.symm).hom := inferInstance
    simpa only [CategoryTheory.Limits.cokernel.mapIso_hom, p, q, asIso_hom] using this
  exact additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso_chosen J
    eIso.inv hker hcoker

end HodgeAtoms.Stack
