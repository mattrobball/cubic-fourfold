module
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws

public section
open CategoryTheory Opposite Limits
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
universe u v w

set_option backward.isDefEq.respectTransparency false in
theorem additiveQuotientPushforward_comp_id_iso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (i : d ≅ e) :
    Nonempty ((additiveQuotientPushforward J i.inv).toStrongTrans ≫
      (additiveQuotientPushforward J i.hom).toStrongTrans ≅ 𝟙 (abelianQuotientStack J e.left e.right e.hom)) := by
  obtain ⟨push_id, push_comp⟩ := quotientPicardPushforward_functorLaws J
    (additiveQuotientPushforward J) (additiveQuotientPushforward_spec J)
  have h := (push_comp i.inv i.hom).symm
  rw [i.inv_hom_id] at h
  obtain ⟨ε, hε, -⟩ := h.trans (push_id e)
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun c => @asIso _ _ _ _ (ε.app c) (hε c))
    (fun f => ε.naturality f)⟩

end HodgeAtoms.Stack.CotangentLocal
