module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem stackActionMixedQuotientMapAlong_isFiberwiseEquiv {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) [∀ j, (f.app j).toFunctor.IsEquivalence] :
    (stackActionMixedQuotientMapAlong G X A c Y D f).left.IsFiberwiseEquiv := by
  refine isFiberwiseEquiv_of_isTwoCartesian_bottom
    (stackActionMixedQuotientMapAlong_isTwoCartesian G X A c Y D f) ?_
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence f
  obtain ⟨a⟩ := stackActionQuotientMap_comp G X Y X A D A f g
  obtain ⟨b⟩ := stackActionQuotientMap_congr G X X A A _ _ e
  obtain ⟨d⟩ := stackActionQuotientMap_id_iso G X A
  obtain ⟨a'⟩ := stackActionQuotientMap_comp G Y X Y D A D g f
  obtain ⟨b'⟩ := stackActionQuotientMap_congr G Y Y D D _ _ e'
  obtain ⟨d'⟩ := stackActionQuotientMap_id_iso G Y D
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro V
  have h := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (a ≪≫ b ≪≫ d) ⟨Opposite.op V⟩)
  have h' := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (a' ≪≫ b' ≪≫ d') ⟨Opposite.op V⟩)
  exact Functor.IsEquivalence.mk'
    (((stackActionQuotientMap G Y X D A g).left.app ⟨Opposite.op V⟩).toFunctor) h.symm h'

end HodgeAtoms.Stack
