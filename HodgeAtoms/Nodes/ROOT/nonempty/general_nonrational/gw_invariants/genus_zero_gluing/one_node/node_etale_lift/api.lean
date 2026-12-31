module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift.api
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {A B C D : StackInGroupoids.{0}}
  {p : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {q : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {a : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
  {b : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
  {c : a ≫ p ≅ b ≫ q}

/-- Representability of a cone map is unchanged on passing from the canonical
two-fibre product to an apex carrying the same Cartesian square. -/
theorem nodeEtaleLift {Q : StackInGroupoids.{0}} {P : BaseHomProperty.{0}}
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p q a b c)
    (v : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
    {g : Q.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {k : Q.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {θ : g ≫ p ≅ k ≫ q}
    (α : v ≫ a ≅ g) (β : v ≫ b ≅ k)
    (hc : ∀ V x, (p.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt θ.hom V x =
      cellAt c.hom V ((v.app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map (cellAt β.hom V x))
    (he : IsRepresentableWith P (twoFibreProductLift.{0,1} p q g k θ)) :
    IsRepresentableWith P v := by
  let L := twoFibreProductLift.{0,1} p q a b c
  let i := twoFibreProductLift_fstIso.{0,1} p q a b c
  let j := twoFibreProductLift_sndIso.{0,1} p q a b c
  let α' := α_ v L (TauCeti.Stack.twoFiberProduct.fst.{1,0} p q) ≪≫
    Bicategory.whiskerLeftIso v i ≪≫ α
  let β' := α_ v L (TauCeti.Stack.twoFiberProduct.snd.{1,0} p q) ≪≫
    Bicategory.whiskerLeftIso v j ≪≫ β
  refine isRepresentableWith_of_postcomp_fiberwiseEquiv (X := Q) (Y := A)
    (Z := twoFibreProductStack p q) v L (nodeLiftEquiv h) ?_
  suffices Nonempty (v ≫ L ≅ twoFibreProductLift.{0,1} p q g k θ) by
    exact isRepresentableWith_of_iso this.some.symm he
  apply nodeLiftIso (A := Q) (v ≫ L) α' β'
  intro V x
  change (p.app V).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ cellAt α.hom V x) ≫ cellAt θ.hom V x =
    cellAt c.hom V ((v.app V).toFunctor.obj x) ≫
      (q.app V).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ cellAt β.hom V x)
  simp only [Category.id_comp]
  exact hc V x

end HodgeAtoms.Stack
