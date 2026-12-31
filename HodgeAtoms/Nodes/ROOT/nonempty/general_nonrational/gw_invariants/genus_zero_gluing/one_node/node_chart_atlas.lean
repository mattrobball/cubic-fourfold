module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A scheme representing a curve after an étale cover of the test scheme gives an étale
surjective chart of the original fibre product, with the same map to the curve stack. -/
theorem nodeChartAtlas {D C : StackInGroupoids.{0}} {T U V : Scheme.{0}}
    (π : StackInGroupoids.Hom C D) (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) [Etale u] [Surjective u] (p : V ⟶ U)
    (c : StackInGroupoids.Hom (schemeStack V) C)
    (h : IsTwoCartesian c (schemeStackMap p) π ((schemeStackMap u).vcomp d)) :
    ∃ v : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack π d),
      IsRepresentableWith (HoldsViaSome @Etale) v ∧
      IsRepresentableWith (HoldsViaSome @Surjective) v ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := C.toSchPseudofunctor))
        (v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} π d)) c) := by
  obtain ⟨v,hv,e⟩ := exists_isTwoCartesian_of_paste
    (stackTwoFibreProductCartesianCell_isTwoCartesian π d)
    (t := schemeStackMap u) (Iso.refl _) h
  exact ⟨v, isRepresentableWith_fst_of_isTwoCartesian hv
    (schemeMap_isRepresentableWith u (inferInstance : Etale u)),
    isRepresentableWith_fst_of_isTwoCartesian hv
      (schemeMap_isRepresentableWith u (inferInstance : Surjective u)), e⟩

end HodgeAtoms.Stack
