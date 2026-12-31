module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_tower
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cell

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- The embedding of the product chart admits a factorization cell with both projections prescribed. -/
theorem bigJFixed_chart_comparison {S : Scheme.{0}} {W X Y A B D : StackOver S}
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (f : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ k.left ≫ v.left)
    (C : RelativeConeEmbeddingChart p.left) (H : RelativeConeEmbeddingChart q.left)
    {U P : Scheme.{0}} (i : U ⟶ P) (l : U ⟶ C.U) (r : U ⟶ H.U)
    (g : P ⟶ C.P) (h : P ⟶ H.P)
    (m : St (schemeStack U) ⟶ St W.X) (n : St (schemeStack P) ⟶ St D.X)
    (wl : i ≫ g = l ≫ C.i) (wr : i ≫ h = r ≫ H.i)
    (sl : m ≫ x.left ≅ schemeStackMap l ≫ C.toSource)
    (sr : m ≫ y.left ≅ schemeStackMap r ≫ H.toSource)
    (tl : n ≫ u.left ≅ schemeStackMap g ≫ C.toTarget)
    (tr : n ≫ v.left ≅ schemeStackMap h ≫ H.toTarget) :
    ∃ c : (schemeStackMap i ≫ n : St (schemeStack U) ⟶ St D.X) ≅ m ≫ k.left,
      Bicategory.whiskerRightIso c (u.left : St D.X ⟶ St A.X) =
        @bigJFixed_chart_projection S W X A D x u p k e C U P i l g wl m n sl tl ∧
      Bicategory.whiskerRightIso c (v.left : St D.X ⟶ St B.X) =
        @bigJFixed_chart_projection S W Y B D y v q k f H U P i r h wr m n sr tr := by
  exact @bigJFixed_chart_cell S U D.X A.X B.X u.left v.left A.toBase B.toBase uv
    (schemeStackMap i ≫ n) (m ≫ k.left)
    (@bigJFixed_chart_projection S W X A D x u p k e C U P i l g wl m n sl tl)
    (@bigJFixed_chart_projection S W Y B D y v q k f H U P i r h wr m n sr tr)

end HodgeAtoms
