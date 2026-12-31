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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_arrows

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Two relative embedding charts admit a product embedding chart with both pairs of projection cells. -/
theorem bigJFixed_chart_embedding {S : Scheme.{0}} {W X Y A B D : StackOver S}
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B)
    (C : RelativeConeEmbeddingChart p.left) (H : RelativeConeEmbeddingChart q.left) :
    ∃ (a : C.P ⟶ S) (b : H.P ⟶ S), C.toTarget.vcomp A.toBase = schemeStackMap a ∧
      H.toTarget.vcomp B.toBase = schemeStackMap b ∧
      ∃ (U P : Scheme.{0}) (i : U ⟶ P) (l : U ⟶ C.U) (r : U ⟶ H.U)
        (g : P ⟶ C.P) (h : P ⟶ H.P)
        (m : St (schemeStack U) ⟶ St W.X) (n : St (schemeStack P) ⟶ St D.X),
        IsPullback l r (C.i ≫ a) (H.i ≫ b) ∧ IsPullback g h a b ∧ IsClosedImmersion i ∧
        IsRepresentableWith (HoldsViaSome @Etale) m ∧
        IsRepresentableWith (HoldsViaSome @Smooth) n ∧
        i ≫ g = l ≫ C.i ∧ i ≫ h = r ≫ H.i ∧
        Nonempty (m ≫ x.left ≅ schemeStackMap l ≫ C.toSource) ∧
        Nonempty (m ≫ y.left ≅ schemeStackMap r ≫ H.toSource) ∧
        Nonempty (n ≫ u.left ≅ schemeStackMap g ≫ C.toTarget) ∧
        Nonempty (n ≫ v.left ≅ schemeStackMap h ≫ H.toTarget) := by
  obtain ⟨a, ha, ia⟩ := @bigJFixed_chart_bases S X A p C
  obtain ⟨b, hb, ib⟩ := @bigJFixed_chart_bases S Y B q H
  obtain ⟨i, hi, wl, wr⟩ := bigJFixed_chart_closed C.i H.i C.isClosedImmersion H.isClosedImmersion a b
  let l := pullback.fst (C.i ≫ a) (H.i ≫ b)
  let r := pullback.snd (C.i ≫ a) (H.i ≫ b)
  let g := pullback.fst a b
  let h := pullback.snd a b
  obtain ⟨m, _, ⟨sl⟩, ⟨sr⟩, hm⟩ := @bigJFixed_chart_arrows S X Y W x y xy _ _ _ (C.i ≫ a) (H.i ≫ b) l r
    (IsPullback.of_hasPullback _ _) C.toSource H.toSource ia ib (HoldsViaSome @Etale)
    @compositionRepresentableEtale C.etale H.etale
  obtain ⟨n, _, ⟨tl⟩, ⟨tr⟩, hn⟩ := @bigJFixed_chart_arrows S A B D u v uv _ _ _ a b g h
    (IsPullback.of_hasPullback _ _) C.toTarget H.toTarget ha hb (HoldsViaSome @Smooth)
    @compositionRepresentableSmooth C.smooth H.smooth
  exact ⟨a,b,ha,hb,_,_,i,l,r,g,h,m,n,IsPullback.of_hasPullback _ _,IsPullback.of_hasPullback _ _,
    hi,hm,hn,wl,wr,⟨sl⟩,⟨sr⟩,⟨tl⟩,⟨tr⟩⟩

end HodgeAtoms
