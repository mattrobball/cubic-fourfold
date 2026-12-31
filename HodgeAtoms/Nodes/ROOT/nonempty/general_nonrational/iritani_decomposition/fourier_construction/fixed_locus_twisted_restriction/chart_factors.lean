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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Products preserve a representable property stable under composition by factoring the product map into two base changes. -/
theorem bigJFixed_chart_factors {S : Scheme.{0}} {X Y P : StackOver S}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    {U V W : StackOver S}
    (f : StackOver.Hom U X) (g : StackOver.Hom V Y) (l : StackOver.Hom W U)
    (r : StackOver.Hom W V) (sq : IsTwoCartesian l.left r.left U.toBase V.toBase)
    (m : StackOver.Hom W P)
    (e : (m.left ≫ x.left : St W.X ⟶ St X.X) ≅ l.left ≫ f.left)
    (h : (m.left ≫ y.left : St W.X ⟶ St Y.X) ≅ r.left ≫ g.left)
    (F : BaseHomProperty.{0})
    (comp : ∀ {A B C : SchPseudofunctor.{0}} (u : A.StrongTrans B) (v : B.StrongTrans C),
      IsRepresentableWith F u → IsRepresentableWith F v → IsRepresentableWith F (u.vcomp v))
    (u : IsRepresentableWith F f.left) (v : IsRepresentableWith F g.left) :
    IsRepresentableWith F m.left := by
  let Q := StackOver.twoFibreProduct f x
  let vf := StackOver.twoFibreProductFst f x
  let p := StackOver.twoFibreProductSnd f x
  let z : StackOver.Hom Q Y := show Q.toOver ⟶ Y.toOver from p ≫ y
  have cp : IsTwoCartesian vf.left p.left f.left x.left :=
    isTwoCartesian_swap (isTwoCartesian_snd_fst f.left x.left)
  have vz : IsTwoCartesian vf.left z.left U.toBase Y.toBase :=
    isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap xy)
      (isTwoCartesian_swap cp) rfl f.w.symm)
  obtain ⟨q, ev, em⟩ := StackOver.twoFibreProductLiftWithCells f x l m e.symm
  have outer : IsTwoCartesian (q.left.vcomp vf.left) r.left U.toBase V.toBase :=
    isTwoCartesian_of_iso_top_bot ev.symm (Iso.refl _) sq
  have cq : IsTwoCartesian r.left q.left g.left z.left := by
    apply isTwoCartesian_swap
    refine isTwoCartesian_paste_cancel_scheme S rfl g.w.symm vz outer ?_
    exact (Bicategory.associator (B := SchPseudofunctor.{0}) q.left p.left y.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) em y.left ≪≫ h
  have hp : IsRepresentableWith F p.left :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap cp) u
  have hq : IsRepresentableWith F q.left :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap cq) v
  exact isRepresentableWith_of_iso em (comp q.left p.left hq hp)

end HodgeAtoms
