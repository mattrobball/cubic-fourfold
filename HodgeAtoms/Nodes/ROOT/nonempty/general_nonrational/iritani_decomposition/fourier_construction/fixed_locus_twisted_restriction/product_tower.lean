module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_exterior
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Complete a map of products to the two successive Cartesian squares. -/
theorem bigJFixed_product_tower {K : Type} [Field K]
    {X Y P V W U : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hV : IsSeparatedDMFiniteType V)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (f : StackOver.Hom V X) (g : StackOver.Hom W Y) (m : StackOver.Hom U P)
    (v' : StackOver.Hom U V) (w : StackOver.Hom U W)
    (vw : IsTwoCartesian v'.left w.left V.toBase W.toBase)
    (a : (v'.left ≫ f.left : U.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ m.left ≫ x.left)
    (b : (w.left ≫ g.left : U.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ m.left ≫ y.left) :
    ∃ (Q : StackOver (Spec (CommRingCat.of K)))
      (_hQ : IsSeparatedDMFiniteType Q) (v₁ : StackOver.Hom Q V) (z : StackOver.Hom Q Y)
      (_vz : IsTwoCartesian v₁.left z.left V.toBase Y.toBase)
      (p : StackOver.Hom Q P) (q : StackOver.Hom U Q)
      (_cp : IsTwoCartesian v₁.left p.left f.left x.left)
      (_cq : IsTwoCartesian w.left q.left g.left z.left)
      (_ez : (p.left ≫ y.left : Q.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ z.left)
      (_ev : (q.left ≫ v₁.left : U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor) ≅ v'.left)
      , Nonempty ((q.left ≫ p.left : U.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ m.left)
      := by
  let Q := StackOver.twoFibreProduct f x
  let v := StackOver.twoFibreProductFst f x
  let p := StackOver.twoFibreProductSnd f x
  let z : StackOver.Hom Q Y := show Q.toOver ⟶ Y.toOver from p ≫ y
  have cp : IsTwoCartesian v.left p.left f.left x.left :=
    isTwoCartesian_swap (isTwoCartesian_snd_fst f.left x.left)
  have vz : IsTwoCartesian v.left z.left V.toBase Y.toBase :=
    isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap xy)
      (isTwoCartesian_swap cp) rfl f.w.symm)
  obtain ⟨q, ev, em⟩ := StackOver.twoFibreProductLiftWithCells f x v' m a
  refine ⟨Q, twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hX hP hV x f,
    v, z, vz, p, q, cp, ?_, Iso.refl _, ev, ⟨em⟩⟩
  have outer : IsTwoCartesian (q.left.vcomp v.left) w.left V.toBase W.toBase :=
    isTwoCartesian_of_iso_top_bot ev.symm (Iso.refl _) vw
  apply isTwoCartesian_swap
  refine isTwoCartesian_paste_cancel_scheme (Spec (CommRingCat.of K))
    rfl g.w.symm vz outer ?_
  exact (Bicategory.associator (B := SchPseudofunctor.{0}) q.left p.left y.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) em y.left ≪≫ b.symm

end HodgeAtoms
