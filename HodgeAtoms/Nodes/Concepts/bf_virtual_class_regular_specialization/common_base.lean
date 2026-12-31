module
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_difference
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pair_dimension
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.AffineFamilies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_commonBase {S : Scheme.{0}} {Y' Y B : StackOver S}
    (i : StackOver.Hom Y' Y) (t : StackOver.Hom B Y)
    (hj : IsClosedImmersion (StackOver.twoFibreProductFst t i).left)
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B.X}
    (C : RelativeConeEmbeddingChart p) [IsAffine C.P] {H : Scheme.{0}} (h : H ⟶ C.P) :
    ∃ M : Ideal Γ(H, ⊤), ∀ (W : RelativeConeEmbeddingChart p) [IsAffine W.P]
      (a : RelativeConeAmbientComparisonData W C)
      {T U : Scheme.{0}} [IsAffine T] (k : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion k]
      {v : StackInGroupoids.Hom (schemeStack T) Y.X}
      {j : StackInGroupoids.Hom (schemeStack U) Y'.X}
      (_ : IsTwoCartesian j (schemeStackMap k) i.left v)
      (r : W.P ⟶ T) (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp v) (W.toTarget.vcomp t.left)),
      ((k.ker.ideal ⟨⊤,isAffineOpen_top T⟩).map r.appTop.hom).map (h ≫ a.ambientMap).appTop.hom = M := by
  obtain ⟨Z,l,u,hl,hu⟩ := exists_scheme_closed_chart _ hj C.toTarget
  refine ⟨(l.ker.ideal ⟨⊤,isAffineOpen_top C.P⟩).map h.appTop.hom,?_⟩
  intro W _ a T U _ k _ v j hk r er
  have pb := isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian t.left i.left)
  let m {A D : Scheme.{0}} (f : A ⟶ D) :
      (schemeStack A).toSchPseudofunctor ⟶ (schemeStack D).toSchPseudofunctor := schemeStackMap f
  let E : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (C.toTarget.vcomp t.left) ((schemeStackMap (a.ambientMap ≫ r)).vcomp v) :=
    whiskerRightIso (B := SchPseudofunctor.{0}) a.overTarget.symm t.left ≪≫ (α_ (m a.ambientMap) W.toTarget t.left) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) (m a.ambientMap) er.symm ≪≫ (α_ (m a.ambientMap) (m r) v).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{0}) (coneSchemeMapComp a.ambientMap r).symm v
  have e := centreIdeal pb hk hu (a.ambientMap ≫ r) E
  rw [e,Stacks.Hilbert.comap_ideal_top,Ideal.map_map,Ideal.map_map]
  rfl
end HodgeAtoms.Stack
