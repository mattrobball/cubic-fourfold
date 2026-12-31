module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap


import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_atlas
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.deformation_rigid
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.deformation_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- Between deformations with scheme presentations, two maps preserving the
parameter and inducing isomorphic maps to the ambient stack are isomorphic. -/
theorem bivariantDeformationMapIso {F Z F₁ Z₁ : StackOver S₀}
    {w : StackOver.Hom F Z} {w₁ : StackOver.Hom F₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    {X Y : Over S₀} (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv)
    (d : StackOver.Hom (schemeOverStack Y) Z₁) (hd : d.left.IsFiberwiseEquiv)
    (m n : StackOver.Hom D₁.total D.total)
    (hm : m.left.vcomp D.parameter = D₁.parameter)
    (hn : n.left.vcomp D.parameter = D₁.parameter)
    (hp : Cell(D₁.total,Z;m.left.vcomp D.projection.left,n.left.vcomp D.projection.left)) :
    Cell(D₁.total,D.total;m.left,n.left) := by
  obtain ⟨U, i, _, _, _, α, ha, sa, ta⟩ := bivariantDeformationChart D X e he
  obtain ⟨V, j, _, _, _, β, hb, _, tb⟩ := bivariantDeformationChart D₁ Y d hd
  let A := Scheme.IdealSheafData.deformationSpace i.ker
  let B := Scheme.IdealSheafData.deformationSpace j.ker
  let π := A.hom ≫ (𝔸(PUnit.{1}; X.left) ↘ X.left)
  let Q : Over S₀ := Over.mk ((B.hom ≫ (𝔸(PUnit.{1}; Y.left) ↘ Y.left)) ≫ Y.hom)
  obtain ⟨f, hf, _⟩ := bivariantPresentationMap β hb α ha m
  obtain ⟨g, hg, _⟩ := bivariantPresentationMap β hb α ha n
  obtain ⟨u, _, _, ⟨eu⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let p := D.projection.left.vcomp u.left
  have hπ : α.left.vcomp p = schemeStackMap π := by
    unfold p; rw [vcomp_assoc_schemeStack]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (nonempty_iso_of_isTwoCartesian sa).some u.left ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap π) e.left u.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap π) eu ≪≫
        Pseudofunctor.StrongTrans.rightUnitor _)
  have hfg : f.left = g.left := by
    apply bivariantDeformationRigid j.ker i.ker Y.hom X.hom
    · have hpn : m.left.vcomp p = n.left.vcomp p := by
        unfold p
        rw [vcomp_assoc_schemeStack, vcomp_assoc_schemeStack n.left]
        exact HodgeAtoms.hom_schemeStack_eq_of_iso
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hp.some u.left)
      apply strictTransform_schemeStackMap_injective
      change schemeStackMap (f.left ≫ π) = schemeStackMap (g.left ≫ π)
      have h (k : StackOver.Hom D₁.total D.total)
          (q : Q ⟶ Over.mk (π ≫ X.hom))
          (hq : Cell((schemeOverStack Q),D.total;(schemeOverStackMap q).left.vcomp α.left,β.left.vcomp k.left)) :
          schemeStackMap (q.left ≫ π) = β.left.vcomp (k.left.vcomp p) := by
        rw [schemeStackMap_comp_eq, ← hπ, ← schemeOverStackMap_left, vcomp_assoc_schemeStack,
          vcomp_assoc_schemeStack β.left]
        exact HodgeAtoms.hom_schemeStack_eq_of_iso
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hq.some p)
      rw [h m f hf, h n g hg, hpn]
    · exact bivariantPresentationOver (e := cmp(β,m;(schemeOverStack Q),D.total)) f hf
        D.parameter _ _ (by change (β.left.vcomp m.left).vcomp D.parameter = _
                            rw [← vcomp_assoc_schemeStack, hm]; exact tb) ta
    · exact bivariantPresentationOver (e := cmp(β,n;(schemeOverStack Q),D.total)) g hg
        D.parameter _ _ (by change (β.left.vcomp n.left).vcomp D.parameter = _
                            rw [← vcomp_assoc_schemeStack, hn]; exact tb) ta
  have heq : f = g := by ext1; exact hfg
  subst g
  obtain ⟨b, _, ⟨bi⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv β hb
  have cancel {R S T : SchPseudofunctor.{0}} {a : R ⟶ S} {b : S ⟶ R} {m n : S ⟶ T}
      (hi : b ≫ a ≅ 𝟙 S) (h : a ≫ m ≅ a ≫ n) : Nonempty (m ≅ n) :=
    ⟨(λ_ m).symm ≪≫ Bicategory.whiskerRightIso hi.symm m ≪≫ α_ b a m ≪≫
      Bicategory.whiskerLeftIso b h ≪≫ (α_ b a n).symm ≪≫ Bicategory.whiskerRightIso hi n ≪≫ λ_ n⟩
  exact cancel bi (hf.some.symm ≪≫ hg.some)

end HodgeAtoms.Stack
