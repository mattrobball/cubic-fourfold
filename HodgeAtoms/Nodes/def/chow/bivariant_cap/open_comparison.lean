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
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.open_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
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

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

/-- The square of `T'` over `T` along `W ⟶ P`. -/
local notation "Sq(" a "," r "," b ")" => IsTwoCartesian (Over.Hom.left r) (Over.Hom.left b) (Over.Hom.left a)
  (Over.Hom.left (schemeOverStackMap g))

/-- The comparison from the deformation of the pulled-back centre to the full
base change induces a Cartesian square over the identity on the punctured open.
It is enough that the comparison preserves the parameter and both projections. -/
theorem bivariantOpenComparison {F Z F₁ Z₁ H : StackOver S₀}
    {w : StackOver.Hom F Z} {w₁ : StackOver.Hom F₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    {a : StackOver.Hom Z (schemeOverStack P)} {r : StackOver.Hom Z₁ Z}
    {b : StackOver.Hom Z₁ (schemeOverStack W)} (sq : Sq(a,r,b))
    (p : StackOver.Hom H D.total) (s : StackOver.Hom H Z₁)
    (hs : IsTwoCartesian s.left p.left r.left D.projection.left)
    (f : StackOver.Hom D₁.total H)
    (hp : (f.left.vcomp p.left).vcomp D.parameter = D₁.parameter)
    (hf : Cell(D₁.total,Z₁;f.left.vcomp s.left,D₁.projection.left)) :
    let C := D.zero.inverseImage p.left
    let O := (C.openComplement H).1
    let U := (D.zero.openComplement D.total).1
    let V := (D₁.zero.openComplement D₁.total).1
    let i := (C.openComplement H).2
    let j := (D.zero.openComplement D.total).2
    let j₁ := (D₁.zero.openComplement D₁.total).2
    ∃ (o : StackOver.Hom O U) (t : StackOver.Hom V O),
      IsTwoCartesian i.left o.left p.left j.left ∧
      IsTwoCartesian j₁.left t.left f.left i.left ∧
      IsTwoCartesian D₁.openProjection.left (t.left.vcomp o.left) r.left D.openProjection.left ∧
      IsTwoCartesian t.left (t.left.vcomp o.left) o.left (Over.Hom.left (𝟙 U.toOver)) ∧
      D₁.openProjection.left.vcomp b.left = t.left.vcomp (i.left.vcomp (s.left.vcomp b.left)) := by
  intro C O U V i j j₁
  let m := cmp(f,p;D₁.total,D.total)
  obtain ⟨o, ho⟩ := exists_openComplement_isTwoCartesian H D.total p D.zero C
    (fun S x => ClosedSubstack.mem_inverseImage_iff D.zero p.left ⟨op S⟩ x)
  obtain ⟨t, ht⟩ := exists_openComplement_isTwoCartesian D₁.total H f C D₁.zero (by
    intro T x
    rw [zero_fibre_eq_inverseImage D D₁ m hp]
    exact (ClosedSubstack.mem_inverseImage_iff D.zero m.left ⟨op T⟩ x).trans
      (ClosedSubstack.mem_inverseImage_iff D.zero p.left ⟨op T⟩ _).symm)
  have hv : IsTwoCartesian (t.left.vcomp o.left) j₁.left j.left m.left :=
    isTwoCartesian_paste_left ho ht rfl rfl
  have hm : Cell(D₁.total,Z;m.left.vcomp D.projection.left,D₁.projection.left.vcomp r.left) :=
    ⟨Pseudofunctor.StrongTrans.associator f.left p.left D.projection.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left (nonempty_iso_of_isTwoCartesian hs).some.symm ≪≫
      (Pseudofunctor.StrongTrans.associator f.left s.left r.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hf.some r.left⟩
  let v := cmp(t,o;V,U)
  have hproj := isTwoCartesian_openProjection D D₁ (exists_isTwoCartesian_openPart w hZ D)
    (exists_isTwoCartesian_openPart w₁ hZ₁ D₁) (p := r) (m := m) hp hm (o := v)
    (nonempty_iso_of_isTwoCartesian hv)
  have hw : D₁.openProjection.left.vcomp b.left = t.left.vcomp (i.left.vcomp (s.left.vcomp b.left)) := by
    rw [D₁.openProjection_left]
    apply HodgeAtoms.hom_schemeStack_eq_of_iso
    exact Pseudofunctor.StrongTrans.associator j₁.left D₁.projection.left b.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j₁.left
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hf.some.symm b.left ≪≫
          Pseudofunctor.StrongTrans.associator f.left s.left b.left) ≪≫
      (Pseudofunctor.StrongTrans.associator j₁.left f.left (s.left.vcomp b.left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (nonempty_iso_of_isTwoCartesian ht).some.symm
        (s.left.vcomp b.left) ≪≫ Pseudofunctor.StrongTrans.associator t.left i.left (s.left.vcomp b.left)
  refine ⟨o, t, isTwoCartesian_swap ho, isTwoCartesian_swap ht, isTwoCartesian_swap hproj, ?_, hw⟩
  have hs' := isTwoCartesian_paste_top (isTwoCartesian_swap hs) sq
  have hin := isTwoCartesian_paste_top ho hs'
  have hout := isTwoCartesian_paste_top hproj sq
  rw [D.openProjection_left] at hout
  have ha : (j.left.vcomp D.projection.left).vcomp a.left =
      j.left.vcomp (D.projection.left.vcomp a.left) :=
    HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator _ _ _)
  rw [ha] at hout
  exact isTwoCartesian_paste_cancel_scheme P.left (topL := t.left)
    (botL := Over.Hom.left (𝟙 U.toOver)) hw
    (HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.leftUnitor _)).symm
    (isTwoCartesian_swap hin) (isTwoCartesian_swap hout)
    (Pseudofunctor.StrongTrans.rightUnitor _).symm

end HodgeAtoms.Stack
