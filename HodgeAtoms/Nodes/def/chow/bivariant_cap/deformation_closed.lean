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

import HodgeAtoms.Nodes.«def».chow.bivariant_cap.deformation_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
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

/-- For represented ambient stacks, any specified comparison preserving the parameter
and projection is induced by a proper map into the full base change of the deformation. -/
theorem bivariantDeformationClosed {F Z F₁ Z₁ : StackOver S₀}
    {w : StackOver.Hom F Z} {w₁ : StackOver.Hom F₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    {X Y : Over S₀} (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv)
    (d : StackOver.Hom (schemeOverStack Y) Z₁) (hd : d.left.IsFiberwiseEquiv)
    (r : StackOver.Hom Z₁ Z) (q : StackOver.Hom F₁ F)
    (sq : IsTwoCartesian q.left w₁.left w.left r.left)
    (m : StackOver.Hom D₁.total D.total)
    (hm : m.left.vcomp D.parameter = D₁.parameter)
    (hp : Cell(D₁.total,Z;m.left.vcomp D.projection.left,D₁.projection.left.vcomp r.left)) :
    ∃ (H : StackOver S₀) (hH : IsSeparatedDMFiniteType H) (p : StackOver.Hom H D.total)
      (s : StackOver.Hom H Z₁) (f : StackOver.Hom D₁.total H),
      IsTwoCartesian s.left p.left r.left D.projection.left ∧
      IsProperMorphismDMStacks hD₁ hH f ∧
      (f.left.vcomp p.left).vcomp D.parameter = D₁.parameter ∧
      Cell(D₁.total,Z₁;f.left.vcomp s.left,D₁.projection.left) ∧
      Cell(D₁.total,D.total;f.left.vcomp p.left,m.left) := by
  obtain ⟨n, hn, ⟨hproj⟩, ⟨f, hf, hs, hfn⟩, _⟩ :=
    stackDeformation_baseChange_square r q sq D D₁ hZ hZ₁
  have hH := twoFibreProduct_dmFiniteType hD hZ hZ₁ D.projection r
  refine ⟨_, hH, _, _, f, twoFibreProduct_cartesian r D.projection,
    isProperMorphismDMStacks_of_isClosedImmersion hD₁ hH f hf, ?_, hs, ?_⟩
  · rw [hfn]; exact hn
  · rw [hfn]
    exact bivariantDeformationMapIso D D₁ e he d hd n m hn hm ⟨hproj ≪≫ hp.some.symm⟩

end HodgeAtoms.Stack
