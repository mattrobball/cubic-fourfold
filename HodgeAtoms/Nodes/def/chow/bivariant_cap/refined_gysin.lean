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
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.normal_cone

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

/-- **The cap with a bivariant class commutes with refined Gysin pullback.** -/
theorem IsBivariantCap.refinedGysin {S Q Z Z₁ : StackOver S₀} (hS : IsSeparatedDMFiniteType S)
    (hQ : IsSeparatedDMFiniteType Q) (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (j : StackOver.Hom S Q) (d : ℕ) (hj : IsStackRegularClosedImmersionOfCodimension d j.left)
    (t : StackOver.Hom Z Q) (t₁ : StackOver.Hom Z₁ Q)
    {a : StackOver.Hom Z (schemeOverStack P)} {r : StackOver.Hom Z₁ Z} {b : StackOver.Hom Z₁ (schemeOverStack W)}
    (ht₁ : t₁ = cmp(r,t;Z₁,Q)) (sq : Sq(a,r,b)) (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) Z)
    (he : e.left.IsFiberwiseEquiv) {k l : ℤ} (hkl : k - p = l) {x : rationalChowGroup Z.X k}
    {x' : rationalChowGroup Z₁.X l} (h : IsBivariantCap g c a r b x x') :
    ∃ q : StackOver.Hom (StackOver.twoFibreProduct t₁ j) (StackOver.twoFibreProduct t j),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst t₁ j).left (StackOver.twoFibreProductFst t j).left r.left ∧
      IsBivariantCap g c cmp((StackOver.twoFibreProductFst t j),a;(StackOver.twoFibreProduct t j),(schemeOverStack P)) q
        cmp((StackOver.twoFibreProductFst t₁ j),b;(StackOver.twoFibreProduct t₁ j),(schemeOverStack W))
        (HodgeAtoms.Stack.refinedGysin hS hQ hZ j t d hj k x) (HodgeAtoms.Stack.refinedGysin hS hQ hZ₁ j t₁ d hj l x') := by
  subst ht₁
  let t₁ : StackOver.Hom Z₁ Q := cmp(r,t;Z₁,Q)
  let θ : @Iso (Z₁.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (r.left.vcomp t.left) t₁.left := eqToIso rfl
  let q := StackOver.twoFibreProductBaseChange t₁ t j r θ
  have hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst t₁ j).left
      (StackOver.twoFibreProductFst t j).left r.left :=
    (StackOver.twoFibreProductBaseChange_isTwoCartesian t₁ t j r θ).1
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hS hQ hZ j t d hj
  obtain ⟨F₁, hF₁⟩ := refinedGysin_eq_gysin hS hQ hZ₁ j t₁ d hj
  obtain ⟨m, hpar, hmP, -, -, -⟩ := stackDeformation_baseChange r q hsq F.deformation
    F₁.deformation hZ hZ₁ F.deformationFinite F₁.deformationFinite
  obtain ⟨m₀, hcsq⟩ := exists_zero_fibre_map F.deformation F₁.deformation m hpar
  obtain ⟨u, hu, hue⟩ := exists_bundle_comparison_of_cell hS hQ hZ₁ j j ⟨Iso.refl _⟩ t d r t₁
    ⟨Iso.refl _⟩ F F₁ q hsq m hpar hmP m₀ hcsq
  refine ⟨q, hsq, ?_⟩
  rw [hF, hF₁]
  exact h.normalCone F.toNormalConeEmbeddingInBundle F₁.toNormalConeEmbeddingInBundle hZ hZ₁ sq X e he q hsq m
    hpar hmP m₀ hcsq u hu hue hkl

end HodgeAtoms.Stack
