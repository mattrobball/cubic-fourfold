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
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.flat
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.open_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.open_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.open_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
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

/-- Capping an extension from the punctured deformation and pushing forward an
extension of the capped class give the same class modulo the special fibre of
the full base change. -/
theorem bivariantLiftSupported {F Z F₁ Z₁ H : StackOver S₀}
    {w : StackOver.Hom F Z} {w₁ : StackOver.Hom F₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (ho : IsFlatMorphismDMStacks D.openProjection.left)
    (hr : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (ho₁ : IsFlatMorphismDMStacks D₁.openProjection.left)
    (hr₁ : IsPureRelativeDimensionDMStacks D₁.openProjection.left 1)
    {a : StackOver.Hom Z (schemeOverStack P)} {r : StackOver.Hom Z₁ Z}
    {b : StackOver.Hom Z₁ (schemeOverStack W)} (sq : Sq(a,r,b))
    (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv)
    (hH : IsSeparatedDMFiniteType H) (pH : StackOver.Hom H D.total) (s : StackOver.Hom H Z₁)
    (hs : IsTwoCartesian s.left pH.left r.left D.projection.left)
    (f : StackOver.Hom D₁.total H) (hf : IsProperMorphismDMStacks hD₁ hH f)
    (hp : (f.left.vcomp pH.left).vcomp D.parameter = D₁.parameter)
    (hfs : Cell(D₁.total,Z₁;f.left.vcomp s.left,D₁.projection.left))
    {k l : ℤ} {x : rationalChowGroup Z.X k} {x' : rationalChowGroup Z₁.X l}
    (hx : IsBivariantCap g c a r b x x') {y : rationalChowGroup D.total.X (k+1)}
    {z : rationalChowGroup H.X (l+1)} (y₁ : rationalChowGroup D₁.total.X (l+1))
    (hz : IsBivariantCap g c cmp(D.projection,a;D.total,(schemeOverStack P))
      pH cmp(s,b;H,(schemeOverStack W)) y z)
    (hU : IsSeparatedDMFiniteType (D.zero.openComplement D.total).1)
    (hV : IsSeparatedDMFiniteType (D₁.zero.openComplement D₁.total).1)
    (hj : IsFlatMorphismDMStacks (D.zero.openComplement D.total).2.left)
    (hd : IsPureRelativeDimensionDMStacks (D.zero.openComplement D.total).2.left 0)
    (hj₁ : IsFlatMorphismDMStacks (D₁.zero.openComplement D₁.total).2.left)
    (hd₁ : IsPureRelativeDimensionDMStacks (D₁.zero.openComplement D₁.total).2.left 0)
    (hy : rationalChowReindex (Int.add_zero (k+1))
      (rationalChowFlatPullback hU hD (D.zero.openComplement D.total).2 hj 0 hd (k+1) y) =
      rationalChowFlatPullback hU hZ D.openProjection ho 1 hr k x)
    (hy₁ : rationalChowReindex (Int.add_zero (l+1))
      (rationalChowFlatPullback hV hD₁ (D₁.zero.openComplement D₁.total).2 hj₁ 0 hd₁ (l+1) y₁) =
      rationalChowFlatPullback hV hZ₁ D₁.openProjection ho₁ 1 hr₁ l x') :
    let C := D.zero.inverseImage pH.left
    ∃ (hC : IsSeparatedDMFiniteType (C.toStackOver H))
      (hi : IsProperMorphismDMStacks hC hH (C.inclusionOver H)) (ξ : rationalChowGroup C.toStack (l+1)),
      chowProperPushforward ℂ (l+1) hC hH (C.inclusionOver H) hi ξ =
        z - chowProperPushforward ℂ (l+1) hD₁ hH f hf y₁ := by
  intro C
  obtain ⟨hC, hO, hi, hv, hdv, _⟩ := chowLocalizationSequence H C hH
  obtain ⟨Y, d, hdY⟩ := bivariantOpenChart D hZ X e he
  obtain ⟨o, t, so, st, hpr, sv, sw⟩ := bivariantOpenComparison D D₁ hZ hZ₁ sq pH s hs f hp hfs
  have ht : IsProperMorphismDMStacks hV hO t :=
    isProperMorphismDMStacks_of_isTwoCartesian hD₁ hH hV hO hf st
  let U := (D.zero.openComplement D.total).1
  let V := (D₁.zero.openComplement D₁.total).1
  let i := (C.openComplement H).2
  let j := (D.zero.openComplement D.total).2
  let u := cmp(D.openProjection,a;U,(schemeOverStack P))
  let v := cmp(t,o;V,U)
  let w' := cmp(D₁.openProjection,b;V,(schemeOverStack W))
  let bH := cmp(s,b;H,(schemeOverStack W))
  let bO := cmp(i,bH;(C.openComplement H).1,(schemeOverStack W))
  refine ⟨hC, hi, bivariantOpenLift hD hH hD₁ hU hV C hC hi hO j
    (D₁.zero.openComplement D₁.total).2 hj hd hj₁ hd₁ hv hdv f t hf ht st
    (u := u) (v := v) (w := w') o bO so ?_ ⟨Iso.refl _⟩ sv ⟨eqToIso sw.symm⟩ Y d hdY y₁ hz ?_⟩
  · change Cell(U,(schemeOverStack P);j.left.vcomp (D.projection.left.vcomp a.left),
      D.openProjection.left.vcomp a.left)
    rw [D.openProjection_left]
    exact ⟨(Pseudofunctor.StrongTrans.associator j.left D.projection.left a.left).symm⟩
  · rw [hy, hy₁]
    exact IsBivariantCap.flatPullback hZ hZ₁ hU hV hx Y d hdY D.openProjection D₁.openProjection
      hpr ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ ho ho₁ 1 hr hr₁

end HodgeAtoms.Stack
