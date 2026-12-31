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


import HodgeAtoms.Nodes.«def».chow.bivariant_cap.principal_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.deformation_closed
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.deformation_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.exists
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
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

/-- **The cap with a bivariant class commutes with specialization to the normal cone.** Let `D` be a deformation
space of `F ⟶ Z`, let `Z` be over `P`, and let `D₁` be a deformation space of the pullback of `F ⟶ Z` along `W ⟶ P`.
The normal cone of the pullback maps to the pullback of the normal cone, and the image of the specialization of
the cap with `x` is the cap with the specialization of `x`. -/
theorem IsBivariantCap.specialization {F Z F₁ Z₁ : StackOver S₀} {w : StackOver.Hom F Z} {w₁ : StackOver.Hom F₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (ht : IsFlatMorphismDMStacks D.parameter) (ht₁ : IsFlatMorphismDMStacks D₁.parameter)
    (ho : IsFlatMorphismDMStacks D.openProjection.left)
    (hr : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (ho₁ : IsFlatMorphismDMStacks D₁.openProjection.left)
    (hr₁ : IsPureRelativeDimensionDMStacks D₁.openProjection.left 1)
    (hC₁ : IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total))
    {a : StackOver.Hom Z (schemeOverStack P)} {r : StackOver.Hom Z₁ Z} {b : StackOver.Hom Z₁ (schemeOverStack W)}
    (_ : Sq(a,r,b)) (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) Z) (_ : e.left.IsFiberwiseEquiv)
    (q : StackOver.Hom F₁ F) (_ : IsTwoCartesian q.left w₁.left w.left r.left)
    (m : StackOver.Hom D₁.total D.total) (_ : m.left.vcomp D.parameter = D₁.parameter)
    (_ : Cell(D₁.total,Z;m.left.vcomp D.projection.left,D₁.projection.left.vcomp r.left))
    (m₀ : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total))
    (_ : IsTwoCartesian m₀.left (D₁.zero.inclusionOver D₁.total).left (D.zero.inclusionOver D.total).left m.left)
    {C' : StackOver S₀} (hC' : IsSeparatedDMFiniteType C')
    {aC : StackOver.Hom (D.zero.toStackOver D.total) (schemeOverStack P)}
    {rC : StackOver.Hom C' (D.zero.toStackOver D.total)} {bC : StackOver.Hom C' (schemeOverStack W)}
    (_ : Sq(aC,rC,bC))
    (_ : Cell((D.zero.toStackOver D.total),(schemeOverStack P);
      ((D.zero.inclusionOver D.total).left.vcomp D.projection.left).vcomp a.left,aC.left))
    (i : StackOver.Hom (D₁.zero.toStackOver D₁.total) C')
    (_ : Cell((D₁.zero.toStackOver D₁.total),(D.zero.toStackOver D.total);i.left.vcomp rC.left,m₀.left))
    (_ : Cell((D₁.zero.toStackOver D₁.total),(schemeOverStack W);i.left.vcomp bC.left,
      ((D₁.zero.inclusionOver D₁.total).left.vcomp D₁.projection.left).vcomp b.left))
    (hi : IsProperMorphismDMStacks hC₁ hC' i) {k l : ℤ}
    {x : rationalChowGroup Z.X k} {x' : rationalChowGroup Z₁.X l} (_ : IsBivariantCap g c a r b x x') :
    IsBivariantCap g c aC rC bC (stackDeformationSpecialization D hZ hD ht ho hr k x)
      (chowProperPushforward ℂ l hC₁ hC' i hi (stackDeformationSpecialization D₁ hZ₁ hD₁ ht₁ ho₁ hr₁ l x')) := by
  rename_i hsq hefib hqcart hmpar0 hmcell hm0sq hsqC haCcell hicell hibcell hcap
  obtain ⟨Sc, u, hu, hkl, eS, eS', hX1, hX2, hZT, hZT1, heS, heS', zz, heSfib, heS'fib,
    hcella, hcellb, hcellr, hxeq, hxeq'⟩ := (isBivariantCap_iff g c a r b x x').mp hcap
  subst hkl
  obtain ⟨H,hH,pH,s,f,hs,hf,hp,hfs,hfm⟩ :=
    bivariantDeformationClosed D D₁ hZ hZ₁ hD hD₁ eS heSfib eS' heS'fib r q hqcart m hmpar0 hmcell
  obtain ⟨hC,hU,hiC,hj,hd,hspec⟩ := stackDeformationSpecialization_spec D hZ hD ht ho hr k
  obtain ⟨_,hV,hiC₁,hj₁,hd₁,hspec₁⟩ := stackDeformationSpecialization_spec D₁ hZ₁ hD₁ ht₁ ho₁ hr₁ (k-p)
  obtain ⟨y, hy⟩ := rationalChow_openComplement_restriction_surjective D.total D.zero hD hU hj hd
    (k+1) (rationalChowFlatPullback hU hZ D.openProjection ho 1 hr k x)
  obtain ⟨y₁, hy₁⟩ := rationalChow_openComplement_restriction_surjective D₁.total D₁.zero hD₁ hV hj₁ hd₁
    (k-p+1) (rationalChowFlatPullback hV hZ₁ D₁.openProjection ho₁ 1 hr₁ (k-p) x')
  rw [hspec x y hy, hspec₁ x' y₁ hy₁]
  let aD := cmp(D.projection,a;D.total,(schemeOverStack P))
  let bH := cmp(s,b;H,(schemeOverStack W))
  have sqD : Sq(aD,pH,bH) := isTwoCartesian_paste_top (isTwoCartesian_swap hs) hsq
  obtain ⟨_,_,_,_,_,A,hA,_,_⟩ := bivariantDeformationChart D X e hefib
  obtain ⟨_,_,_,_,_,B,hB,_,_⟩ := bivariantDeformationChart D₁ _ eS' heS'fib
  obtain ⟨z,hz⟩ := IsBivariantCap.exists_cap (c:=c) hD hH sqD _ A hA (by omega : k+1-p = k-p+1) y
  obtain ⟨hK, hiK, ξ, hξ⟩ := bivariantLiftSupported D D₁ hZ hZ₁ hD hD₁ ho hr ho₁ hr₁ hsq X e hefib
    hH pH s hs f hf hp hfs hcap y₁ hz hU hV hj hd hj₁ hd₁ hy hy₁
  refine bivariantPrincipalComparison hD hD₁ hH pH bH f hf D.parameter D₁.parameter ht ht₁ hp
    D.zero D₁.zero hC hC₁ hiC hiC₁ D.zero_isFibre D₁.zero_isFibre B hB m hfm m₀ hm0sq
    hC' hsqC ?_ i hicell ?_ hi y₁ hz hK hiK ξ hξ
  · change (D.zero.inclusionOver D.total).left.vcomp (D.projection.left.vcomp a.left) = _
    rw [vcomp_assoc_schemeStack]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso haCcell.some
  · have hfb : f.left.vcomp bH.left = D₁.projection.left.vcomp b.left := by
      change f.left.vcomp (s.left.vcomp b.left) = _
      rw [vcomp_assoc_schemeStack]
      exact HodgeAtoms.hom_schemeStack_eq_of_iso
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hfs.some b.left)
    rw [hfb, vcomp_assoc_schemeStack]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso hibcell.some

end HodgeAtoms.Stack
