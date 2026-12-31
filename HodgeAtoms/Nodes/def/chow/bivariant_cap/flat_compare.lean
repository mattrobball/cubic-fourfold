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


public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.flat_scheme
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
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

/-- Transport of a rationalized scheme class along an equality of degrees. -/
theorem bivariantFlatReindex (X : Over S₀) [LocallyOfFiniteType X.hom] {k l : ℤ}
    (h : k = l) (t : ℚ) (x : Stacks.Chow.chowGroup C₀ X.hom k)
    (y : Stacks.Chow.chowGroup C₀ X.hom l) (he : HEq x y) :
    rationalChowReindex h (schemeRationalChow X k (t ⊗ₜ[ℤ] x)) =
      schemeRationalChow X l (t ⊗ₜ[ℤ] y) := by
  subst l
  rw [rationalChowReindex_rfl, eq_of_heq he]

/-- Flat naturality on rational caps, with both test maps and the degree
identification kept explicit. -/
theorem bivariantFlatComparison {X Y : Scheme.{0}} (u : X ⟶ P.left) (v : Y ⟶ P.left)
    [LocallyOfFiniteType u] [LocallyOfFiniteType v]
    (q : X ⟶ Y) [LocallyOfFiniteType q] [Flat q]
    (q' : pullback g.left u ⟶ pullback g.left v) [LocallyOfFiniteType q'] [Flat q']
    (ha : q ≫ v = u) (hb : q' ≫ pullback.fst g.left v = pullback.fst g.left u)
    (hr : q' ≫ pullback.snd g.left v = pullback.snd g.left u ≫ q)
    (n : ℕ) [PureRelativeDimension n q] [PureRelativeDimension n q']
    (k : ℤ) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (v ≫ P.hom) k)
    (h : k + (n : ℤ) - p = k - p + n) :
    let A : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
    haveI : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left u ≫ W.hom))
    rationalChowReindex h (schemeRationalChow A (k + n - p)
      ((c.cap u (k + n)).toIntLinearMap.baseChange ℚ
        ((Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ (u ≫ P.hom) (v ≫ P.hom) q
          (by rw [← Category.assoc, ha]) n (stacksRelativeDimension_of_pureRelativeDimension q n) k).toIntLinearMap.baseChange ℚ z))) =
    schemeRationalChow A (k - p + n)
      ((Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ (pullback.fst g.left u ≫ W.hom)
        (pullback.fst g.left v ≫ W.hom) q' (by rw [← Category.assoc, hb]) n
        (stacksRelativeDimension_of_pureRelativeDimension q' n) (k - p)).toIntLinearMap.baseChange ℚ
        ((c.cap v k).toIntLinearMap.baseChange ℚ z)) := by
  subst u
  have houter : IsPullback (q' ≫ pullback.fst g.left v)
      (pullback.snd g.left (q ≫ v)) g.left (q ≫ v) := by
    rw [hb]
    exact IsPullback.of_hasPullback _ _
  have hs := ((IsPullback.paste_horiz_iff (IsPullback.of_hasPullback g.left v) hr).1 houter).flip
  intro A
  have : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left (q ≫ v) ≫ W.hom))
  induction z using TensorProduct.inductionOn with
  | tmul t x =>
    simp only [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
    exact bivariantFlatReindex A h t _ _
      (c.flat_naturality v q n (stacksRelativeDimension_of_pureRelativeDimension q n) q' hs hb k
        (stacksRelativeDimension_of_pureRelativeDimension q' n)
        (Stacks.Chow.flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
        (Stacks.Chow.flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _) x)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]

end HodgeAtoms.Stack
