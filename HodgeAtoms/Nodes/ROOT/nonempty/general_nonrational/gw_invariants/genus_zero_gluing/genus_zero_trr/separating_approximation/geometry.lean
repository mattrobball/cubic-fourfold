module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_injective
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_formula
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map


public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- A map of stacks is representable by schemes and locally of finite type, and its fibres have dimension at most `n`. -/
def IsFibreDimensionLE {X Y : StackOver S₀} (f : StackOver.Hom X Y) (n : ℕ) : Prop :=
  ∀ (T : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack T) Y.X),
    ∃ (V : Scheme.{0}) (v : V ⟶ T) (a : StackInGroupoids.Hom (schemeStack V) X.X),
      LocallyOfFiniteType v ∧ RelativeDimensionLE n v ∧ IsTwoCartesian a (schemeStackMap v) f.left p

/-- The open part of a vector bundle off a closed substack, as a stack over the base of the bundle. -/
def openBundleMap {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {w : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X) :
    StackOver.Hom (Z.openComplement (bundleTotalSpace hB.1 V)).1 B :=
  cmp((Z.openComplement (bundleTotalSpace hB.1 V)).2,(bundleProj hB.1 V);(Z.openComplement (bundleTotalSpace hB.1 V)).1,B)

/-- A closed substack of a vector bundle, as a stack over the base of the bundle. -/
def closedBundleMap {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {w : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X) :
    StackOver.Hom (Z.toStackOver (bundleTotalSpace hB.1 V)) B :=
  cmp((Z.inclusionOver (bundleTotalSpace hB.1 V)),(bundleProj hB.1 V);(Z.toStackOver (bundleTotalSpace hB.1 V)),B)

/-- The stack `B` has a vector bundle with an open part that is a scheme and whose complement has codimension at
least `a` in every fibre. -/
def HasSchemeOpen (B : StackOver S₀) (hB : IsSeparatedDMFiniteType B) (a : ℕ) : Prop :=
  ∃ (w n : ℕ) (_ : n + a ≤ w) (E : StackFiniteLocallyFreeModule B.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X),
    IsFibreDimensionLE (closedBundleMap hB V Z) n ∧
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1),
      e.left.IsFiberwiseEquiv

/-- Characterization of `IsFibreDimensionLE` by its test data. -/
theorem isFibreDimensionLE_iff {X Y : StackOver S₀} (f : StackOver.Hom X Y) (n : ℕ) :
    IsFibreDimensionLE f n ↔
  ∀ (T : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack T) Y.X),
    ∃ (V : Scheme.{0}) (v : V ⟶ T) (a : StackInGroupoids.Hom (schemeStack V) X.X),
      LocallyOfFiniteType v ∧ RelativeDimensionLE n v ∧ IsTwoCartesian a (schemeStackMap v) f.left p := Iff.rfl

/-- Characterization of `HasSchemeOpen` by its test data. -/
theorem hasSchemeOpen_iff (B : StackOver S₀) (hB : IsSeparatedDMFiniteType B) (a : ℕ) :
    HasSchemeOpen B hB a ↔
  ∃ (w n : ℕ) (_ : n + a ≤ w) (E : StackFiniteLocallyFreeModule B.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X),
    IsFibreDimensionLE (closedBundleMap hB V Z) n ∧
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1),
      e.left.IsFiberwiseEquiv := Iff.rfl

/-- The underlying projection of the open part of the total space. -/
theorem openBundleMap_left {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {w : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X) :
    (openBundleMap hB V Z).left =
      (cmp((Z.openComplement (bundleTotalSpace hB.1 V)).2,(bundleProj hB.1 V);(Z.openComplement (bundleTotalSpace hB.1 V)).1,B)).left := by unfold openBundleMap; rfl

/-- The underlying projection of the closed part of the total space. -/
theorem closedBundleMap_left {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {w : ℕ} {E : StackFiniteLocallyFreeModule B.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X) :
    (closedBundleMap hB V Z).left =
      (cmp((Z.inclusionOver (bundleTotalSpace hB.1 V)),(bundleProj hB.1 V);(Z.toStackOver (bundleTotalSpace hB.1 V)),B)).left := by unfold closedBundleMap; rfl

end HodgeAtoms.Stack
