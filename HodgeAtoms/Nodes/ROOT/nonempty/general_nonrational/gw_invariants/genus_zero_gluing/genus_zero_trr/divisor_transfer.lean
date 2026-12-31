module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.approximation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L

/-- **Transfer of a divisor formula to all classes.** Let `T` be a flat family of curves over a smooth
stack `B`, let the family have approximations by schemes, and let `S` be a closed substack of `T` of codimension
two, embedded regularly and proper over `B`. If the first Chern class of a line bundle `L` on `B` is
represented by the image of `S`, then for every map `g : M ⟶ B` and every class `z` on `M`, the first
Chern class of the pullback of `L` capped with `z` is the image of the refined intersection with `S` of
the pullback of `z` to the family over `M`. -/
theorem firstChern_eq_push_refinedGysin
    {B T S M C : StackOver S₀} {b : ℤ}
    (hB : IsSeparatedDMFiniteType B) (hT : IsSeparatedDMFiniteType T)
    (hS : IsSeparatedDMFiniteType S) (hM : IsSeparatedDMFiniteType M)
    (hC : IsSeparatedDMFiniteType C) (sB : SmoothAlgebraicStackOfDimension B b)
    (ρ : StackOver.Hom T B) (app : HasSchemeApproximations ρ) (fρ : IsFlatMorphismDMStacks ρ.left)
    (oρ : IsPureRelativeDimensionDMStacks ρ.left 1)
    (j : StackOver.Hom S T) (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (hp : IsProperMorphismDMStacks hS hB cmp(j,ρ;S,B))
    (L : Mod(B)) [Inv(B,L)]
    (zB : rationalChowGroup B.X b) (fB : IsFundamentalRationalClass B hB b zB)
    (zS : rationalChowGroup S.X (b - 1)) (fS : IsFundamentalRationalClass S hS (b - 1) zS)
    (idB : firstChernChowOperation B hB L b zB = chowProperPushforward ℂ (b - 1) hS hB _ hp zS)
    (g : StackOver.Hom M B) (π : StackOver.Hom C M) (t : StackOver.Hom C T)
    (sq : IsTwoCartesian t.left π.left ρ.left g.left)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (N : Mod(M)) [Inv(M,N)] (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hB.1 L ≅ N)) :
    let Z := StackOver.twoFibreProduct t j
    let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType hS hT hC j t
    ∃ hq : IsProperMorphismDMStacks hZ hM cmp((StackOver.twoFibreProductFst t j),π;Z,M),
      ∀ (d : ℤ) (z : rationalChowGroup M.X d)
        (hd : d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = d - 1),
        firstChernChowOperation M hM N d z =
          rationalChowReindex hd (chowProperPushforward ℂ _ hZ hM _ hq
            (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z))) := by
  intro Z hZ
  refine ⟨isProper_pulledCentre hB hT hS hM hC ρ j hp g π t sq, fun d z hd => ?_⟩
  obtain ⟨P, n, q, ⟨sP, qP, cP⟩, ⟨fq, nq⟩, ⟨Q, v, ρ₁, sqQ⟩, hM₁, fp, np, inj⟩ :=
    (hasSchemeApproximations_iff ρ).1 app M hM g
  have : LocallyOfFiniteType P.hom := inferInstance
  exact divisorFormula_of_approximation hB hT hS hM hC sB ρ fρ oρ j hj hp L zB fB zS fS idB g π t sq
    flat one N eN sP (schemeStackOver_dm_ft P) q fq n nq v ρ₁ sqQ hM₁ _ fp np inj
    (StackOver.twoFibreProductSnd g q) (nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian g q)) d z _ hd

end HodgeAtoms.Stack
