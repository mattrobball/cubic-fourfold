module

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
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.scheme
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_push_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover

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
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The first Chern class of `N` capped with `z` is the image of the refined intersection of the
pullback of `z` with the immersion `j`. -/
local notation "Formula(" M "," C ";" hS "," hT "," hM "," hC ";" j "," hj ";" π "," flat "," one ";"
    t ";" N "," d "," z ")" =>
  ∀ (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hT hC j t) hM
      cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M))
    (hd : d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = d - 1),
    firstChernChowOperation M hM N d z =
      rationalChowReindex hd (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
        (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z)))

/-- The divisor formula for the image of a class on a scheme `W` proper over the test stack, given the pullback `C₂` of
the family to `W` and the pullback `N₂` of the line bundle. -/
theorem divisorFormula_of_chartFamily {P Q : Over S₀} {S M C : StackOver S₀} {b : ℤ}
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (hQ : IsSeparatedDMFiniteType (schemeOverStack Q))
    (hS : IsSeparatedDMFiniteType S) (hM : IsSeparatedDMFiniteType M)
    (hC : IsSeparatedDMFiniteType C)
    (sP : SmoothAlgebraicStackOfDimension (schemeOverStack P) b)
    (ρ : StackOver.Hom (schemeOverStack Q) (schemeOverStack P)) (fρ : IsFlatMorphismDMStacks ρ.left)
    (oρ : IsPureRelativeDimensionDMStacks ρ.left 1)
    (j : StackOver.Hom S (schemeOverStack Q))
    (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (hp : IsProperMorphismDMStacks hS hP cmp(j,ρ;S,(schemeOverStack P)))
    (L : Mod((schemeOverStack P))) (iL : Inv((schemeOverStack P),L))
    (zP : rationalChowGroup (schemeOverStack P).X b)
    (fP : IsFundamentalRationalClass (schemeOverStack P) hP b zP)
    (zS : rationalChowGroup S.X (b - 1)) (fS : IsFundamentalRationalClass S hS (b - 1) zS)
    (idP : firstChernChowOperation (schemeOverStack P) hP L b zP =
      chowProperPushforward ℂ (b - 1) hS hP _ hp zS)
    (π : StackOver.Hom C M) (t : StackOver.Hom C (schemeOverStack Q))
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (N : Mod(M)) (iN : Inv(M,N))
    {W : Over S₀}
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) (r : StackOver.Hom (schemeOverStack W) M)
    (hr : IsProperMorphismDMStacks hW hM r) (g₂ : StackOver.Hom (schemeOverStack W) (schemeOverStack P))
    {C₂ : StackOver S₀} (hC₂ : IsSeparatedDMFiniteType C₂) (π₂ : StackOver.Hom C₂ (schemeOverStack W))
    (t₂ : StackOver.Hom C₂ (schemeOverStack Q)) (sq₂ : IsTwoCartesian t₂.left π₂.left ρ.left g₂.left)
    (fπ₂ : IsFlatMorphismDMStacks π₂.left) (oπ₂ : IsPureRelativeDimensionDMStacks π₂.left 1)
    (c₂ : StackOver.Hom C₂ C) (hc₂ : IsTwoCartesian c₂.left π₂.left π.left r.left)
    (ec₂ : Cell(C₂,(schemeOverStack Q);t₂.left,c₂.left.vcomp t.left))
    (N₂ : Mod((schemeOverStack W))) (iN₂ : Inv((schemeOverStack W),N₂))
    (eN₂ : Nonempty (rationalSectionPullbackTarget g₂.left hW.1 hP.1 L ≅ N₂))
    (eN' : Nonempty (rationalSectionPullbackTarget r.left hW.1 hM.1 N ≅ N₂))
    (hq₂ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hQ hC₂ j t₂) hW
      cmp((StackOver.twoFibreProductFst t₂ j),π₂;(StackOver.twoFibreProduct t₂ j),(schemeOverStack W)))
    (d : ℤ) (y : rationalChowGroup (schemeOverStack W).X d) :
    Formula(M,C;hS,hQ,hM,hC;j,hj;π,flat,one;t;N,d,(chowProperPushforward ℂ d hW hM r hr y)) :=
  divisorFormula_of_proper hQ hS hM hC hW hC₂ j hj π flat one t π₂ fπ₂ oπ₂ t₂ r hr
    c₂ hc₂ ec₂ N N₂ iN₂ eN' d y
    (divisorFormula_of_scheme hP hQ hS hW hC₂ sP ρ fρ oρ j hj hp L iL zP fP zS fS idP
      g₂ π₂ t₂ sq₂ fπ₂ oπ₂ N₂ iN₂ eN₂ d y) hq₂

/-- The divisor formula over a smooth scheme `P`, for the image of a class on a scheme `W` proper over the
test stack. -/
theorem divisorFormula_of_chart {P Q : Over S₀} {S M C : StackOver S₀} {b : ℤ}
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (hQ : IsSeparatedDMFiniteType (schemeOverStack Q))
    (hS : IsSeparatedDMFiniteType S) (hM : IsSeparatedDMFiniteType M)
    (hC : IsSeparatedDMFiniteType C)
    (sP : SmoothAlgebraicStackOfDimension (schemeOverStack P) b)
    (ρ : StackOver.Hom (schemeOverStack Q) (schemeOverStack P)) (fρ : IsFlatMorphismDMStacks ρ.left)
    (oρ : IsPureRelativeDimensionDMStacks ρ.left 1)
    (j : StackOver.Hom S (schemeOverStack Q))
    (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (hp : IsProperMorphismDMStacks hS hP cmp(j,ρ;S,(schemeOverStack P)))
    (L : Mod((schemeOverStack P))) (iL : Inv((schemeOverStack P),L))
    (zP : rationalChowGroup (schemeOverStack P).X b)
    (fP : IsFundamentalRationalClass (schemeOverStack P) hP b zP)
    (zS : rationalChowGroup S.X (b - 1)) (fS : IsFundamentalRationalClass S hS (b - 1) zS)
    (idP : firstChernChowOperation (schemeOverStack P) hP L b zP =
      chowProperPushforward ℂ (b - 1) hS hP _ hp zS)
    (g : StackOver.Hom M (schemeOverStack P))
    (π : StackOver.Hom C M) (t : StackOver.Hom C (schemeOverStack Q))
    (sq : IsTwoCartesian t.left π.left ρ.left g.left)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (N : Mod(M)) (iN : Inv(M,N))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hP.1 L ≅ N))
    {W : Over S₀}
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) (r : StackOver.Hom (schemeOverStack W) M)
    (hr : IsProperMorphismDMStacks hW hM r) (g₂ : StackOver.Hom (schemeOverStack W) (schemeOverStack P))
    (e₂ : Cell((schemeOverStack W),(schemeOverStack P);r.left.vcomp g.left,g₂.left))
    (d : ℤ) (y : rationalChowGroup (schemeOverStack W).X d) :
    Formula(M,C;hS,hQ,hM,hC;j,hj;π,flat,one;t;N,d,(chowProperPushforward ℂ d hW hM r hr y)) := by
  obtain ⟨C₂, hC₂, π₂, t₂, c₂, sq₂, f₂, o₂, hc₂, ec₂, hq₂⟩ :=
    exists_pulledFamily_triangle hP hQ hS hW ρ fρ oρ j hp g π t sq r g₂ e₂
  obtain ⟨N₂, iN₂, eN₂, eN'⟩ := exists_pulledLine_triangle hP hM hW g r g₂ e₂ L iL N eN
  exact divisorFormula_of_chartFamily hP hQ hS hM hC sP ρ fρ oρ j hj hp L iL zP fP zS fS idP π t flat one N iN
    hW r hr g₂ hC₂ π₂ t₂ sq₂ f₂ o₂ c₂ hc₂ ec₂ N₂ iN₂ eN₂ eN' hq₂ d y

/-- **The divisor formula for stacks over a smooth scheme.** The formula holds for every class on a stack
with a map to a smooth scheme `P`, for a flat family of curves over `P` whose total space is a scheme. -/
theorem divisorFormula_over_scheme {P Q : Over S₀} {S M C : StackOver S₀} {b : ℤ}
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (hQ : IsSeparatedDMFiniteType (schemeOverStack Q))
    (hS : IsSeparatedDMFiniteType S) (hM : IsSeparatedDMFiniteType M)
    (hC : IsSeparatedDMFiniteType C)
    (sP : SmoothAlgebraicStackOfDimension (schemeOverStack P) b)
    (ρ : StackOver.Hom (schemeOverStack Q) (schemeOverStack P)) (fρ : IsFlatMorphismDMStacks ρ.left)
    (oρ : IsPureRelativeDimensionDMStacks ρ.left 1)
    (j : StackOver.Hom S (schemeOverStack Q))
    (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (hp : IsProperMorphismDMStacks hS hP cmp(j,ρ;S,(schemeOverStack P)))
    (L : Mod((schemeOverStack P))) (iL : Inv((schemeOverStack P),L))
    (zP : rationalChowGroup (schemeOverStack P).X b)
    (fP : IsFundamentalRationalClass (schemeOverStack P) hP b zP)
    (zS : rationalChowGroup S.X (b - 1)) (fS : IsFundamentalRationalClass S hS (b - 1) zS)
    (idP : firstChernChowOperation (schemeOverStack P) hP L b zP =
      chowProperPushforward ℂ (b - 1) hS hP _ hp zS)
    (g : StackOver.Hom M (schemeOverStack P))
    (π : StackOver.Hom C M) (t : StackOver.Hom C (schemeOverStack Q))
    (sq : IsTwoCartesian t.left π.left ρ.left g.left)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (N : Mod(M)) (iN : Inv(M,N))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hP.1 L ≅ N))
    (d : ℤ) (z : rationalChowGroup M.X d) :
    Formula(M,C;hS,hQ,hM,hC;j,hj;π,flat,one;t;N,d,z) := by
  obtain ⟨W, r, cov⟩ := (finiteSchemeCover M hM).1
  obtain ⟨hW, hr, -⟩ := (finiteSchemeCover M hM).2 W r cov
  obtain ⟨y, rfl⟩ := chowProperPushforward_surjective_of_finiteSurjectiveCover hM W r cov hW hr d z
  exact divisorFormula_of_chart hP hQ hS hM hC sP ρ fρ oρ j hj hp L iL zP fP zS fS idP g π t sq flat one N iN eN
    hW r hr cmp(r,g;(schemeOverStack W),(schemeOverStack P)) ⟨Iso.refl _⟩ d y

end HodgeAtoms.Stack
