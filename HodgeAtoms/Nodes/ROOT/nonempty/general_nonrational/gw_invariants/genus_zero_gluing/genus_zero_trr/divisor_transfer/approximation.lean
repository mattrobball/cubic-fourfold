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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.over_scheme
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget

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

/-- The divisor formula from an approximation, given the pullbacks of the family, of the centre and of the line
bundle. -/
theorem divisorFormula_of_approximationFamily {T S M C : StackOver S₀} {b : ℤ}
    (hT : IsSeparatedDMFiniteType T) (hS : IsSeparatedDMFiniteType S) (hM : IsSeparatedDMFiniteType M)
    (hC : IsSeparatedDMFiniteType C) (j : StackOver.Hom S T)
    (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (π : StackOver.Hom C M) (t : StackOver.Hom C T)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (N : Mod(M)) (iN : Inv(M,N))
    {P Q : Over S₀} (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hQ : IsSeparatedDMFiniteType (schemeOverStack Q))
    (sP : SmoothAlgebraicStackOfDimension (schemeOverStack P) b)
    (ρ₁ : StackOver.Hom (schemeOverStack Q) (schemeOverStack P)) (fρ₁ : IsFlatMorphismDMStacks ρ₁.left)
    (oρ₁ : IsPureRelativeDimensionDMStacks ρ₁.left 1)
    (v : StackOver.Hom (schemeOverStack Q) T) (fv : IsFlatMorphismDMStacks v.left) (n : ℕ)
    (nv : IsPureRelativeDimensionDMStacks v.left n)
    {S₁ : StackOver S₀} (hS₁ : IsSeparatedDMFiniteType S₁) (j₁ : StackOver.Hom S₁ (schemeOverStack Q))
    (hj₁ : IsStackRegularClosedImmersionOfCodimension 2 j₁.left) (w : StackOver.Hom S₁ S)
    (sqS : IsTwoCartesian w.left j₁.left j.left v.left)
    (hp₁ : IsProperMorphismDMStacks hS₁ hP cmp(j₁,ρ₁;S₁,(schemeOverStack P)))
    (LP : Mod((schemeOverStack P))) (iLP : Inv((schemeOverStack P),LP))
    (zP : rationalChowGroup (schemeOverStack P).X b)
    (fP : IsFundamentalRationalClass (schemeOverStack P) hP b zP)
    (zS₁ : rationalChowGroup S₁.X (b - 1)) (fS₁ : IsFundamentalRationalClass S₁ hS₁ (b - 1) zS₁)
    (idP : firstChernChowOperation (schemeOverStack P) hP LP b zP =
      chowProperPushforward ℂ (b - 1) hS₁ hP _ hp₁ zS₁)
    {M₁ C₁ : StackOver S₀} (hM₁ : IsSeparatedDMFiniteType M₁) (hC₁ : IsSeparatedDMFiniteType C₁)
    (p : StackOver.Hom M₁ M) (fp : IsFlatMorphismDMStacks p.left) (np : IsPureRelativeDimensionDMStacks p.left n)
    (g₁ : StackOver.Hom M₁ (schemeOverStack P)) (π₁ : StackOver.Hom C₁ M₁)
    (t₁ : StackOver.Hom C₁ (schemeOverStack Q)) (sq₁ : IsTwoCartesian t₁.left π₁.left ρ₁.left g₁.left)
    (fπ₁ : IsFlatMorphismDMStacks π₁.left) (oπ₁ : IsPureRelativeDimensionDMStacks π₁.left 1)
    (c : StackOver.Hom C₁ C) (hc : IsTwoCartesian c.left π₁.left π.left p.left)
    (ec : Cell(C₁,T;t₁.left.vcomp v.left,c.left.vcomp t.left))
    (N₁ : Mod(M₁)) (iN₁ : Inv(M₁,N₁))
    (eN₁ : Nonempty (rationalSectionPullbackTarget g₁.left hM₁.1 hP.1 LP ≅ N₁))
    (eN' : Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁))
    (hq₁ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS₁ hQ hC₁ j₁ t₁) hM₁
      cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁))
    (d : ℤ) (z : rationalChowGroup M.X d)
    (inj : Function.Injective (rationalChowFlatPullback hM₁ hM p fp n np (d - 1))) :
    Formula(M,C;hS,hT,hM,hC;j,hj;π,flat,one;t;N,d,z) :=
  divisorFormula_of_flat hT hS hQ hS₁ hM hC hM₁ hC₁ j hj j₁ hj₁ v fv n nv w sqS
    π flat one t π₁ fπ₁ oπ₁ t₁ p fp n np c hc ec N N₁ iN₁ eN' d z inj
    (divisorFormula_over_scheme hP hQ hS₁ hM₁ hC₁ sP ρ₁ fρ₁ oρ₁ j₁ hj₁ hp₁ LP iLP zP fP zS₁ fS₁ idP
      g₁ π₁ t₁ sq₁ fπ₁ oπ₁ N₁ iN₁ eN₁ (d + n) (rationalChowFlatPullback hM₁ hM p fp n np d z)) hq₁

/-- **The divisor formula from an approximation.** The formula for a class on `M` follows when `M` has a flat
cover `M₁ ⟶ M` with injective pullback of classes that maps to a smooth scheme over `B`. -/
theorem divisorFormula_of_approximation
    {B T S M C : StackOver S₀} {b : ℤ}
    (hB : IsSeparatedDMFiniteType B) (hT : IsSeparatedDMFiniteType T)
    (hS : IsSeparatedDMFiniteType S) (hM : IsSeparatedDMFiniteType M)
    (hC : IsSeparatedDMFiniteType C) (sB : SmoothAlgebraicStackOfDimension B b)
    (ρ : StackOver.Hom T B) (fρ : IsFlatMorphismDMStacks ρ.left)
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
    (N : Mod(M)) [Inv(M,N)] (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hB.1 L ≅ N))
    {P Q : Over S₀} (sP : Smooth P.hom) (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (q : StackOver.Hom (schemeOverStack P) B) (fq : IsFlatMorphismDMStacks q.left) (n : ℕ)
    (nq : IsPureRelativeDimensionDMStacks q.left n)
    (v : StackOver.Hom (schemeOverStack Q) T) (ρ₁ : StackOver.Hom (schemeOverStack Q) (schemeOverStack P))
    (sqQ : IsTwoCartesian v.left ρ₁.left ρ.left q.left)
    {M₁ : StackOver S₀} (hM₁ : IsSeparatedDMFiniteType M₁) (p : StackOver.Hom M₁ M)
    (fp : IsFlatMorphismDMStacks p.left) (np : IsPureRelativeDimensionDMStacks p.left n)
    (inj : ∀ d : ℤ, Function.Injective (rationalChowFlatPullback hM₁ hM p fp n np d))
    (g₁ : StackOver.Hom M₁ (schemeOverStack P))
    (e₁ : Cell(M₁,B;p.left.vcomp g.left,g₁.left.vcomp q.left)) (d : ℤ) (z : rationalChowGroup M.X d) :
    Formula(M,C;hS,hT,hM,hC;j,hj;π,flat,one;t;N,d,z) := by
  have hQ : IsSeparatedDMFiniteType (schemeOverStack Q) := isSeparatedDM_of_cartesian hT hP hB sqQ
  obtain ⟨fρ₁, oρ₁⟩ := isFlat_and_pure_of_isTwoCartesian_left sqQ fρ oρ
  obtain ⟨fv, nv⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sqQ) fq nq
  obtain ⟨LP, N₁, iLP, iN₁, eLP, eN₁, eN'⟩ :=
    exists_pulledLine_square hB hP hM hM₁ g q p g₁ e₁ L inferInstance N eN
  obtain ⟨hj₁, hp₁, zP, zS₁, fP, fS₁, idP⟩ := divisorIdentity_flatPullback hB hT hS hP hQ sB ρ fρ oρ
    j hj hp L zB fB zS fS idB q fq n nq v ρ₁ sqQ LP iLP eLP
  have hS₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct v j) :=
    twoFibreProduct_dmFiniteType hS hT hQ j v
  obtain ⟨C₁, hC₁, π₁, t₁, c, sq₁, f₁, o₁, hc, ec, hq₁⟩ :=
    exists_pulledFamily_square hP hQ hS₁ hM₁ ρ q v ρ₁ sqQ fρ₁ oρ₁ _ hp₁ g π t sq p g₁ e₁
  exact divisorFormula_of_approximationFamily hT hS hM hC j hj π t flat one N inferInstance hP hQ
    (smoothOfDimension_of_flat hB sB P sP hP q fq n nq) ρ₁ fρ₁ oρ₁ v fv n nv hS₁
    (StackOver.twoFibreProductFst v j) hj₁ (StackOver.twoFibreProductSnd v j)
    (isTwoCartesian_swap (twoFibreProduct_cartesian v j)) hp₁ LP iLP zP fP
    zS₁ fS₁ idP hM₁ hC₁ p fp np g₁ π₁ t₁ sq₁ f₁ o₁ c hc ec N₁ iN₁ eN₁ eN' hq₁ d z (inj (d - 1))

end HodgeAtoms.Stack
