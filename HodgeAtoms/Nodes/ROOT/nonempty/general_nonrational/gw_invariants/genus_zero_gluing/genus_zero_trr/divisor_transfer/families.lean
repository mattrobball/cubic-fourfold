module

public meta import HodgeAtoms.Blueprint.Attr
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

/-- The pullback of a family of curves `T ⟶ B` and of a proper centre `S ⟶ T` to `M₁`, compared with a pullback to
`M`, for a map `M₁ ⟶ M` over `B`. -/
theorem exists_pulledFamily_triangle {B T S M C M₁ : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (hT : IsSeparatedDMFiniteType T) (hS : IsSeparatedDMFiniteType S) (hM₁ : IsSeparatedDMFiniteType M₁)
    (ρ : StackOver.Hom T B) (fρ : IsFlatMorphismDMStacks ρ.left) {n : ℕ}
    (oρ : IsPureRelativeDimensionDMStacks ρ.left n) (j : StackOver.Hom S T)
    (hp : IsProperMorphismDMStacks hS hB cmp(j,ρ;S,B)) (g : StackOver.Hom M B) (π : StackOver.Hom C M)
    (t : StackOver.Hom C T) (sq : IsTwoCartesian t.left π.left ρ.left g.left) (p : StackOver.Hom M₁ M)
    (g₁ : StackOver.Hom M₁ B) (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left)) :
    ∃ (C₁ : StackOver S₀) (hC₁ : IsSeparatedDMFiniteType C₁) (π₁ : StackOver.Hom C₁ M₁) (t₁ : StackOver.Hom C₁ T)
      (c : StackOver.Hom C₁ C), IsTwoCartesian t₁.left π₁.left ρ.left g₁.left ∧ IsFlatMorphismDMStacks π₁.left ∧
      IsPureRelativeDimensionDMStacks π₁.left n ∧ IsTwoCartesian c.left π₁.left π.left p.left ∧
      Cell(C₁,T;t₁.left,c.left.vcomp t.left) ∧
      IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁
        cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁) := by
  have sq₁ := twoFibreProduct_cartesian ρ g₁
  have hC₁ := twoFibreProduct_dmFiniteType hM₁ hB hT g₁ ρ
  obtain ⟨c, hc, ec⟩ := exists_testMap sq sq₁ p e
  have hf := isFlat_and_pure_of_isTwoCartesian_left sq₁ fρ oρ
  exact ⟨StackOver.twoFibreProduct ρ g₁, hC₁, StackOver.twoFibreProductSnd ρ g₁, StackOver.twoFibreProductFst ρ g₁,
    c, sq₁, hf.1, hf.2, hc, ec, isProper_pulledCentre hB hT hS hM₁ hC₁ ρ j hp g₁ _ _ sq₁⟩

/-- The pullback to `M₁` of the family `T₁ ⟶ B₁`, itself pulled back from `T ⟶ B`, and of a proper centre `S₁ ⟶ T₁`,
compared with the pullback of `T ⟶ B` to `M`, for a map `M₁ ⟶ M` over `B₁ ⟶ B`. -/
theorem exists_pulledFamily_square {B T B₁ T₁ S₁ M C M₁ : StackOver S₀} (hB₁ : IsSeparatedDMFiniteType B₁)
    (hT₁ : IsSeparatedDMFiniteType T₁) (hS₁ : IsSeparatedDMFiniteType S₁) (hM₁ : IsSeparatedDMFiniteType M₁)
    (ρ : StackOver.Hom T B) (q : StackOver.Hom B₁ B) (v : StackOver.Hom T₁ T) (ρ₁ : StackOver.Hom T₁ B₁)
    (sqT : IsTwoCartesian v.left ρ₁.left ρ.left q.left) (fρ₁ : IsFlatMorphismDMStacks ρ₁.left) {n : ℕ}
    (oρ₁ : IsPureRelativeDimensionDMStacks ρ₁.left n) (j₁ : StackOver.Hom S₁ T₁)
    (hp₁ : IsProperMorphismDMStacks hS₁ hB₁ cmp(j₁,ρ₁;S₁,B₁)) (g : StackOver.Hom M B) (π : StackOver.Hom C M)
    (t : StackOver.Hom C T) (sq : IsTwoCartesian t.left π.left ρ.left g.left) (p : StackOver.Hom M₁ M)
    (g₁ : StackOver.Hom M₁ B₁) (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left.vcomp q.left)) :
    ∃ (C₁ : StackOver S₀) (hC₁ : IsSeparatedDMFiniteType C₁) (π₁ : StackOver.Hom C₁ M₁) (t₁ : StackOver.Hom C₁ T₁)
      (c : StackOver.Hom C₁ C), IsTwoCartesian t₁.left π₁.left ρ₁.left g₁.left ∧ IsFlatMorphismDMStacks π₁.left ∧
      IsPureRelativeDimensionDMStacks π₁.left n ∧ IsTwoCartesian c.left π₁.left π.left p.left ∧
      Cell(C₁,T;t₁.left.vcomp v.left,c.left.vcomp t.left) ∧
      IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁) hM₁
        cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁) := by
  have sq₁ := twoFibreProduct_cartesian ρ₁ g₁
  have hC₁ := twoFibreProduct_dmFiniteType hM₁ hB₁ hT₁ g₁ ρ₁
  obtain ⟨c, hc, ec⟩ := exists_familyMap sqT sq sq₁ p e
  have hf := isFlat_and_pure_of_isTwoCartesian_left sq₁ fρ₁ oρ₁
  exact ⟨StackOver.twoFibreProduct ρ₁ g₁, hC₁, StackOver.twoFibreProductSnd ρ₁ g₁,
    StackOver.twoFibreProductFst ρ₁ g₁, c, sq₁, hf.1, hf.2, hc, ec,
    isProper_pulledCentre hB₁ hT₁ hS₁ hM₁ hC₁ ρ₁ j₁ hp₁ g₁ _ _ sq₁⟩

/-- The pullback of a line bundle on `B` to `M₁` is also the pullback of its pullback to `M`. -/
theorem exists_pulledLine_triangle {B M M₁ : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (hM : IsSeparatedDMFiniteType M) (hM₁ : IsSeparatedDMFiniteType M₁) (g : StackOver.Hom M B)
    (p : StackOver.Hom M₁ M) (g₁ : StackOver.Hom M₁ B) (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left))
    (L : Mod(B)) (iL : Inv(B,L)) (N : Mod(M))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hB.1 L ≅ N)) :
    ∃ N₁ : Mod(M₁), Inv(M₁,N₁) ∧ Nonempty (rationalSectionPullbackTarget g₁.left hM₁.1 hB.1 L ≅ N₁) ∧
      Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁) :=
  ⟨_, isInvertible_rationalSectionPullbackTarget g₁.left hM₁.1 hB.1 L iL, ⟨Iso.refl _⟩,
    pulledLine_triangle hB hM hM₁ g p g₁ e L N eN⟩

/-- For maps `M₁ ⟶ M ⟶ B` and `M₁ ⟶ P ⟶ B` that agree, the pullback to `M₁` of a line bundle on `P` pulled back from `B`
is also the pullback of the one on `M` pulled back from `B`. -/
theorem exists_pulledLine_square {B P M M₁ : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (hM : IsSeparatedDMFiniteType M) (hM₁ : IsSeparatedDMFiniteType M₁)
    (g : StackOver.Hom M B) (q : StackOver.Hom P B) (p : StackOver.Hom M₁ M) (g₁ : StackOver.Hom M₁ P)
    (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left.vcomp q.left)) (L : Mod(B)) (iL : Inv(B,L)) (N : Mod(M))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hB.1 L ≅ N)) :
    ∃ (LP : Mod(P)) (N₁ : Mod(M₁)), Inv(P,LP) ∧ Inv(M₁,N₁) ∧
      Nonempty (rationalSectionPullbackTarget q.left hP.1 hB.1 L ≅ LP) ∧
      Nonempty (rationalSectionPullbackTarget g₁.left hM₁.1 hP.1 LP ≅ N₁) ∧
      Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁) :=
  have i := isInvertible_rationalSectionPullbackTarget q.left hP.1 hB.1 L iL
  ⟨_, _, i, isInvertible_rationalSectionPullbackTarget g₁.left hM₁.1 hP.1 _ i, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
    pulledLine_square hB hP hM hM₁ g q p g₁ e L N eN⟩

end HodgeAtoms.Stack
