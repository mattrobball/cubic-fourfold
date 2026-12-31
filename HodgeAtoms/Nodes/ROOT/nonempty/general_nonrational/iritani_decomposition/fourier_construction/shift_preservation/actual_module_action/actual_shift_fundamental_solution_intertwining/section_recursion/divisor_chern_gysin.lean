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
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.bivariant_cap
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.unique
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.flat
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.refined_gysin
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.normal_cone
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.fundamental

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

/-- **The divisor formula from the fundamental class.** Let `Q` be a smooth scheme, `j : S ⟶ Q` a regular closed
immersion of codimension one and `L` a line bundle on `Q` whose first Chern class capped with the fundamental class
of `Q` is the image of the refined intersection of that class with `j`. Then the same holds for the pullback of `L`
and every class on a scheme `P` over `Q`. -/
@[blueprint "HodgeAtoms.Stack.firstChern_eq_push_refinedGysin_divisor"]
theorem firstChern_eq_push_refinedGysin_divisor {Q P : Over S₀} {S : StackOver S₀} {b : ℤ}
    (hQ : IsSeparatedDMFiniteType (schemeOverStack Q)) (hS : IsSeparatedDMFiniteType S)
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (sQ : SmoothAlgebraicStackOfDimension (schemeOverStack Q) b)
    (j : StackOver.Hom S (schemeOverStack Q))
    (hj : IsStackRegularClosedImmersionOfCodimension 1 j.left)
    (L : Mod((schemeOverStack Q))) (iL : Inv((schemeOverStack Q),L))
    (zQ : rationalChowGroup (schemeOverStack Q).X b)
    (fQ : IsFundamentalRationalClass (schemeOverStack Q) hQ b zQ)
    (hqQ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 (schemeOverStack Q).toOver)) hQ
      (StackOver.twoFibreProductFst (𝟙 (schemeOverStack Q).toOver) j))
    (hb : b - ((1 : ℕ) : ℤ) = b - 1)
    (idQ : firstChernChowOperation (schemeOverStack Q) hQ L b zQ =
      rationalChowReindex hb (chowProperPushforward ℂ _
        (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 (schemeOverStack Q).toOver)) hQ _ hqQ
        (refinedGysin hS hQ hQ j (𝟙 (schemeOverStack Q).toOver) 1 hj b zQ)))
    (r : StackOver.Hom (schemeOverStack P) (schemeOverStack Q))
    (N : Mod((schemeOverStack P))) (iN : Inv((schemeOverStack P),N))
    (eN : Nonempty (rationalSectionPullbackTarget r.left hP.1 hQ.1 L ≅ N))
    (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hQ hP j r) hP
      (StackOver.twoFibreProductFst r j))
    (d : ℤ) (hd : d - ((1 : ℕ) : ℤ) = d - 1) (z : rationalChowGroup (schemeOverStack P).X d) :
    firstChernChowOperation (schemeOverStack P) hP N d z =
      rationalChowReindex hd (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hQ hP j r) hP _ hq
        (refinedGysin hS hQ hP j r 1 hj d z)) := by
  have : LocallyOfFiniteType Q.hom := locallyOfFiniteType_of_schemeOverStack hQ
  have : LocallyOfFiniteType P.hom := locallyOfFiniteType_of_schemeOverStack hP
  obtain ⟨g, rfl⟩ := exists_schemeOverStackMap r
  have : LocallyOfFiniteType g.left := by
    have : LocallyOfFiniteType (g.left ≫ Q.hom) := by rw [Over.w g]; infer_instance
    exact Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := Q.hom) this
  obtain ⟨n, hn, c, h₀⟩ := exists_isBivariantCap_fundamental g hQ hP sQ zQ fQ d z
  let iQ : StackOver.Hom (schemeOverStack Q) (schemeOverStack Q) := 𝟙 (schemeOverStack Q).toOver
  let iP : StackOver.Hom (schemeOverStack P) (schemeOverStack P) := 𝟙 (schemeOverStack P).toOver
  have eQ : iQ.left.IsFiberwiseEquiv := StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeOverStack Q).X
  have sq : IsTwoCartesian (schemeOverStackMap g).left iP.left iQ.left (schemeOverStackMap g).left :=
    isTwoCartesian_identities (schemeOverStackMap g)
  obtain ⟨q, sqq, h₂⟩ := h₀.refinedGysin hS hQ hQ hP j 1 hj iQ (schemeOverStackMap g)
    (Category.comp_id (show (schemeOverStack P).toOver ⟶ (schemeOverStack Q).toOver from
      schemeOverStackMap g)).symm sq Q iQ eQ (by omega)
  have h₃ := h₂.properPushforward hQ hP (twoFibreProduct_dmFiniteType hS hQ hQ j iQ)
    (twoFibreProduct_dmFiniteType hS hQ hP j (schemeOverStackMap g)) (a := iQ) (r := schemeOverStackMap g)
    (b := iP) sq Q iQ eQ (StackOver.twoFibreProductFst iQ j)
    (StackOver.twoFibreProductFst (schemeOverStackMap g) j) (isTwoCartesian_swap sqq)
    ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ hqQ hq
  have h₄ := h₃.reindex hb hd
  rw [← idQ] at h₄
  have h₅ := h₀.firstChern hQ hP L N eN
  have h₆ := h₅.unique sq h₄
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine smul_right_injective _ hn' ?_
  simp only [← map_smul, Nat.cast_smul_eq_nsmul]
  exact h₆

end HodgeAtoms.Stack
