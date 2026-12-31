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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.fundamental_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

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

/-- **The divisor formula over a smooth scheme.** The formula holds for every class on a scheme `M` with a
map to a smooth scheme `P`, for a flat family of curves over `P` whose total space is a scheme. -/
theorem divisorFormula_of_scheme {P Q W : Over S₀} {S C : StackOver S₀} {b : ℤ}
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (hQ : IsSeparatedDMFiniteType (schemeOverStack Q))
    (hS : IsSeparatedDMFiniteType S) (hW : IsSeparatedDMFiniteType (schemeOverStack W))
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
    (g : StackOver.Hom (schemeOverStack W) (schemeOverStack P))
    (π : StackOver.Hom C (schemeOverStack W)) (t : StackOver.Hom C (schemeOverStack Q))
    (sq : IsTwoCartesian t.left π.left ρ.left g.left)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (N : Mod((schemeOverStack W))) (iN : Inv((schemeOverStack W),N))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hW.1 hP.1 L ≅ N))
    (d : ℤ) (z : rationalChowGroup (schemeOverStack W).X d) :
    Formula((schemeOverStack W),C;hS,hQ,hW,hC;j,hj;π,flat,one;t;N,d,z) := by
  have : LocallyOfFiniteType P.hom := locallyOfFiniteType_of_schemeOverStack hP
  have : LocallyOfFiniteType W.hom := locallyOfFiniteType_of_schemeOverStack hW
  obtain ⟨g, rfl⟩ := exists_schemeOverStackMap g
  have : LocallyOfFiniteType g.left := by
    have : LocallyOfFiniteType (g.left ≫ P.hom) := by rw [Over.w g]; infer_instance
    exact Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := P.hom) this
  intro hq hd
  obtain ⟨n, hn, c, h₀⟩ := exists_isBivariantCap_fundamental g hP hW sP zP fP d z
  let iP : StackOver.Hom (schemeOverStack P) (schemeOverStack P) := 𝟙 (schemeOverStack P).toOver
  let iW : StackOver.Hom (schemeOverStack W) (schemeOverStack W) := 𝟙 (schemeOverStack W).toOver
  let iQ : StackOver.Hom (schemeOverStack Q) (schemeOverStack Q) := 𝟙 (schemeOverStack Q).toOver
  have eQ : iQ.left.IsFiberwiseEquiv := StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeOverStack Q).X
  have eP : iP.left.IsFiberwiseEquiv := StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeOverStack P).X
  have sqP : IsTwoCartesian (schemeOverStackMap g).left iW.left iP.left (schemeOverStackMap g).left :=
    isTwoCartesian_identities (schemeOverStackMap g)
  have h₁ := h₀.flatPullback hP hW hQ hC (a₁ := ρ) (r₁ := t) (b₁ := π) Q iQ eQ ρ π (isTwoCartesian_swap sq)
    ⟨eqToIso (congrArg (fun f : StackOver.Hom (schemeOverStack Q) (schemeOverStack P) => f.left)
      (Category.comp_id (show (schemeOverStack Q).toOver ⟶ (schemeOverStack P).toOver from ρ)))⟩
    ⟨eqToIso (congrArg (fun f : StackOver.Hom C (schemeOverStack W) => f.left)
      (Category.comp_id (show C.toOver ⟶ (schemeOverStack W).toOver from π)))⟩ fρ flat 1 oρ one
  obtain ⟨q, sqq, h₂⟩ := h₁.refinedGysin hS hQ hQ hC j 2 hj iQ t
    (Category.comp_id (show C.toOver ⟶ (schemeOverStack Q).toOver from t)).symm sq Q iQ eQ (by omega)
  have hqP : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hQ hQ j iQ) hP
      cmp((StackOver.twoFibreProductFst iQ j),ρ;(StackOver.twoFibreProduct iQ j),(schemeOverStack P)) :=
    isProper_pulledCentre hP hQ hS hP hQ ρ j hp iP ρ iQ (isTwoCartesian_swap (isTwoCartesian_identities ρ))
  have h₃ := h₂.properPushforward hP hW (twoFibreProduct_dmFiniteType hS hQ hQ j iQ)
    (twoFibreProduct_dmFiniteType hS hQ hC j t) (a := iP) (r := schemeOverStackMap g) (b := iW) sqP P iP eP
    cmp((StackOver.twoFibreProductFst iQ j),ρ;(StackOver.twoFibreProduct iQ j),(schemeOverStack P))
    cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),(schemeOverStack W))
    (isTwoCartesian_swap (isTwoCartesian_paste_top sqq sq))
    ⟨eqToIso (congrArg (fun f : StackOver.Hom (StackOver.twoFibreProduct iQ j) (schemeOverStack P) => f.left)
      (Category.comp_id (show (StackOver.twoFibreProduct iQ j).toOver ⟶ (schemeOverStack P).toOver from
        cmp((StackOver.twoFibreProductFst iQ j),ρ;(StackOver.twoFibreProduct iQ j),(schemeOverStack P)))))⟩
    ⟨eqToIso (congrArg (fun f : StackOver.Hom (StackOver.twoFibreProduct t j) (schemeOverStack W) => f.left)
      (Category.comp_id (show (StackOver.twoFibreProduct t j).toOver ⟶ (schemeOverStack W).toOver from
        cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),(schemeOverStack W)))))⟩ hqP hq
  have hb : b + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = b - 1 := by push_cast; ring
  have h₄ := h₃.reindex hb hd
  rw [push_refinedGysin_fundamental hP hQ hS sP ρ fρ oρ j hj hp zP fP zS fS hqP hb, ← idP] at h₄
  have h₅ := h₀.firstChern hP hW L N eN
  have h₆ := h₅.unique sqP h₄
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine smul_right_injective _ hn' ?_
  simp only [← map_smul, Nat.cast_smul_eq_nsmul]
  exact h₆

end HodgeAtoms.Stack
