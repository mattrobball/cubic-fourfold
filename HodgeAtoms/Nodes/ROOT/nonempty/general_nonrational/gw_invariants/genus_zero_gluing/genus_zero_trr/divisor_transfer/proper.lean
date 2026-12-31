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
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.pushforward_flat_pullback_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_two_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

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

/-- **Proper images and the divisor formula.** The formula for a class on `M₁` gives the formula for its
image under a proper map `M₁ ⟶ M`. -/
theorem divisorFormula_of_proper {T S M C M₁ C₁ : StackOver S₀}
    (hT : IsSeparatedDMFiniteType T) (hS : IsSeparatedDMFiniteType S)
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (hM₁ : IsSeparatedDMFiniteType M₁) (hC₁ : IsSeparatedDMFiniteType C₁)
    (j : StackOver.Hom S T) (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (π : StackOver.Hom C M) (flat : IsFlatMorphismDMStacks π.left)
    (one : IsPureRelativeDimensionDMStacks π.left 1) (t : StackOver.Hom C T)
    (π₁ : StackOver.Hom C₁ M₁) (flat₁ : IsFlatMorphismDMStacks π₁.left)
    (one₁ : IsPureRelativeDimensionDMStacks π₁.left 1) (t₁ : StackOver.Hom C₁ T)
    (p : StackOver.Hom M₁ M) (hp : IsProperMorphismDMStacks hM₁ hM p) (c : StackOver.Hom C₁ C)
    (_ : IsTwoCartesian c.left π₁.left π.left p.left)
    (_ : Cell(C₁,T;t₁.left,c.left.vcomp t.left))
    (N : Mod(M)) [Inv(M,N)] (N₁ : Mod(M₁)) (iN₁ : Inv(M₁,N₁))
    (_ : Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁))
    (d : ℤ) (z : rationalChowGroup M₁.X d)
    (_ : Formula(M₁,C₁;hS,hT,hM₁,hC₁;j,hj;π₁,flat₁,one₁;t₁;N₁,d,z))
    (_ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁
      cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁)) :
    Formula(M,C;hS,hT,hM,hC;j,hj;π,flat,one;t;N,d,(chowProperPushforward ℂ d hM₁ hM p hp z)) := by
  intro hq hd
  have hsqC : IsTwoCartesian c.left π₁.left π.left p.left := by assumption
  have hcell : Cell(C₁,T;t₁.left,c.left.vcomp t.left) := by assumption
  have eN₁ : Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁) := by assumption
  have hform : Formula(M₁,C₁;hS,hT,hM₁,hC₁;j,hj;π₁,flat₁,one₁;t₁;N₁,d,z) := by assumption
  have hp₁ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁
      cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁) := by assumption
  -- `c` is proper, as a base change of the proper map `p`.
  have hc : IsProperMorphismDMStacks hC₁ hC c :=
    isProperMorphismDMStacks_of_isTwoCartesian hM₁ hM hC₁ hC hp (isTwoCartesian_swap hsqC)
  -- Base change: the flat pullback of `p_* z` to `C` is `c_*` of the pullback to `C₁`.
  have hA : rationalChowFlatPullback hC hM π flat 1 one d
        (chowProperPushforward ℂ d hM₁ hM p hp z) =
      chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ)) hC₁ hC c hc
        (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ d z) := by
    obtain ⟨Q, hapex, hfst, hsnd⟩ := isTwoCartesian_swap hsqC
    have hE : (StackOver.twoFibreProductLiftWithCells p π π₁ c
        (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm).1.left.IsFiberwiseEquiv := by
      rw [StackOver.twoFibreProductLiftWithCells_left, StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      exact twoCartesianSquareAt_lift_app_isEquivalence Q π₁.left c.left hapex hfst hsnd (.mk (op T))
    have hidC : IsProperMorphismDMStacks hC hC (𝟙 (StackOver.toOver C)) :=
      dmStackProperIdentity C hC
    have hsq2 := pushforward_flatPullback_of_square hM hC hM₁ hC₁ hC p hp π flat 1 one π₁ flat₁ one₁
      c hc (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm hE
      ((show StackOver.toOver C ⟶ StackOver.toOver C from 𝟙 (StackOver.toOver C)) : StackOver.Hom C C)
      hidC c hc (by simp) d z
    have hid := LinearMap.congr_fun (chowProperPushforward_id ℂ (d + ((1 : ℕ) : ℤ)) hC).2
      (rationalChowFlatPullback hC hM π flat 1 one d (chowProperPushforward ℂ d hM₁ hM p hp z))
    simp only [LinearMap.id_apply] at hid
    rw [← hid]
    exact hsq2
  -- Refined Gysin along `c`: pushforward on test stacks commutes with refined Gysin.
  obtain ⟨qc, hqc, hsqc, hB⟩ := refinedGysin_proper hS hT hC hC₁ j t 2 hj c hc (d + ((1 : ℕ) : ℤ))
  have hB' := LinearMap.congr_fun hB (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ d z)
  -- Transport refined Gysin along the 2-isomorphism `t₁ ≅ c ≫ t`.
  obtain ⟨θcell⟩ := hcell
  obtain ⟨qiso, hqiso, -, hsqiso, -, hCeq⟩ := refinedGysin_twoIso hS hT hC₁ j j
    ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) t₁ 2 hj hj (Iso.refl _) θcell.symm
  have hC' := LinearMap.congr_fun (hCeq (d + ((1 : ℕ) : ℤ)))
    (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ d z)
  simp only [LinearMap.comp_apply] at hB' hC'
  -- The two composites from the centre over `C₁` to `M` agree.
  have hcomp : ∀ (w : rationalChowGroup
        (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).X
        (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))),
      chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))
          (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
          (chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))
            (twoFibreProduct_dmFiniteType hS hT hC₁ j
              ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T))
            (twoFibreProduct_dmFiniteType hS hT hC j t) qc hqc w) =
        chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) hM₁ hM p hp
          (chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))
            (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁ _ hp₁
            (chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))
              (twoFibreProduct_dmFiniteType hS hT hC₁ j
                ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T))
              (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) qiso hqiso w)) := by
    intro w
    obtain ⟨θsq⟩ := nonempty_iso_of_isTwoCartesian hsqC
    obtain ⟨e1⟩ := nonempty_iso_of_isTwoCartesian hsqc
    obtain ⟨e3⟩ := nonempty_iso_of_isTwoCartesian hsqiso
    have e1i := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso
      (twoFibreProduct_dmFiniteType hS hT hC₁ j
        ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T))
      (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁ qiso
      cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁)
      cmp(qiso,cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁);
        (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M₁)
      hqiso hp₁ (dmStackProperComposition _ _ _ qiso _ hqiso hp₁) ⟨Iso.refl _⟩ _) w
    have e2i := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso
      (twoFibreProduct_dmFiniteType hS hT hC₁ j
        ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T))
      hM₁ hM
      cmp(qiso,cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁);
        (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M₁)
      p
      cmp(cmp(qiso,cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁);
          (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M₁),p;
        (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M)
      (dmStackProperComposition _ _ _ qiso _ hqiso hp₁) hp
      (dmStackProperComposition _ _ _ _ p (dmStackProperComposition _ _ _ qiso _ hqiso hp₁) hp)
      ⟨Iso.refl _⟩ _) w
    have hiso : Nonempty (@Iso ((StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (qc.left ≫ cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M).left)
        cmp(cmp(qiso,cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁);(StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M₁),p;(StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M).left) := by
          have s0 : @Iso _ Pseudofunctor.StrongTrans.homCategory (qc.left ≫ ((StackOver.twoFibreProductFst t j).left ≫ π.left)) ((qc.left ≫ (StackOver.twoFibreProductFst t j).left) ≫ π.left) :=
            (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ qc.left (StackOver.twoFibreProductFst t j).left π.left).symm
          have s1 : @Iso _ Pseudofunctor.StrongTrans.homCategory ((qc.left ≫ (StackOver.twoFibreProductFst t j).left) ≫ π.left) (((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ c.left) ≫ π.left) :=
            @Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ e1 π.left
          have s2 : @Iso _ Pseudofunctor.StrongTrans.homCategory (((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ c.left) ≫ π.left) ((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ (c.left ≫ π.left)) :=
            @Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ (StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left c.left π.left
          have s3 : @Iso _ Pseudofunctor.StrongTrans.homCategory ((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ (c.left ≫ π.left)) ((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ (π₁.left ≫ p.left)) :=
            @Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ (StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left _ _ θsq
          have s4 : @Iso _ Pseudofunctor.StrongTrans.homCategory ((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ (π₁.left ≫ p.left)) (((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ π₁.left) ≫ p.left) :=
            (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ (StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left π₁.left p.left).symm
          have s5 : @Iso _ Pseudofunctor.StrongTrans.homCategory (((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ π₁.left) ≫ p.left) ((((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ 𝟙 C₁.X.toSchPseudofunctor) ≫ π₁.left) ≫ p.left) :=
            (@Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ (@Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ (@Bicategory.rightUnitor SchPseudofunctor.{0} _ _ _ (StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left) π₁.left) p.left).symm
          have s6 : @Iso _ Pseudofunctor.StrongTrans.homCategory ((((StackOver.twoFibreProductFst ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j).left ≫ 𝟙 C₁.X.toSchPseudofunctor) ≫ π₁.left) ≫ p.left) (((qiso.left ≫ (StackOver.twoFibreProductFst t₁ j).left) ≫ π₁.left) ≫ p.left) :=
            (@Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ (@Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ e3 π₁.left) p.left).symm
          have s7 : @Iso _ Pseudofunctor.StrongTrans.homCategory (((qiso.left ≫ (StackOver.twoFibreProductFst t₁ j).left) ≫ π₁.left) ≫ p.left) ((qiso.left ≫ ((StackOver.twoFibreProductFst t₁ j).left ≫ π₁.left)) ≫ p.left) :=
            @Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ qiso.left (StackOver.twoFibreProductFst t₁ j).left π₁.left) p.left
          exact ⟨s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))))⟩
    have e3i := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso
      (twoFibreProduct_dmFiniteType hS hT hC₁ j
        ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T))
      (twoFibreProduct_dmFiniteType hS hT hC j t) hM qc
      cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M)
      cmp(cmp(qiso,cmp((StackOver.twoFibreProductFst t₁ j),π₁;(StackOver.twoFibreProduct t₁ j),M₁);
          (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M₁),p;
        (StackOver.twoFibreProduct ((show C₁.toOver ⟶ T.toOver from c ≫ t) : StackOver.Hom C₁ T) j),M)
      hqc hq
      (dmStackProperComposition _ _ _ _ p (dmStackProperComposition _ _ _ qiso _ hqiso hp₁) hp)
hiso _) w
    simp only [LinearMap.comp_apply] at e1i e2i e3i
    rw [← e3i, e2i, e1i]
  -- The assumed formula on `M₁`, and the projection formula for `p`.
  have hform' := hform hp₁ hd
  obtain ⟨eN⟩ := eN₁
  have hproj : chowProperPushforward ℂ (d - 1) hM₁ hM p hp
        ((@firstChernChowOperation ℂ _ M₁ hM₁ _
          (isInvertible_rationalSectionPullbackTarget p.left hM₁.1 hM.1 N inferInstance) d) z) =
      firstChernChowOperation M hM N d (chowProperPushforward ℂ d hM₁ hM p hp z) :=
    (firstChow_properPushforward hM₁ hM p hp N d z).symm
  have hisoN : (@firstChernChowOperation ℂ _ M₁ hM₁ _
        (isInvertible_rationalSectionPullbackTarget p.left hM₁.1 hM.1 N inferInstance) d) =
      (@firstChernChowOperation ℂ _ M₁ hM₁ N₁ iN₁ d) :=
    @firstChernChowOperation_iso ℂ _ M₁ hM₁ _ N₁
      (isInvertible_rationalSectionPullbackTarget p.left hM₁.1 hM.1 N inferInstance) iN₁ eN d
  calc firstChernChowOperation M hM N d (chowProperPushforward ℂ d hM₁ hM p hp z)
      = chowProperPushforward ℂ (d - 1) hM₁ hM p hp (firstChernChowOperation M₁ hM₁ N₁ d z) := by
        rw [← hproj, LinearMap.congr_fun hisoN z]
    _ = chowProperPushforward ℂ (d - 1) hM₁ hM p hp
          (rationalChowReindex hd (chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))
            (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁ _ hp₁
            (refinedGysin hS hT hC₁ j t₁ 2 hj (d + ((1 : ℕ) : ℤ))
              (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ d z)))) := by
        rw [hform']
    _ = rationalChowReindex hd (chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) hM₁ hM p hp
          (chowProperPushforward ℂ (d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))
            (twoFibreProduct_dmFiniteType hS hT hC₁ j t₁) hM₁ _ hp₁
            (refinedGysin hS hT hC₁ j t₁ 2 hj (d + ((1 : ℕ) : ℤ))
              (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ d z)))) :=
        chowProperPushforward_reindex hM₁ hM p hp hd _
    _ = rationalChowReindex hd (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
          (refinedGysin hS hT hC j t 2 hj (d + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hC hM π flat 1 one d
              (chowProperPushforward ℂ d hM₁ hM p hp z)))) := by
        rw [← hC', ← hcomp, ← hB', ← hA]

end HodgeAtoms.Stack
