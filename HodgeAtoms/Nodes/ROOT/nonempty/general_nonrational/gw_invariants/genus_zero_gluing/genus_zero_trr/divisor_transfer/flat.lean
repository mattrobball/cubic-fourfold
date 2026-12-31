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
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.pushforward_flat_pullback_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.ambient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern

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

/-- **Flat descent of the divisor formula.** The formula for a class on `M` follows from the formula for
its flat pullback to `M₁`, for a flat base change of the family and of the immersion, when flat
pullback from `M` to `M₁` is injective. -/
theorem divisorFormula_of_flat {T S T₁ S₁ M C M₁ C₁ : StackOver S₀}
    (hT : IsSeparatedDMFiniteType T) (hS : IsSeparatedDMFiniteType S)
    (hT₁ : IsSeparatedDMFiniteType T₁) (hS₁ : IsSeparatedDMFiniteType S₁)
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (hM₁ : IsSeparatedDMFiniteType M₁) (hC₁ : IsSeparatedDMFiniteType C₁)
    (j : StackOver.Hom S T) (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (j₁ : StackOver.Hom S₁ T₁) (hj₁ : IsStackRegularClosedImmersionOfCodimension 2 j₁.left)
    (v : StackOver.Hom T₁ T) (_ : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (_ : IsPureRelativeDimensionDMStacks v.left l) (w : StackOver.Hom S₁ S)
    (_ : IsTwoCartesian w.left j₁.left j.left v.left)
    (π : StackOver.Hom C M) (flat : IsFlatMorphismDMStacks π.left)
    (one : IsPureRelativeDimensionDMStacks π.left 1) (t : StackOver.Hom C T)
    (π₁ : StackOver.Hom C₁ M₁) (flat₁ : IsFlatMorphismDMStacks π₁.left)
    (one₁ : IsPureRelativeDimensionDMStacks π₁.left 1) (t₁ : StackOver.Hom C₁ T₁)
    (p : StackOver.Hom M₁ M) (hp : IsFlatMorphismDMStacks p.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks p.left n) (c : StackOver.Hom C₁ C)
    (_ : IsTwoCartesian c.left π₁.left π.left p.left)
    (_ : Cell(C₁,T;t₁.left.vcomp v.left,c.left.vcomp t.left))
    (N : Mod(M)) [Inv(M,N)] (N₁ : Mod(M₁)) (iN₁ : Inv(M₁,N₁))
    (_ : Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁))
    (d : ℤ) (z : rationalChowGroup M.X d)
    (_ : Function.Injective (rationalChowFlatPullback hM₁ hM p hp n hn (d - 1)))
    (_ : Formula(M₁,C₁;hS₁,hT₁,hM₁,hC₁;j₁,hj₁;π₁,flat₁,one₁;t₁;N₁,(d + (n : ℤ)),
      (rationalChowFlatPullback hM₁ hM p hp n hn d z)))
    (_ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁) hM₁
      cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁)) :
    Formula(M,C;hS,hT,hM,hC;j,hj;π,flat,one;t;N,d,z) := by
  intro hq hd
  rename_i hvflat hvpure hwcart hccart hcell hNinv heN hinj hform₁ hq₁
  have hvflat' : IsFlatMorphismDMStacks v.left := hvflat
  have hvpure' : IsPureRelativeDimensionDMStacks v.left l := hvpure
  have hwcart' : IsTwoCartesian w.left j₁.left j.left v.left := hwcart
  have hccart' : IsTwoCartesian c.left π₁.left π.left p.left := hccart
  have hcell' : Cell(C₁,T;t₁.left.vcomp v.left,c.left.vcomp t.left) := hcell
  have heN' : Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅ N₁) := heN
  have hinj' : Function.Injective (rationalChowFlatPullback hM₁ hM p hp n hn (d - 1)) := hinj
  have hq₁' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁) hM₁
      cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁) := hq₁
  have hform₁' : Formula(M₁,C₁;hS₁,hT₁,hM₁,hC₁;j₁,hj₁;π₁,flat₁,one₁;t₁;N₁,(d + (n : ℤ)),
      (rationalChowFlatPullback hM₁ hM p hp n hn d z)) := hform₁
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hccart) hp hn
  obtain ⟨q, hqflat, hqn, hqcart, hgy⟩ := refinedGysin_flat_change_of_ambient
    hS hT hS₁ hT₁ hC hC₁ j j₁ t t₁ 2 c v w hvflat l hvpure hwcart hcell hj hj₁
    hcflat n hcn (d + ((1 : ℕ) : ℤ))
  have hsqP : IsTwoCartesian q.left
      (cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁)).left
      (cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M)).left
      p.left := by
    have h1 := isTwoCartesian_swap hqcart
    have h2 := isTwoCartesian_swap hccart
    have h3 := isTwoCartesian_paste_left h2 h1 rfl rfl
    exact isTwoCartesian_swap h3
  obtain ⟨θ, hθ⟩ := hsqP.exists_lift_isEquivalence
  have hE : (StackOver.twoFibreProductLiftWithCells
      (cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M)) p q
      (cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁))
      θ).1.left.IsFiberwiseEquiv := by
    rw [StackOver.twoFibreProductLiftWithCells_left, StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    exact fun T => hθ (op T)
  have hL : rationalChowFlatPullback hM₁ hM p hp n hn (d - 1)
        (firstChernChowOperation M hM N d z) =
      rationalChowReindex (show d + (n : ℤ) - 1 = (d - 1) + (n : ℤ) by omega)
        (firstChernChowOperation M₁ hM₁ N₁ (d + (n : ℤ))
          (rationalChowFlatPullback hM₁ hM p hp n hn d z)) := by
    obtain ⟨eN'⟩ := heN
    have hfirst := firstChow_flatPullback hM₁ hM p hp n hn N d z
    have hiso := LinearMap.congr_fun
      (@firstChernChowOperation_iso ℂ _ M₁ hM₁ _ _
        (isInvertible_rationalSectionPullbackTarget p.left hM₁.1 hM.1 N inferInstance) iN₁ eN'
        (d + (n : ℤ)))
      (rationalChowFlatPullback hM₁ hM p hp n hn d z)
    have hstep : rationalChowReindex (show d + (n : ℤ) - 1 = (d - 1) + (n : ℤ) by omega)
        (firstChernChowOperation M₁ hM₁ N₁ (d + (n : ℤ))
          (rationalChowFlatPullback hM₁ hM p hp n hn d z)) =
      rationalChowFlatPullback hM₁ hM p hp n hn (d - 1)
        (firstChernChowOperation M hM N d z) := by
      have s1 := congrArg (rationalChowReindex (show d + (n : ℤ) - 1 = (d - 1) + (n : ℤ) by omega))
        hiso.symm
      have s2 := congrArg (rationalChowReindex (show d + (n : ℤ) - 1 = (d - 1) + (n : ℤ) by omega))
        hfirst
      have s3 := congrArg (rationalChowReindex (show d + (n : ℤ) - 1 = (d - 1) + (n : ℤ) by omega))
        (cast_eq_rationalChowReindex (show (d - 1) + (n : ℤ) = d + (n : ℤ) - 1 by omega)
          (rationalChowFlatPullback hM₁ hM p hp n hn (d - 1)
            (firstChernChowOperation M hM N d z)))
      have s4 := rationalChowReindex_trans_apply (show (d - 1) + (n : ℤ) = d + (n : ℤ) - 1 by omega)
        (show d + (n : ℤ) - 1 = (d - 1) + (n : ℤ) by omega)
        (rationalChowFlatPullback hM₁ hM p hp n hn (d - 1) (firstChernChowOperation M hM N d z))
      have s5 := rationalChowReindex_rfl
        (rationalChowFlatPullback hM₁ hM p hp n hn (d - 1) (firstChernChowOperation M hM N d z))
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    exact hstep.symm
  have hRstep : rationalChowFlatPullback hM₁ hM p hp n hn (d - 1)
        (rationalChowReindex hd (chowProperPushforward ℂ _
          (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
          (refinedGysin hS hT hC j t 2 hj _
            (rationalChowFlatPullback hC hM π flat 1 one d z)))) =
      rationalChowReindex
        (show (d + (n : ℤ)) + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (d - 1) + (n : ℤ) by omega)
        (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁) hM₁ _ hq₁
          (refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ _
            (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ (d + (n : ℤ))
              (rationalChowFlatPullback hM₁ hM p hp n hn d z)))) := by
    obtain ⟨cellc⟩ := hccart.twoCell
    have hsqcomm := rationalChowFlatPullback_square_comm hC₁ hM₁ hC hM π₁ c p π
      cellc.symm 1 n flat₁ one₁ hp hn hcflat hcn flat one d z
    have hgy1 := LinearMap.congr_fun hgy (rationalChowFlatPullback hC hM π flat 1 one d z)
    simp only [LinearMap.comp_apply] at hgy1
    have hgy2 := refinedGysin_reindex hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁
      (show (d + ((1 : ℕ) : ℤ)) + (n : ℤ) = (d + (n : ℤ)) + ((1 : ℕ) : ℤ) by omega)
      (show ((d + ((1 : ℕ) : ℤ)) + (n : ℤ)) - ((2 : ℕ) : ℤ) =
        ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega)
      (rationalChowFlatPullback hC₁ hC c hcflat n hcn (d + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback hC hM π flat 1 one d z))
    have hgyapp : refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ ((d + (n : ℤ)) + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ (d + (n : ℤ))
            (rationalChowFlatPullback hM₁ hM p hp n hn d z)) =
        rationalChowReindex
          (show ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ) =
            ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega)
          (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
            (twoFibreProduct_dmFiniteType hS hT hC j t) q hqflat n hqn
            ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
            (refinedGysin hS hT hC j t 2 hj (d + ((1 : ℕ) : ℤ))
              (rationalChowFlatPullback hC hM π flat 1 one d z))) := by
      calc refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ ((d + (n : ℤ)) + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ (d + (n : ℤ))
              (rationalChowFlatPullback hM₁ hM p hp n hn d z)) =
          refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ ((d + (n : ℤ)) + ((1 : ℕ) : ℤ))
            (rationalChowReindex
              (show (d + ((1 : ℕ) : ℤ)) + (n : ℤ) = (d + (n : ℤ)) + ((1 : ℕ) : ℤ) by omega)
              (rationalChowFlatPullback hC₁ hC c hcflat n hcn (d + ((1 : ℕ) : ℤ))
                (rationalChowFlatPullback hC hM π flat 1 one d z))) :=
          congrArg (refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)))
            hsqcomm
        _ = rationalChowReindex
              (show ((d + ((1 : ℕ) : ℤ)) + (n : ℤ)) - ((2 : ℕ) : ℤ) =
                ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega)
              (refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ ((d + ((1 : ℕ) : ℤ)) + (n : ℤ))
                (rationalChowFlatPullback hC₁ hC c hcflat n hcn (d + ((1 : ℕ) : ℤ))
                  (rationalChowFlatPullback hC hM π flat 1 one d z))) := hgy2
        _ = rationalChowReindex
              (show ((d + ((1 : ℕ) : ℤ)) + (n : ℤ)) - ((2 : ℕ) : ℤ) =
                ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega)
              (rationalChowReindex
                (show ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ) =
                  ((d + ((1 : ℕ) : ℤ)) + (n : ℤ)) - ((2 : ℕ) : ℤ) by omega)
                (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
                  (twoFibreProduct_dmFiniteType hS hT hC j t) q hqflat n hqn
                  ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
                  (refinedGysin hS hT hC j t 2 hj (d + ((1 : ℕ) : ℤ))
                    (rationalChowFlatPullback hC hM π flat 1 one d z)))) :=
          congrArg _ hgy1
        _ = rationalChowReindex
              (show ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ) =
                ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega)
              (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
                (twoFibreProduct_dmFiniteType hS hT hC j t) q hqflat n hqn
                ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
                (refinedGysin hS hT hC j t 2 hj (d + ((1 : ℕ) : ℤ))
                  (rationalChowFlatPullback hC hM π flat 1 one d z))) :=
          rationalChowReindex_trans_apply _ _ _
    have hqre : rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
          (twoFibreProduct_dmFiniteType hS hT hC j t) q hqflat n hqn
          ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
          (refinedGysin hS hT hC j t 2 hj (d + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hC hM π flat 1 one d z)) =
        rationalChowReindex
          (show ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) =
            ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ) by omega)
          (refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ ((d + (n : ℤ)) + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ (d + (n : ℤ))
              (rationalChowFlatPullback hM₁ hM p hp n hn d z))) := by
      rw [hgyapp, rationalChowReindex_trans_apply]
      exact (rationalChowReindex_rfl _).symm
    have hsq := pushforward_flatPullback_of_square hM hM₁
      (twoFibreProduct_dmFiniteType hS hT hC j t) (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
      hM₁
      (cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M)) hq
      p hp n hn q hqflat hqn
      (cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁)) hq₁
      θ hE (𝟙 M₁.toOver) (dmStackProperIdentity M₁ hM₁)
      (cmp((StackOver.twoFibreProductFst t₁ j₁),π₁;(StackOver.twoFibreProduct t₁ j₁),M₁)) hq₁
      (Category.comp_id _) _
      (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z))
    have hid := LinearMap.congr_fun
      (chowProperPushforward_id ℂ (((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ)) hM₁).2
      (rationalChowFlatPullback hM₁ hM p hp n hn ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
        (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
          (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z))))
    have hpush : rationalChowFlatPullback hM₁ hM p hp n hn ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
          (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
            (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z))) =
        chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁) hM₁ _ hq₁
          (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
            (twoFibreProduct_dmFiniteType hS hT hC j t) q hqflat n hqn
            ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
            (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z))) :=
      hid.symm.trans hsq
    have hpush2 : chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
          hM₁ _ hq₁
          (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁)
            (twoFibreProduct_dmFiniteType hS hT hC j t) q hqflat n hqn
            ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
            (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z))) =
        rationalChowReindex
          (show ((d + (n : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) =
            ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ) by omega)
          (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS₁ hT₁ hC₁ j₁ t₁) hM₁ _ hq₁
            (refinedGysin hS₁ hT₁ hC₁ j₁ t₁ 2 hj₁ _
              (rationalChowFlatPullback hC₁ hM₁ π₁ flat₁ 1 one₁ (d + (n : ℤ))
                (rationalChowFlatPullback hM₁ hM p hp n hn d z)))) := by
      rw [hqre, ← rationalChowReindex_properPushforward]
    have hdeg := rationalChowFlatPullback_degree_transport hM₁ hM p hp n hn hd
      (show ((d + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) + (n : ℤ) = (d - 1) + (n : ℤ) by omega)
      (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hT hC j t) hM _ hq
        (refinedGysin hS hT hC j t 2 hj _ (rationalChowFlatPullback hC hM π flat 1 one d z)))
    rw [hdeg, hpush, hpush2]
    exact (rationalChowReindex_trans_apply _ _ _).trans (rationalChowReindex_eq_proof _ _ _)
  have hform := hform₁ hq₁ (show (d + (n : ℤ)) + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) =
    (d + (n : ℤ)) - 1 by omega)
  apply hinj
  rw [hL, hform, hRstep, rationalChowReindex_trans_apply]

end HodgeAtoms.Stack
