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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.gysin_flat
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_chow_pushforward_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.fundamental_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.fundamental_push_dimension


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
local instance fundamentalPushStrongTransCategory {X Y : SchPseudofunctor.{0}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- For a flat family `ρ : Q ⟶ P` of curves over a smooth scheme and a regular closed immersion `j : S ⟶ Q` of
codimension two, proper over `P`, the image of the refined intersection of the pullback of the fundamental class of
`P` with `j` is the image of the fundamental class of `S`. -/
theorem push_refinedGysin_fundamental {P Q S : StackOver S₀} {b : ℤ} (hP : IsSeparatedDMFiniteType P)
    (hQ : IsSeparatedDMFiniteType Q) (hS : IsSeparatedDMFiniteType S) (_ : SmoothAlgebraicStackOfDimension P b)
    (ρ : StackOver.Hom Q P) (flat : IsFlatMorphismDMStacks ρ.left) (one : IsPureRelativeDimensionDMStacks ρ.left 1)
    (j : StackOver.Hom S Q) (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (hp : IsProperMorphismDMStacks hS hP cmp(j,ρ;S,P))
    (zP : rationalChowGroup P.X b) (_ : IsFundamentalRationalClass P hP b zP)
    (zS : rationalChowGroup S.X (b - 1)) (_ : IsFundamentalRationalClass S hS (b - 1) zS)
    (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hP
      cmp((StackOver.twoFibreProductFst (𝟙 Q.toOver) j),ρ;(StackOver.twoFibreProduct (𝟙 Q.toOver) j),P))
    (hd : b + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = b - 1) :
    rationalChowReindex hd (chowProperPushforward ℂ _ (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hP _ hq
      (refinedGysin hS hQ hQ j (𝟙 Q.toOver) 2 hj _ (rationalChowFlatPullback hQ hP ρ flat 1 one b zP))) =
      chowProperPushforward ℂ (b - 1) hS hP _ hp zS := by
  have hsm : SmoothAlgebraicStackOfDimension P b := ‹_›
  have hfundP : IsFundamentalRationalClass P hP b zP := ‹_›
  have hfundS : IsFundamentalRationalClass S hS (b - 1) zS := ‹_›
  by_cases hn : 0 ≤ b + ((1 : ℕ) : ℤ)
  · have htopIso : ∀ {X : StackOver S₀},
        IsIso (ClosedSubstack.inclusionOver X (ClosedSubstack.top X.X)).left :=
      fun {X} => ClosedSubstack.isIso_inclusionOver_left_of_forall X _ (fun T w => by
        rw [ClosedSubstack.top_objects_prop]; trivial)
    have hch : ∀ {X : StackOver S₀},
        (top_isClosedSubstack X.X).choose = ClosedSubstack.top X.X := fun {X} => by
      apply ClosedSubstack.ext
      apply congrArg Pseudofunctor.ObjectProperty.mk
      funext T x
      apply propext
      rw [(top_isClosedSubstack X.X).choose_spec, ClosedSubstack.top_objects_prop]
      exact Iff.rfl
    have hdimQ : ∀ y : GeometricPoint Q.X, HasDimensionAt Q y (b + ((1 : ℕ) : ℤ)) := by
      intro y
      have hz : HasDimensionAt P ⟨y.K, y.point.vcomp ρ.left⟩ b := hsm.2.2 _
      have hchart : ∀ A : SmoothAtlas P.X.toSchPseudofunctor, ∃ (V : Scheme.{0})
          (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack ρ.left A.map)),
          IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p ∧
          Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
            (Y := yoneda.obj A.U) (p.vcomp
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} ρ.left A.map)))) ∧
          PureRelativeDimension 1 (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
            (Y := yoneda.obj A.U) (p.vcomp
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} ρ.left A.map)))) := by
        intro A
        obtain ⟨⟨V, p, hpe, hps⟩, hpure'⟩ := one A.U A.map
        exact ⟨V, p, hpe, hps, flat A.U A.map V p hpe hps, hpure' V p hpe hps⟩
      exact hasDimensionAt_add_of_flat_charts hQ hP ρ.left 1 hchart ⟨eqToIso ρ.w⟩ y hz
    have hflatQ : rationalChowFlatPullback hQ hP ρ flat 1 one b zP =
        closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top Q.X)
          (b + ((1 : ℕ) : ℤ)) :=
      flatPullbackFundamentalClass_of_isIsoClosedSubstack hP hQ ρ flat one _ htopIso zP hfundP
    have hgysin : refinedGysin hS hQ hQ j (𝟙 Q.toOver) 2 hj (b + ((1 : ℕ) : ℤ))
        (closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top Q.X)
          (b + ((1 : ℕ) : ℤ))) =
        closedSubstackFundamentalChowClass (StackOver.twoFibreProduct (𝟙 Q.toOver) j)
          (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) (ClosedSubstack.top _)
          ((b + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) :=
      refinedGysin_id_fundamentalClass hS hQ j 2 hj _ hn hdimQ
    have hsndf : (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j).left.IsFiberwiseEquiv := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      haveI : ((Over.Hom.left (𝟙 Q.toOver)).app ⟨op T⟩).toFunctor.IsEquivalence := by
        change CategoryTheory.Functor.IsEquivalence (CategoryTheory.Functor.id _)
        infer_instance
      change ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left (𝟙 Q.toOver)) j.left).app
        ⟨op T⟩).toFunctor.IsEquivalence
      infer_instance
    have hsndp : IsProperMorphismDMStacks
        (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hS
        (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j) :=
      (equiv_isProper_flat_pureDimensionZero _ hS _ hsndf).1
    have hpushS : chowProperPushforward ℂ (b - 1)
        (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hS
        (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j) hsndp
        (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct (𝟙 Q.toOver) j)
          (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) (ClosedSubstack.top _)
          (b - 1)) =
        closedSubstackFundamentalChowClass S hS (ClosedSubstack.top S.X) (b - 1) := by
      rw [← hch (X := StackOver.twoFibreProduct (𝟙 Q.toOver) j), ← hch (X := S)]
      exact closedSubstackFundamentalChow_pushforward_iso _ hS _ hsndp hsndf (b - 1)
    have hfundTopS : IsFundamentalRationalClass S hS (b - 1)
        (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top S.X) (b - 1)) :=
      ⟨ClosedSubstack.top S.X, htopIso,
        (closedSubstackFundamentalCycle_existsUnique S hS _ (b - 1)).exists.choose_spec, rfl⟩
    have hzSeq : closedSubstackFundamentalChowClass S hS (ClosedSubstack.top S.X) (b - 1) = zS :=
      hfundTopS.unique hfundS
    have hiso : Nonempty (((show (StackOver.twoFibreProduct (𝟙 Q.toOver) j).X.toSchPseudofunctor ⟶
          S.X.toSchPseudofunctor from
          (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j).left) ≫
        (show S.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from cmp(j,ρ;S,P).left)) ≅
        (show (StackOver.twoFibreProduct (𝟙 Q.toOver) j).X.toSchPseudofunctor ⟶
          P.X.toSchPseudofunctor from
          cmp((StackOver.twoFibreProductFst (𝟙 Q.toOver) j),ρ;
            (StackOver.twoFibreProduct (𝟙 Q.toOver) j),P).left)) := by
      refine ⟨?_⟩
      show ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left (𝟙 Q.toOver)) j.left) ≫
          (j.left ≫ ρ.left)) ≅
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} (Over.Hom.left (𝟙 Q.toOver)) j.left) ≫ ρ.left)
      exact (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso (Over.Hom.left (𝟙 Q.toOver)) j.left).symm ρ.left ≪≫
        (Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso _
            (λ_ (show Q.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from ρ.left)))
    have hcomp : chowProperPushforward ℂ (b - 1)
        (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hP
        cmp((StackOver.twoFibreProductFst (𝟙 Q.toOver) j),ρ;
          (StackOver.twoFibreProduct (𝟙 Q.toOver) j),P) hq
        (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct (𝟙 Q.toOver) j)
          (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) (ClosedSubstack.top _)
          (b - 1)) =
        chowProperPushforward ℂ (b - 1) hS hP cmp(j,ρ;S,P) hp
          (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top S.X) (b - 1)) := by
      have h := chowProperPushforward_comp_eq_of_iso
        (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hS hP
        (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j) cmp(j,ρ;S,P)
        cmp((StackOver.twoFibreProductFst (𝟙 Q.toOver) j),ρ;
          (StackOver.twoFibreProduct (𝟙 Q.toOver) j),P)
        hsndp hp hq hiso (b - 1)
      rw [h]
      simp only [LinearMap.comp_apply]
      rw [hpushS]
    rw [hflatQ, hgysin]
    rw [← chowProperPushforward_reindex _ _ _ hq hd]
    rw [closedSubstackFundamentalChowClass_reindex _ _ hd, hcomp, hzSeq]
  · have hb : b < 0 := by omega
    have hzP0 : zP = 0 := by
      obtain ⟨W, _, _, hzP⟩ := hfundP
      rw [hzP]
      exact closedSubstackFundamentalChowClass_eq_zero_of_forall_dimension_ne P hP W b
        (fun Z _ hd0 => by omega)
    have hzS0 : zS = 0 := by
      obtain ⟨W, _, _, hzS⟩ := hfundS
      rw [hzS]
      exact closedSubstackFundamentalChowClass_eq_zero_of_forall_dimension_ne S hS W (b - 1)
        (fun Z _ hd0 => by omega)
    simp only [hzP0, hzS0, map_zero]

end HodgeAtoms.Stack
