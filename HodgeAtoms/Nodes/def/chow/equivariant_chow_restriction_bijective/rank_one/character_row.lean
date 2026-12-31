module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.character_bundle
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_line
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.zero_closed
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
local notation "split" => Iso.symm (splitTorusOverSpecIso ℂ (ULift (Fin 1)))
local notation "χ₀" => (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))
local notation "Pt" => equivariantChowPoint (k := ℂ) 1

/-- For the one-dimensional torus there are a stack `Sec` over its classifying stack and a point
`t₀` of the classifying stack that pulls every torsor back to its total space, such that for every
map `q` from a separated Deligne–Mumford stack `Y` of finite type to the classifying stack: the base
change `U` of `Sec` along `q` maps to the classifying stack through `t₀`; flat pullback from `Y` to
`U` is onto, and its kernel is the image of the first Chern class of the line given by the
generating character. -/
theorem exists_characterRow :
    ∃ (Sec : StackOver S) (σ : StackInGroupoids.Hom Sec.X (BT).X)
      (t₀ : StackInGroupoids.Hom (schemeStack S) (BT).X),
      (∀ {B : Over S} (P : QuotientStackObj (T).X (Over.mk (𝟙 S)) B)
        (c : StackInGroupoids.Hom (schemeStack B.left) (BT).X),
        Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (BT).X.toSchPseudofunctor.obj ⟨op B.left⟩ from SliceExtension.mk B.hom P)) →
        IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t₀ c) ∧
      ∀ (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y) (q : StackOver.Hom Y BT)
        [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left
            (torusCharacterLine split χ₀)))],
        ∃ (U : StackOver S) (π : StackOver.Hom U Y) (u : StackInGroupoids.Hom U.X Sec.X)
          (a : StackInGroupoids.Hom U.X (schemeStack S))
          (hU : IsSeparatedDMFiniteType U) (hπ : IsFlatMorphismDMStacks π.left)
          (dπ : IsPureRelativeDimensionDMStacks π.left 1),
          IsTwoCartesian u π.left σ q.left ∧
          Nonempty (@Iso (U.X.toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory (π.left.vcomp q.left) (a.vcomp t₀)) ∧
          ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hU hY π hπ 1 dπ (n - 1)) ∧
            ∀ x : rationalChowGroup Y.X (n - 1),
              rationalChowFlatPullback hU hY π hπ 1 dπ (n - 1) x = 0 ↔
                ∃ y : rationalChowGroup Y.X n,
                  firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale
                    (stackFiniteLocallyFree_pullback q.left (torusCharacterLine split χ₀))) n y =
                    x := by
  obtain ⟨t₀, j, ht₀, hj, ⟨i₀⟩, hcov⟩ := exists_characterLine_quotient_point
  let L := equivariantChowCharacterTotSpace Pt χ₀
  let QL := stackActionQuotient T L.stack L.action
  let zero := equivariantChowCharacterTotSpaceZero Pt χ₀
  let zQ : StackOver.Hom (stackActionQuotient T (Pt).stack (Pt).action) QL :=
    stackActionQuotientMap T (Pt).stack L.stack (Pt).action L.action zero
  let fL := (stackActionQuotientForget T L.stack L.action).left
  have hzc : Stack.IsClosedImmersion zQ.left :=
    isClosedImmersion_equivariantQuotientMap zero (isClosedImmersion_characterTotSpaceZero Pt χ₀)
  obtain ⟨Z, eZ, heZ, hcZ, hZ⟩ := closedSubstack_of_stackClosedImmersion zQ hzc
  let jS := (Z.openComplement QL).2.left
  refine ⟨(Z.openComplement QL).1, jS.vcomp fL, t₀, ht₀, fun Y hY q hN => ?_⟩
  obtain ⟨V, U, hV, v, m, π, u, hU, hπ, dπ, ⟨c⟩, sq, row⟩ :=
    exists_characterRow_of_zero χ₀ Z hZ Y hY q
  have hS : ∀ y, stackPointsMap jS y ∈ Set.range (stackPointsMap j) := by
    intro y
    have h1 : stackPointsMap jS y ∈ (Set.range (stackPointsMap (Z.inclusionOver QL).left))ᶜ := by
      rw [← range_openComplement_eq QL Z]
      exact ⟨y, rfl⟩
    refine (hcov (stackPointsMap jS y)).resolve_left ?_
    rintro ⟨x, hx⟩
    refine h1 ⟨stackPointsMap eZ.left x, ?_⟩
    exact (stackPointsMap_vcomp_apply eZ.left (Z.inclusionOver QL).left x).symm.trans
      ((congrFun (congrArg stackPointsMap (congrArg CommaMorphism.left hcZ)) x).trans hx)
  obtain ⟨a, ⟨ca⟩⟩ := exists_lift_through_open hV v m j hj (fun x => by
    have h := congrFun (stackPointsMap_eq_of_nonempty_iso ⟨c⟩) x
    have h' := (stackPointsMap_vcomp_apply u jS x).symm.trans
      (h.trans (stackPointsMap_vcomp_apply v.left m x))
    exact h' ▸ hS (stackPointsMap u x))
  obtain ⟨cq⟩ := sq.twoCell
  refine ⟨U, π, u, a, hU, hπ, dπ, sq, ⟨?_⟩, row⟩
  exact cq.symm ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) u jS fL).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (c ≪≫ ca.symm) fL ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) a j fL ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a i₀

end HodgeAtoms.Stack
