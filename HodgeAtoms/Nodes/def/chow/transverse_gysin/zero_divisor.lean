module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_locus
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.section_agreement
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option autoImplicit false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The value of a map of stacks at an object. -/
local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x
/-- The global sections of a bundle on a stack. -/
local notation "Γ(" E ")" => Functor.sections (PresheafOfModules.presheaf (SheafOfModules.val
  (StackFiniteLocallyFreeModule.carrier E)) ⋙ CategoryTheory.forget AddCommGrpCat)

/-- A section of a bundle pulls back along a map of stacks, with the expected zeros. -/
theorem exists_pullback_section {Y X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom Y X)
    (E : StackFiniteLocallyFreeModule X) (s : Γ(E)) :
    ∃ t : Γ(stackFiniteLocallyFree_pullback p E), ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      t.1 (op y) = (0 : (stackFiniteLocallyFree_pullback p E).carrier.val.obj (op y)) ↔
        s.1 (op ((map p).obj y)) = (0 : E.carrier.val.obj (op ((map p).obj y))) := by
  have key : ∀ (M : PresheafOfModules _), M = (PresheafOfModules.pushforward₀ (map p) _).obj E.carrier.val →
      ∃ t : (M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections,
        ∀ y : Y.toSchPseudofunctor.CoGrothendieck, t.1 (op y) = (0 : M.obj (op y)) ↔
          s.1 (op ((map p).obj y)) = (0 : E.carrier.val.obj (op ((map p).obj y))) := by
    rintro _ rfl
    exact ⟨⟨fun y => s.1 ((map p).op.obj y), fun f => s.2 ((map p).op.map f)⟩, fun y => Iff.rfl⟩
  exact key _ (stackFiniteLocallyFree_pullback_carrier_val p E)

/-- The image of the fundamental class does not depend on how the degree is written. -/
theorem cast_push_fundamentalClass {S U : StackOver S₀} (hS : IsSeparatedDMFiniteType S)
    (hU : IsSeparatedDMFiniteType U) (v : StackOver.Hom S U) (hv : IsProperMorphismDMStacks hS hU v) {a c : ℤ}
    (h : a = c) (h' : rationalChowGroup U.X a = rationalChowGroup U.X c) :
    cast h' (chowProperPushforward ℂ a hS hU v hv
        (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top _) a)) =
      chowProperPushforward ℂ c hS hU v hv (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top _) c) := by
  subst h
  rfl

/-- **The first Chern class of a line with a section, outside codimension two.** Let `v` be a proper map from a
smooth stack `S` of dimension `b - 1` to a smooth stack `B` of dimension `b`, and `s` a section of a line bundle `E`
on `B`. Suppose that away from a closed substack `R` with no classes of dimension `b - 1` the map `v` is a closed
immersion onto the zero locus of `s`. Then the first Chern class of `E` capped with the fundamental class of `B` is
the image of the fundamental class of `S`. -/
theorem firstChern_eq_push_of_section {B S : StackOver S₀} {b : ℤ} (hB : IsSeparatedDMFiniteType B)
    (hS : IsSeparatedDMFiniteType S) (dB : SmoothAlgebraicStackOfDimension B b)
    (dS : SmoothAlgebraicStackOfDimension S (b - 1)) (v : StackOver.Hom S B) (hv : IsProperMorphismDMStacks hS hB v)
    (E : StackFiniteLocallyFreeModule B.X)
    (hE : ∀ (x : B.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = 1) (s : Γ(E))
    (L : SheafOfModules.{1} (structureSheaf B.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf B.X.toSchPseudofunctor) L]
    (e : stackFiniteLocallyFree_toEtale E ≅ L) (R : ClosedSubstack B.X)
    (hR : Subsingleton (rationalChowGroup (R.toStackOver B).X (b - 1)))
    (hc : IsClosedImmersion (StackOver.twoFibreProductFst (R.openComplement B).2 v).left)
    (hs : ∀ (T : Scheme.{0}) (x : (R.openComplement B).1.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ val((R.openComplement B).2.left,T,x))) ↔
        s.1 (op ((map (R.openComplement B).2.left).obj ⟨T, x⟩)) =
          (0 : E.carrier.val.obj (op ((map (R.openComplement B).2.left).obj ⟨T, x⟩))))
    (zB : rationalChowGroup B.X b) (fB : IsFundamentalRationalClass B hB b zB) (zS : rationalChowGroup S.X (b - 1))
    (fS : IsFundamentalRationalClass S hS (b - 1) zS) :
    firstChernChowOperation B hB L b zB = chowProperPushforward ℂ (b - 1) hS hB v hv zS := by
  by_cases hb : 0 ≤ b
  swap
  · exact (rationalChowGroup_subsingleton_of_neg B.X (b - 1) (by omega)).elim _ _
  refine ((chernOperationsDMStacks_rank_one B hB E hE L e b zB).1.symm).trans ?_
  let j := (R.openComplement B).2
  let U := (R.openComplement B).1
  have jo : representableOpenImmersion B.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left :=
    chowLocalizationOpenComplementRepresentable B R
  obtain ⟨hZ, hU, hi, -⟩ := chowLocalizationSequence B R hB
  obtain ⟨jf, j₀⟩ := representableOpenImmersion_flat_pure_zero _ jo
  let P := StackOver.twoFibreProduct j v
  let v' : StackOver.Hom P U := StackOver.twoFibreProductFst j v
  let j' : StackOver.Hom P S := StackOver.twoFibreProductSnd j v
  have sq : IsTwoCartesian j'.left v'.left v.left j.left := isTwoCartesian_swap (twoFibreProduct_cartesian j v)
  have hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hS hB hU v j
  have jo' : representableOpenImmersion S.X.toSchPseudofunctor P.X.toSchPseudofunctor j'.left :=
    representableOpenImmersion_of_twoCartesian sq jo
  obtain ⟨jf', j₀'⟩ := representableOpenImmersion_flat_pure_zero _ jo'
  have hv' : IsProperMorphismDMStacks hP hU v' := isProperMorphismDMStacks_of_isClosedImmersion hP hU v' hc
  have dU : SmoothAlgebraicStackOfDimension U b := smoothAlgebraicStackOfDimension_of_representableEtale j.left
    ⟨eqToIso (Over.w j)⟩ (isRepresentableWith_etale_of_representableOpenImmersion jo) hU.1.1 dB
  have dP : SmoothAlgebraicStackOfDimension P (b - 1) :=
    smoothAlgebraicStackOfDimension_of_representableEtale j'.left
      ⟨eqToIso (Over.w j')⟩ (isRepresentableWith_etale_of_representableOpenImmersion jo') hP.1.1 dS
  have reg : IsStackRegularClosedImmersionOfCodimension 1 v'.left :=
    isStackRegularClosedImmersionOfCodimension_one_of_smooth (b - 1) hU hP (by rwa [Int.sub_add_cancel]) dP v' hc
  have top : ∀ {X : StackOver S₀}, IsIso (ClosedSubstack.inclusionOver X (ClosedSubstack.top X.X)).left :=
    fun {X} => ClosedSubstack.isIso_inclusionOver_left_of_forall X _ (fun T w => by
      rw [ClosedSubstack.top_objects_prop]; trivial)
  obtain ⟨t, ht⟩ := exists_pullback_section j.left E s
  have hE' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback j.left E).pullback x).rank t = 1 := fun x =>
    (congrArg (fun F => ∀ t, F.rank t = 1) (stackFiniteLocallyFree_pullback_pullback j.left E x)).mpr (hE ((map j.left).obj x))
  have main := chernOperations_eq_push_of_zeroLocus hU hP 1 (stackFiniteLocallyFree_pullback j.left E) hE' t v' reg
    (fun T x => by
      refine Iff.trans ?_ ((hs T x).trans (ht ⟨T, x⟩).symm)
      constructor
      · rintro ⟨y, ⟨k⟩⟩
        obtain ⟨c⟩ := nonempty_value_iso (f := j'.left.vcomp v.left) (g := v'.left.vcomp j.left)
          (nonempty_iso_of_isTwoCartesian sq) T y
        exact ⟨val(j'.left,T,y), ⟨c ≪≫ (j.left.app ⟨op T⟩).toFunctor.mapIso k⟩⟩
      · rintro ⟨y, ⟨k⟩⟩
        obtain ⟨a, -, ha⟩ := sq.exists_obj_of_iso y x k
        exact ⟨a, ha⟩)
    (b + ((0 : ℕ) : ℤ)) (by omega) (fun x => by rw [Nat.cast_zero, add_zero]; exact dU.2.2 x) hv'
  rw [← flatPullbackFundamentalClass_of_isIsoClosedSubstack hB hU j jf j₀ _ top zB fB] at main
  have nat := chernOperationsDMStacks_flatPullback B U hB hU j 0 jf j₀ E 1 hE hE' b 1 zB
  have base := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian hS hB hU hP v hv j jf 0 j₀
    j' jf' j₀' v' hv' sq (b - 1)) zS
  simp only [LinearMap.comp_apply] at base
  rw [flatPullbackFundamentalClass_of_isIsoClosedSubstack hS hP j' jf' j₀' _ top zS fS] at base
  have hd : b - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = b + ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by omega
  have fin : rationalChowFlatPullback hU hB j jf 0 j₀ (b - 1)
      (chernOperationsDMStacks B hB E 1 hE 1 b zB) = rationalChowFlatPullback hU hB j jf 0 j₀ (b - 1)
        (chowProperPushforward ℂ (b - 1) hS hB v hv zS) :=
    (cast_inj (congrArg (rationalChowGroup U.X) hd)).1 (nat.trans (main.trans
      ((cast_push_fundamentalClass hP hU v' hv' hd _).symm.trans (congrArg _ base.symm))))
  obtain ⟨z, hz⟩ := exists_chowProperPushforward_of_openComplement_eq_zero B R hB hZ hU hi jf j₀ (b - 1)
    (chernOperationsDMStacks B hB E 1 hE 1 b zB - chowProperPushforward ℂ (b - 1) hS hB v hv zS)
    ((map_sub _ _ _).trans (sub_eq_zero.2 fin))
  rw [hR.elim z 0, map_zero] at hz
  exact sub_eq_zero.1 hz.symm

end HodgeAtoms.Stack
