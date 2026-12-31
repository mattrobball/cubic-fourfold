module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_iter_closed_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.reduced_image_le_factor_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Iterated first Chern cap of the projective-bundle inverse image of `[W]` is represented
by a cycle on the projective bundle all of whose support components have reduced image in
`Y` of dimension at most `dim W`: each cap replaces a component by the divisor cycle of a
rational section pushed forward from its normalization, which still lies over `W`. -/
@[blueprint "segre_low_rank_cap_support"]
theorem segreLowRankCapSupport
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY F_et hF_et
    let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et hρ hF_et
    ∀ (hO1inv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale
          (stackTautologicalLineSubbundle Y hY.1 F hF).twisting))
      (m : ℤ) (W : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
      (Z : IntegralClosedSubstack P)
      (hZ : Z.dimension = WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞))
      (hmr : 0 ≤ m + ((ρ - 1 : ℕ) : ℤ))
      (hpull : flatPullbackCycleMap hP hY p hpFlat (ρ - 1) hpRelDim
        (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim) m
        (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ 1) = Finsupp.single ⟨Z, hZ, hmr⟩ 1)
      (hcomp : IsInverseImageComponent p W.1 Z)
      (e : ℕ),
      ∃ γ : rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2
          (m + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ)),
        (rationalChowQuotientComparison P hP
            (m + ((ρ - 1 : ℕ) : ℤ) - (e : ℤ))).exists.choose
            (Submodule.Quotient.mk γ) =
          firstChernChowOperationIter P hP
            (stackFiniteLocallyFree_toEtale
              (stackTautologicalLineSubbundle Y hY.1 F hF).twisting)
            e (m + ((ρ - 1 : ℕ) : ℤ))
            ((rationalChowQuotientComparison P hP (m + ((ρ - 1 : ℕ) : ℤ))).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ)))) ∧
        ∀ V ∈ γ.support,
          (Classical.choose (reducedImageFactorization hP hY p hpProper V.1)).dimension ≤
            W.1.dimension := by
  intro F_et hF_et P p hP hpProper hpFlat hpRelDim hO1inv m W Z hZ hmr _hpull hcomp e
  obtain ⟨γ, hγ, hs⟩ := @firstChernChowOperationIter_closedSupport K _ P hP
    (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting)
    hO1inv e (m + ((ρ - 1 : ℕ) : ℤ)) ⟨Z, hZ, hmr⟩
  refine ⟨γ, hγ, ?_⟩
  intro V hV
  have hcontain := IsInverseImageComponent.isContainedInInverseImage p W.1 Z hcomp
  let φ : StackInGroupoids.Hom V.1.W.toStack Y.X :=
    Pseudofunctor.StrongTrans.vcomp (V.1.W.inclusionOver P).left p.left
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : V.1.W.toStack.toSchPseudofunctor.obj T),
      W.1.W.objects.prop T ((φ.app T).toFunctor.obj w) :=
    fun T w => isContainedInInverseImage_apply hcontain T w.1
      (ClosedSubstack.le_iff.mp (hs V hV) T w.1 w.2)
  obtain ⟨_, _, r, _, hcomm, hdense⟩ :=
    (reducedImageFactorization hP hY p hpProper V.1).choose_spec
  have hle := reducedImage_le_of_factorTarget V.1 p _ r hcomm hdense W.1
    (V.1.W.liftOver W.1.W p hmem) ⟨eqToIso (W.1.W.lift_comp_inclusion φ hmem)⟩
  have hfinite : W.1.dimension < ⊤ := by
    rw [W.2.1]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  by_contra! hlt
  have heq := closedSubstack_eq_of_le_of_dimension_le _ W.1 hle hfinite hlt.le
  exact hlt.not_ge (le_of_eq (congrArg (fun T : IntegralClosedSubstack Y => T.dimension) heq))

end HodgeAtoms.Stack
