module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change_quotient_level

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback and proper pushforward commute across a two-Cartesian square of separated
finite-type Deligne-Mumford stacks over a field, with the bottom map flat of pure relative
dimension `n` and the base change morphism flat of pure relative dimension `n`. -/
@[blueprint "open_immersion_pushforward_base_change"]
theorem openImmersionPushforward_baseChange
    {K : Type u} [Field K]
    (Y Y' P P' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P)
    (n : ℕ)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgDim : IsPureRelativeDimensionDMStacks g.left n)
    (hpProper : IsProperMorphismDMStacks hP hY p)
    (hpProper' : IsProperMorphismDMStacks hP' hY' p')
    (hgpFlat : IsFlatMorphismDMStacks gp.left)
    (hgpDim : IsPureRelativeDimensionDMStacks gp.left n)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left)
    (k k₀ : ℤ) (hk : k + (n : ℤ) = k₀) (z : rationalChowGroup P.X k) :
    cast (congrArg (rationalChowGroup Y'.X) hk)
      (rationalChowFlatPullback hY' hY g hgFlat n hgDim k
        (chowProperPushforward K k hP hY p hpProper z)) =
    chowProperPushforward K k₀ hP' hY' p' hpProper'
      (cast (congrArg (rationalChowGroup P'.X) hk)
        (rationalChowFlatPullback hP' hP gp hgpFlat n hgpDim k z)) := by
  subst hk
  have hquot := openImmersionPushforwardBaseChange_quotientLevel
    Y Y' P P' hY hY' hP hP' g p p' gp n hgFlat hgDim hpProper hpProper'
    hgpFlat hgpDim hsq k
  have hmaps : (rationalChowFlatPullback hY' hY g hgFlat n hgDim k).comp
      (chowProperPushforward K k hP hY p hpProper) =
    (chowProperPushforward K (k + (n : ℤ)) hP' hY' p' hpProper').comp
      (rationalChowFlatPullback hP' hP gp hgpFlat n hgpDim k) := by
    let eP := (rationalChowQuotientComparison P hP k).exists.choose
    let eY' := (rationalChowQuotientComparison Y' hY' (k + (n : ℤ))).exists.choose
    apply LinearMap.ext
    intro x
    simp only [chowProperPushforward, rationalChowFlatPullback, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact congrArg eY' (LinearMap.congr_fun hquot (eP.symm x))
  exact LinearMap.congr_fun hmaps z

end HodgeAtoms.Stack
