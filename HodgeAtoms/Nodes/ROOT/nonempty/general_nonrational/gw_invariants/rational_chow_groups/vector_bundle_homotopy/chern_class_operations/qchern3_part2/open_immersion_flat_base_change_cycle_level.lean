module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_pullback_cycle_map_comp
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.flat_pullback_cycle_map_eq_two_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level flat-flat base change across a two-Cartesian square: flat pullbacks
along the two routes from `Y` to `P'` agree on rational cycles. This is Stacks 02RD
(composition of flat pullbacks) combined with the identification of the two composite
inverse images in a Cartesian square, ported to Deligne-Mumford stacks; see the sketch. -/
@[blueprint "open_immersion_flat_base_change_cycle_level"]
theorem openImmersionFlatPullback_baseChange_cycleLevel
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
    (n : ℕ) (d : ℕ)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgDim : IsPureRelativeDimensionDMStacks g.left n)
    (hgpFlat : IsFlatMorphismDMStacks gp.left)
    (hgpDim : IsPureRelativeDimensionDMStacks gp.left n)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left d)
    (hpFlat' : IsFlatMorphismDMStacks p'.left)
    (hpDim' : IsPureRelativeDimensionDMStacks p'.left d)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left)
    (k : ℤ) (δ : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k) :
    cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2)
        (by omega : k + ((d : ℕ) : ℤ) + ((n : ℕ) : ℤ) = k + ((n : ℕ) : ℤ) + ((d : ℕ) : ℤ)))
      ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
          (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) (k + ((d : ℕ) : ℤ)))
        ((flatPullbackCycleMap hP hY p hpFlat d hpDim
          (flat_pullback_dimension_over_field K hP hY p hpFlat d hpDim) k) δ)) =
    (flatPullbackCycleMap hP' hY' p' hpFlat' d hpDim'
        (flat_pullback_dimension_over_field K hP' hY' p' hpFlat' d hpDim') (k + ((n : ℕ) : ℤ)))
      ((flatPullbackCycleMap hY' hY g hgFlat n hgDim
        (flat_pullback_dimension_over_field K hY' hY g hgFlat n hgDim) k) δ) := by
  -- Left route composite `gp ≫ p` (dimension `d + n`) and right route composite
  -- `p' ≫ g` (dimension `n + d`), from composition of flat pullbacks on cycles.
  set fg1 := Over.homMk (gp.left ≫ p.left)
    (by rw [Category.assoc, Over.w p, Over.w gp]) with hfg1def
  set fg2 := Over.homMk (p'.left ≫ g.left)
    (by rw [Category.assoc, Over.w g, Over.w p']) with hfg2def
  obtain ⟨hfg1, hfgd1, hcomp1raw⟩ :=
    flatPullbackCycleMap_comp hP' hP hY gp p hgpFlat hpFlat n d hgpDim hpDim k
  obtain ⟨hfg2, hfgd2, hcomp2raw⟩ :=
    flatPullbackCycleMap_comp hP' hY' hY p' g hpFlat' hgFlat d n hpDim' hgDim k
  have hcomp1 : ∀ δ' : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k,
      cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2)
          (show k + ((d + n : ℕ) : ℤ) = (k + (d : ℤ)) + (n : ℤ) by omega))
        ((flatPullbackCycleMap hP' hY fg1 hfg1 (d + n) hfgd1
            (flat_pullback_dimension_over_field K hP' hY fg1 hfg1 (d + n) hfgd1) k) δ') =
      (flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
          (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) (k + (d : ℤ)))
        ((flatPullbackCycleMap hP hY p hpFlat d hpDim
          (flat_pullback_dimension_over_field K hP hY p hpFlat d hpDim) k) δ') :=
    hcomp1raw
  have hcomp2 : ∀ δ' : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k,
      cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2)
          (show k + ((n + d : ℕ) : ℤ) = (k + (n : ℤ)) + (d : ℤ) by omega))
        ((flatPullbackCycleMap hP' hY fg2 hfg2 (n + d) hfgd2
            (flat_pullback_dimension_over_field K hP' hY fg2 hfg2 (n + d) hfgd2) k) δ') =
      (flatPullbackCycleMap hP' hY' p' hpFlat' d hpDim'
          (flat_pullback_dimension_over_field K hP' hY' p' hpFlat' d hpDim') (k + (n : ℤ)))
        ((flatPullbackCycleMap hY' hY g hgFlat n hgDim
          (flat_pullback_dimension_over_field K hY' hY g hgFlat n hgDim) k) δ') :=
    hcomp2raw
  -- The 2-cell of the two-Cartesian square, an isomorphism `gp ≫ p ≅ p' ≫ g`.
  obtain ⟨cell⟩ := IsTwoCartesian.twoCell hsq
  have cell1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P'.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor)) fg1.left fg2.left :=
    cell
  -- Transport the dimension of the left composite from `d + n` to `n + d`.
  have hfgd1' : IsPureRelativeDimensionDMStacks fg1.left (n + d) := by
    rw [Nat.add_comm n d]
    exact hfgd1
  -- The two composite cycle maps agree by 2-isomorphism invariance at cycle level.
  have hmapEq := flatPullbackCycleMap_eq_of_twoIso hP' hY fg1 fg2 cell1 hfg1 hfg2
    (n + d) hfgd1' hfgd2 k
  have hδ := DFunLike.congr_fun hmapEq δ
  -- Transporting the dimension number of a cycle map across `d + n = n + d`:
  -- after substitution both sides differ only in proof arguments.
  have htransGen : ∀ {a b : ℕ} (hab : a = b)
      (ha : IsPureRelativeDimensionDMStacks fg1.left a)
      (hb : IsPureRelativeDimensionDMStacks fg1.left b)
      (e : k + (a : ℤ) = k + (b : ℤ)),
      cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2) e)
          ((flatPullbackCycleMap hP' hY fg1 hfg1 a ha
              (flat_pullback_dimension_over_field K hP' hY fg1 hfg1 a ha) k) δ) =
        (flatPullbackCycleMap hP' hY fg1 hfg1 b hb
          (flat_pullback_dimension_over_field K hP' hY fg1 hfg1 b hb) k) δ := by
    intro a b hab ha hb e
    subst hab
    rfl
  have htrans := htransGen (Nat.add_comm d n) hfgd1 hfgd1'
    (show k + ((d + n : ℕ) : ℤ) = k + ((n + d : ℕ) : ℤ) by omega)
  -- Hence the left composite cycle, cast from degree `k + (d + n)` to `k + (n + d)`,
  -- equals the right composite cycle.
  have hcasts : cast (congrArg (rationalCycleGroupDMStack P' hP'.1 hP'.2.1 hP'.2.2)
        (show k + ((d + n : ℕ) : ℤ) = k + ((n + d : ℕ) : ℤ) by omega))
      ((flatPullbackCycleMap hP' hY fg1 hfg1 (d + n) hfgd1
          (flat_pullback_dimension_over_field K hP' hY fg1 hfg1 (d + n) hfgd1) k) δ) =
      (flatPullbackCycleMap hP' hY fg2 hfg2 (n + d) hfgd2
        (flat_pullback_dimension_over_field K hP' hY fg2 hfg2 (n + d) hfgd2) k) δ :=
    htrans.trans hδ
  -- Rewrite both iterated pullbacks as casts of the composite pullbacks, then
  -- absorb the casts with `cast_cast`; the remaining casts differ only in their
  -- (proof-irrelevant) equality proofs.
  rw [← hcomp1 δ, ← hcomp2 δ, ← hcasts, cast_cast, cast_cast]

end HodgeAtoms.Stack
