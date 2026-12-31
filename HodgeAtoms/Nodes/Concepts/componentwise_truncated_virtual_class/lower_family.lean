module

public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.quotient_point
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.lower_family_eval
import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.lower_family_compat

/-!
# The equivariant class of obstruction theories given in a lower degree
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A compatible family of obstruction theories on the mixed stages of all good pairs that are stable
in a degree `i ≤ v`, where `v` is the virtual dimension, determines exactly one equivariant class in
degree `v`: the one whose value at each of these pairs is the virtual class of the theory there. -/
theorem existsUnique_class_of_lowerFamily {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {r₁ r₀ : ℕ} {i v : ℤ} (hi : i ≤ v)
    (hv : v = 0 + (r₀ : ℤ) - r₁)
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)}
    (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons i) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A) :
    ∃! z : EquivariantChowGroup X v,
      ∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
        z.val ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair, a.classifying,
            a.classifies⟩ =
          rationalChowReindex (X := (a.mixed (stackActionQuotientForget
              (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)).X)
            (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ = v + a.pair.dimension - r by omega)
            (behrendFantechiVirtualClass ((X.comparisons i).mixedDM a) (A.stageBase a)
              (A.diagram.stage a) (A.stage a) (H.stage a)) := by
  classical
  let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
    X.stack X.action
  let castPair : ∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
      EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
    fun a => ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair,
      a.classifying, a.classifies⟩
  let w : ∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
      rationalChowGroup (a.mixed q).X (v + a.pair.dimension - r) :=
    fun a => rationalChowReindex (X := (a.mixed q).X)
      (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ =
        v + a.pair.dimension - r by omega)
      (behrendFantechiVirtualClass ((X.comparisons i).mixedDM a) (A.stageBase a)
        (A.diagram.stage a) (A.stage a) (H.stage a))
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  · obtain ⟨a0, -⟩ := exists_stablePair_codim_gt (k := k) (r := r) i
      X.toStackOver.chowDimension 0
    obtain ⟨hevalAll, hsndC⟩ := existsUnique_class_of_lowerFamily_eval X v hX
    have heval := hevalAll (castPair a0)
    have hcompat : ∀ a b : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
        (X.comparisons v).fstPullback (castPair a) (castPair b) (w a) =
          (X.comparisons v).sndPullback (castPair a) (castPair b) (w b) :=
      fun a b => existsUnique_class_of_lowerFamily_compat X hi hv A H (X.comparisons v) a b
    obtain ⟨z0, hz0⟩ := heval.surjective (w a0)
    have hz0' : z0.val (castPair a0) = w a0 := hz0
    have he : EquivariantChowGroup X v =
        edidinGrahamEquivariantChowGroup (X.comparisons v) :=
      equivariantChowGroup_eq_of_nonempty X v hX
    refine ⟨⟨z0.val, ?_⟩, ?_, ?_⟩
    · rw [he]; exact z0.property
    · intro a
      show z0.val (castPair a) = w a
      apply (hsndC (castPair a0) (castPair a)).injective
      calc (X.comparisons v).sndPullback (castPair a0) (castPair a) (z0.val (castPair a))
          = (X.comparisons v).fstPullback (castPair a0) (castPair a) (z0.val (castPair a0)) :=
            (z0.property (castPair a0) (castPair a)).symm
        _ = (X.comparisons v).fstPullback (castPair a0) (castPair a) (w a0) :=
            congrArg ((X.comparisons v).fstPullback (castPair a0) (castPair a)) hz0'
        _ = (X.comparisons v).sndPullback (castPair a0) (castPair a) (w a) := hcompat a0 a
    · intro y hy
      have hmem : y.val ∈ edidinGrahamEquivariantChowGroup (X.comparisons v) := by
        rw [← he]; exact y.property
      have hEq : (⟨y.val, hmem⟩ : edidinGrahamEquivariantChowGroup (X.comparisons v)) = z0 := by
        apply heval.injective
        show y.val (castPair a0) = z0.val (castPair a0)
        exact (hy a0).trans hz0'.symm
      have hval : y.val = z0.val := congrArg Subtype.val hEq
      exact Subtype.ext hval
  · have hzero : ∀ a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension,
        Subsingleton (rationalChowGroup (a.mixed q).X (v + a.pair.dimension - r)) := by
      intro a
      have hn : ¬ Nonempty (GeometricPoint (a.mixed q).X) := by
        rintro ⟨pt⟩
        exact hX (nonempty_geometricPoint_of_quotient X
          ⟨⟨pt.K, pt.point ≫ (a.toQuotient q).left⟩⟩)
      exact @rationalChowGroup_subsingleton_of_isEmpty _ _
        (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn)
    refine ⟨0, ?_, ?_⟩
    · intro a
      exact @Subsingleton.elim _ (hzero a) _ _
    · intro y _
      exact @Subsingleton.elim _ (equivariantChowGroup_subsingleton X v hX) _ _

end HodgeAtoms
