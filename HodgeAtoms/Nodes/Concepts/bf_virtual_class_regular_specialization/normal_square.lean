module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.ChowQcqs.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.scheme_normalization_unique

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (IsNormalScheme)

namespace HodgeAtoms.Stack

/-- Finite normal models of charts which are unchanged on a common dense
open form a Cartesian square over a smooth refinement. -/
theorem regularSpecialization_normalSquare {X X' Y Y' : Scheme.{0}}
    [IsLocallyNoetherian X'] [IsNormalScheme Y] [IsNormalScheme Y']
    (n : Y ⟶ X) (n' : Y' ⟶ X') [IsFinite n] [IsFinite n']
    (g : X' ⟶ X) [Smooth g] (U : X.Opens)
    (hd : Dense (n ⁻¹ᵁ U : Set Y)) (hd' : Dense (n' ⁻¹ᵁ g ⁻¹ᵁ U : Set Y'))
    [IsIso (n ∣_ U)] [IsIso (n' ∣_ (g ⁻¹ᵁ U))] :
    ∃ h : Y' ⟶ Y, IsPullback h n' n g ∧ Smooth h := by
  have hn : Stacks.AlgebraicGeometry.IsNormal Y :=
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  have hp := Stacks.AlgebraicGeometry.isNormal_of_smooth (pullback.snd g n)
  have normal : IsNormalScheme (pullback g n) := ⟨hp.stalk_isDomain, hp.stalk_normal⟩
  have ho := Stacks.AlgebraicGeometry.isIso_restrict_pullback_fst g n U
  have dense : Dense (pullback.fst g n ⁻¹ᵁ g ⁻¹ᵁ U : Set ↥(pullback g n)) := by
    change Dense ((pullback.fst g n ≫ g) ⁻¹' (U : Set X))
    rw [pullback.condition]
    exact hd.preimage (pullback.snd g n).isOpenMap
  obtain ⟨e, he, _⟩ := scheme_normalization_unique n' (pullback.fst g n) (g ⁻¹ᵁ U) hd' dense
  refine ⟨e.hom ≫ pullback.snd g n, IsPullback.flip ?_, inferInstance⟩
  refine IsPullback.of_iso_pullback ⟨?_⟩ e he rfl
  rw [← he, Category.assoc, pullback.condition, Category.assoc]

end HodgeAtoms.Stack
