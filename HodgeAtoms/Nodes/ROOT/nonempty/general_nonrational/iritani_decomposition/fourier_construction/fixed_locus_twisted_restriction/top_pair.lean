module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_ext
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The sum of coarse pairings after the projected hyperplane caps retains
only the top coefficient, multiplied by the degree of the covering. -/
theorem bigJFixed_top_pair
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    {A : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace A))
    (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 A.left π.left)
    (k s d : ℕ) (x : rationalChowGroup G.X (k : ℤ))
    (β : Fin (s+1) → OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj A) ℂ)
    (z : ∀ i : Fin (s+1), rationalChowGroup G.X ((k + (s - i.val) : ℕ) : ℤ))
    (hz : ∀ i, z i = if h : i.val = s then
        (d : ℚ) • rationalChowReindex (by omega : (k : ℤ) = ((k + (s - i.val) : ℕ) : ℤ)) x
      else 0) :
    (∑ i : Fin (s+1), mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A)
        (2*(k + (s - i.val))) (β i (2*(k + (s - i.val))))
        (properDMStackBettiCycleClass hG hproper π hcoarse (k + (s - i.val)) (z i))) =
    (d : ℂ) * mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*k)
      (β (Fin.last s) (2*k)) (properDMStackBettiCycleClass hG hproper π hcoarse k x) := by
  rw [Finset.sum_eq_single (Fin.last s)]
  · rw [hz, dite_eq_left (Fin.val_last s)]
    have he (m : ℕ) (e : (k : ℤ) = (m : ℤ)) :
        mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*m)
          (β (Fin.last s) (2*m)) (properDMStackBettiCycleClass hG hproper π hcoarse m
            ((d : ℚ) • rationalChowReindex e x)) =
        (d : ℂ) * mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*k)
          (β (Fin.last s) (2*k)) (properDMStackBettiCycleClass hG hproper π hcoarse k x) := by
      obtain rfl : k = m := by omega
      rw [rationalChowReindex_rfl, map_smul, map_smul, Rat.smul_def, Rat.cast_natCast]
    exact he _ _
  · intro i _ hi
    rw [hz, dite_eq_right (fun (h : i.val = s) => hi (Fin.ext h)), map_zero, map_zero]
  · simp

end HodgeAtoms
