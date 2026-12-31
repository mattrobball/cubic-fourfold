module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data_public.localTrivLerayHirschClasses
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data_public.localTrivLerayHirschClasses

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The powers unfold to the right-cup recursion: the power of order `t + 1` is `p` cupped with
itself `t` times. -/
theorem localTrivRationalCohomologyPowers_apply (T : TopCat.{0}) (p : Cohomology ℚ T 2)
    (t : ℕ) :
    localTrivRationalCohomologyPowers T p t =
      Nat.rec (motive := fun t => Cohomology ℚ T (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC T (2 * (s + 1)) 2 prev p)
        t := by
  induction t with
  | zero =>
    have h1 : (singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 1 =
        (cochainModelComparison ℚ T 2).hom p :=
      tangentClass_power_one T _
    have h2 : localTrivRationalCohomologyPowers T p 0 = p := by
      show (cochainModelComparison ℚ T (2 * (0 + 1))).inv
          ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (0 + 1)) = p
      rw [h1]
      simp
    exact h2
  | succ s ih =>
    have hstep : Nat.rec (motive := fun t => Cohomology ℚ T (2 * (t + 1)))
          p (fun s prev => rationalCohomologyCupOnHC T (2 * (s + 1)) 2 prev p) (s + 1) =
        rationalCohomologyCupOnHC T (2 * (s + 1)) 2
          (Nat.rec (motive := fun t => Cohomology ℚ T (2 * (t + 1)))
            p (fun s prev => rationalCohomologyCupOnHC T (2 * (s + 1)) 2 prev p) s) p := rfl
    rw [hstep, ← ih]
    apply (cochainModelComparison ℚ T (2 * ((s + 1) + 1))).toLinearEquiv.injective
    have hE_local : rationalCohomologyTauCetiEquiv T (2 * (s + 1))
        (localTrivRationalCohomologyPowers T p s) =
        (cochainModelComparison ℚ T (2 * (s + 1))).hom
          (localTrivRationalCohomologyPowers T p s) := rfl
    have hE_p : rationalCohomologyTauCetiEquiv T 2 p =
        (cochainModelComparison ℚ T 2).hom p := rfl
    have hCup := rationalCohomologyTauCetiEquiv_cup T (2 * (s + 1)) 2
      (localTrivRationalCohomologyPowers T p s) p
    rw [hE_local, hE_p] at hCup
    have hQ : (singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (s + 1) =
        (cochainModelComparison ℚ T (2 * (s + 1))).hom
          (localTrivRationalCohomologyPowers T p s) := by
      show (singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (s + 1) =
        (cochainModelComparison ℚ T (2 * (s + 1))).hom
          ((cochainModelComparison ℚ T (2 * (s + 1))).inv
            ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (s + 1)))
      simp
    have hSucc := singularCohomologyCupPower_succ T ((cochainModelComparison ℚ T 2).hom p) (s + 1)
    rw [hQ] at hSucc
    have hL : (cochainModelComparison ℚ T (2 * ((s + 1) + 1))).toLinearEquiv
        (localTrivRationalCohomologyPowers T p (s + 1)) =
        (singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 ((s + 1) + 1) := by
      show (cochainModelComparison ℚ T (2 * ((s + 1) + 1))).hom
          ((cochainModelComparison ℚ T (2 * ((s + 1) + 1))).inv
            ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1
              ((s + 1) + 1))) =
        (singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 ((s + 1) + 1)
      simp
    rw [hL, hSucc]
    exact hCup.symm

/-- The Leray–Hirsch class in degree `2a` is the `a`-th cup power of `p`, transported to
Tau Ceti singular cohomology. -/
theorem localTrivLerayHirschClasses_apply (T : TopCat.{0}) (p : Cohomology ℚ T 2) (r : ℕ)
    (a : Fin r) :
    localTrivLerayHirschClasses T p r (2 * a.val) ⟨a, rfl⟩ =
      (singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 a.val := by
  simp only [localTrivLerayHirschClasses]

/-- The positive rational powers are the comparisons of the cup powers to rational
cohomology. -/
theorem localTrivRationalCohomologyPowers_eq (T : TopCat.{0}) (p : Cohomology ℚ T 2)
    (l : ℕ) :
    localTrivRationalCohomologyPowers T p l =
      (cochainModelComparison ℚ T (2 * (l + 1))).inv
        ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (l + 1)) := by
  show (cochainModelComparison ℚ T (2 * (l + 1))).inv
      ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (l + 1)) =
    (cochainModelComparison ℚ T (2 * (l + 1))).inv
      ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (l + 1))
  exact Eq.refl _

end HodgeAtoms
