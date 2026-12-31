module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Pullbacks of the Euler polynomial commute with arbitrary polynomial insertions. -/
theorem bigJFixed_central_commute (Y : SmoothProjectiveComplexVariety) (W : Finset ℤ)
    (V : W → FiniteLocallyFreeSheaf Y.scheme)
    (e : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (he : e.toLaurent = gradedBundleEquivariantEulerClass Y W V)
    (Z : TopCat.{0}) (f : Z ⟶ TopCat.of (ComplexPoint Y.over))
    (a : Polynomial (OrdinaryCohomologyRing Z ℂ)) :
    Commute (e.map (ordinaryCohomologyPullback ℂ f.hom).toRingHom) a := by
  let fac := fun α : W =>
        let r := (V α).rank (genericPoint Y.scheme)
        let V' : FiniteLocallyFreeSheaf.FixedRank Y.over.left r :=
          ⟨V α, isConstantRank_rank_genericPoint (V α)⟩
        let c := (algebraicBundleSingularChernCharacter Y.over r V' ℂ).1
        ∑ i ∈ Finset.range (r + 1),
          Polynomial.C ((((α : ℤ) : ℂ) ^ (r - i)) •
            (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i) (c i) :
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) *
            Polynomial.X ^ (r - i)
  have h : e = (((Finset.univ : Finset W).sort (· ≤ ·)).map fac).prod := by
    apply Polynomial.toLaurent_injective
    rw [he, gradedBundleEquivariantEulerClass_list_prod, map_list_prod, List.map_map]
    simp only [Function.comp_def, fac, map_sum, Polynomial.toLaurent_C_mul_X_pow]
  rw [h]
  generalize (Finset.univ : Finset W).sort (· ≤ ·) = l
  induction l with
  | nil => simp
  | cons α l ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.map_mul]
    refine Commute.mul_left ?_ ih
    unfold fac
    rw [Polynomial.map_sum]
    apply Commute.sum_left
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    refine Commute.mul_left ?_ Polynomial.X_pow_mul
    clear ih
    let X := TopCat.of (ComplexPoint Y.over)
    have aux {q : ℕ} (hq : Even q)
        (D : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) (s : ℂ) :
        Commute (Polynomial.C (ordinaryCohomologyPullback ℂ f.hom
          (s • (DirectSum.of _ q D : OrdinaryCohomologyRing X ℂ)))) a := by
      let Hz := fun d : ℕ => ↥(Z.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
      have h : ordinaryCohomologyPullback ℂ f.hom (DirectSum.of _ q D) =
          DirectSum.of Hz q (TopCat.singularCohomologyMap f q D) :=
        (Stack.ordinaryCohomologyPullback_lof ℂ f q D).trans (DirectSum.lof_eq_of _ _ _ _ _)
      rw [map_smul, h]
      induction a using Polynomial.induction_on' with
      | add a b ha hb => exact ha.add_right hb
      | monomial m b =>
        change _ * _ = _ * _
        rw [Polynomial.C_mul_monomial, Polynomial.monomial_mul_C, smul_mul_assoc, mul_smul_comm,
          (ordinaryCohomologyRing_commute_of_even Z hq _ b).eq]
    exact aux (even_two_mul i) _ _

end HodgeAtoms
