module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.classes
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.twist_congr_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exceptional_line_twist_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- The constant Euler coefficient determines every Chern character of a line. -/
theorem qrrLineCh_of_euler (a : ℤ)
    (line : InvertibleSheaf Y.scheme)
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    (hV : ∀ i, Nonempty ((V i).obj ≅ ((InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj line).obj))
    (E : Subalgebra.center ℂ HC)
    (heuler : gradedBundleEquivariantEulerClass Y {a} V =
      (a : LaurentPolynomial HC) * LaurentPolynomial.T 1 - LaurentPolynomial.C E.val)
    (i : ({a} : Finset ℤ)) (l : ℕ) :
    bundleChernCharacter Y (V i) l = (l.factorial : ℂ)⁻¹ • (-E.val)^l := by
  let r := (V i).rank (genericPoint Y.scheme)
  have hr : r = 1 := by
    obtain ⟨e⟩ := hV i
    unfold r
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso e]
    let B := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj line
    have h := (FiniteLocallyFreeSheaf.isConstantRank_iff B _).mp
      (exists_isConstantRank Y B).choose_spec (genericPoint Y.scheme)
    rw [h, ← bundleRank_def]
    exact bundleRank_toFiniteLocallyFree Y line
  have huniv : (Finset.univ : Finset (↥({a} : Finset ℤ))) = {i} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp i.2).symm)
  rw [gradedBundleEquivariantEulerClass_list_prod,huniv,Finset.sort_singleton] at heuler
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at heuler
  obtain ⟨f,hc,hch⟩ := bundle_chern_evaluation Y (V i)
  have he := congrArg (fun p : LaurentPolynomial HC => p.coeff 0) heuler
  have hsum : Finset.range (r+1) = Finset.range 2 := by rw [hr]
  rw [hsum,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
  have h0 : (r - 0 : ℕ) = 1 := by omega
  have h1 : (r - 1 : ℕ) = 0 := by omega
  rw [show (a : LaurentPolynomial HC) = LaurentPolynomial.C (a : HC) by rw [map_intCast]] at he
  have hC : (LaurentPolynomial.C E.val).coeff 0 = E.val := by
    simpa using LaurentPolynomial.coeff_C_mul_T E.val 0 0
  unfold r at h0 h1
  simp only [Finsupp.add_apply,Finsupp.sub_apply,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    LaurentPolynomial.coeff_C_mul_T, hC,h0,h1,
    Nat.cast_one,Nat.cast_zero,one_ne_zero,ite_false,ite_true,zero_add,zero_sub,
    pow_zero,one_smul] at he
  have hpoly : ∀ n : ℕ, n = 1 →
      PowerSeries.coeff 1 (TauCeti.chernSeries (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)) =
        (TauCeti.chernCharacterPolynomial n 1).map (algebraMap ℚ ℂ) := by
    rintro _ rfl
    rw [TauCeti.chernCharacterPolynomial_one_right 0,MvPolynomial.map_X]
    exact TauCeti.coeff_succ_chernSeries MvPolynomial.X (0 : Fin 1)
  have hc1 := hc 1
  rw [hpoly _ hr,← hch] at hc1
  have heq : bundleChernCharacter Y (V i) 1 = -E.val := hc1.symm.trans he
  rw [bundleChernCharacter_of_iso Y (hV i),bundleChernCharacter_toFiniteLocallyFree] at heq ⊢
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one] at heq
  rw [heq]
end HodgeAtoms
