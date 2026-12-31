module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Polynomial ℂ

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
local notation "B" => BorelCohomologyRing Y ℂ

theorem bigJFixed_pull_scalars (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v) :
    letI : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    let pull := borelCohomologyRingPullback (R := ℂ) g hg
    let E := borelTrivialActionPolynomialEquiv A tr
    ∀ (p : Λ) (x : B), E.symm (pull (p • x)) =
        p.map (algebraMap ℂ (OrdinaryCohomologyRing A ℂ)) * E.symm (pull x) := by
  let : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro pull E p x
  let H := OrdinaryCohomologyRing A ℂ
  change E.symm (pull (Polynomial.aeval (borelLambda Y ℂ) p * x)) = _ * E.symm (pull x)
  rw [map_mul, map_mul]
  congr 1
  have hC (c : ℂ) : E.symm (algebraMap ℂ _ c) = Polynomial.C (algebraMap ℂ H c) :=
    E.symm_apply_eq.mpr (((borelTrivialActionPolynomialEquiv_spec _ tr).1 _).trans
      ((ordinaryToBorelCohomology _ tr).commutes c)).symm
  have hX : E.symm (pull (borelLambda Y ℂ)) = Polynomial.X := by
    rw [show pull (borelLambda Y ℂ) = borelLambda A ℂ from borelCohomologyRingPullback_lambda _ hg]
    exact E.symm_apply_eq.mpr (borelTrivialActionPolynomialEquiv_spec _ tr).2.symm
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hq]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X, map_mul, pull.commutes, map_pow, map_mul,
      hC, map_pow, hX, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]

theorem bigJFixed_component_pull (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type))) :
    letI : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∃ P : B →+ Laur, (∀ p : Λ, ∀ x : B, P (p • x) = p.toLaurent * P x) ∧
      ∀ x, P x = bigJFixed_componentScalar A z ((borelTrivialActionPolynomialEquiv A tr).symm
        (borelCohomologyRingPullback (R := ℂ) g hg x)) := by
  let : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  let f := fun x => bigJFixed_componentScalar A z ((borelTrivialActionPolynomialEquiv A tr).symm
    (borelCohomologyRingPullback (R := ℂ) g hg x))
  obtain ⟨ha,hs⟩ := bigJFixed_component_polynomial A z
  have hadd (x y : B) : f (x+y) = f x + f y := by
    unfold f
    rw [map_add, map_add, ha]
  have hz : f 0 = 0 := by simpa using (hadd 0 0).symm
  refine ⟨⟨⟨f,hz⟩,hadd⟩,?_,fun _ => rfl⟩
  intro p x
  change f (p • x) = p.toLaurent * f x
  unfold f
  rw [bigJFixed_pull_scalars A tr g hg, hs]

theorem bigJFixed_component_contract {N : ℕ} :
    letI : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (P : B →+ Laur)
      (_hp : ∀ p : Λ, ∀ x : B, P (p • x) = p.toLaurent * P x) (x y : B),
    (∑ i, ∑ j, ∑ k, Polynomial.toLaurent (b.repr x i * b.repr y j * b.repr 1 k) *
      P (b i * b j * b k)) = P (x*y) := by
  let : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro b P hp x y
  have hm (p q : Λ) (a d : B) : (p • a) * (q • d) = (p*q) • (a*d) := by
    let e := Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)
    change e p * a * (e q * d) = e (p*q) * (a*d)
    rw [map_mul, (borelLambda_aeval_commute Y q a).symm.mul_mul_mul_comm]
  conv_rhs => rw [← mul_one (x*y), ← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr (1 : B)]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, hm, hp]
  conv_rhs =>
    enter [2,k]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end HodgeAtoms
