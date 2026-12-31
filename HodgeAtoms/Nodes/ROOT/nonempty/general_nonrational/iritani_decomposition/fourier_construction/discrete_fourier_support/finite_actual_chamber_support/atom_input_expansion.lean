module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.atom_sorted_expansion
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient_smul
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- A scalar from a commutative rational algebra distributes over a finitely
supported sum of scalar multiples. -/
theorem Finsupp.sum_smul_smul {A : Type*} [CommRing A] {ι : Type*} {M : Type*}
    [AddCommGroup M] [Module A M] (f : ι →₀ A) (x : ι → M) (s : A) :
    s • f.sum (fun i c => c • x i) = f.sum (fun i c => (s * c) • x i) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Finsupp.sum_add_index' (h := fun i c => c • x i)
      (fun i => by simp) (fun i b₁ b₂ => by rw [add_smul])]
    rw [smul_add, ih₁, ih₂]
    rw [← Finsupp.sum_add_index' (h := fun i c => (s * c) • x i)
      (fun i => by simp) (fun i b₁ b₂ => by rw [mul_add, add_smul])]
  | single a b =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), smul_smul]

/-- A linear equivalence commutes with a finitely supported sum of scalar
multiples. -/
theorem LinearEquiv.map_finsupp_sum_smul {A : Type*} [CommRing A] {ι : Type*} {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] (T : M ≃ₗ[A] N)
    (f : ι →₀ A) (x : ι → M) :
    T (f.sum fun i c => c • x i) = f.sum fun i c => c • T (x i) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Finsupp.sum_add_index' (h := fun i c => c • x i)
      (fun i => by simp) (fun i b₁ b₂ => by rw [add_smul])]
    rw [Finsupp.sum_add_index' (h := fun i c => c • T (x i))
      (fun i => by simp) (fun i b₁ b₂ => by rw [add_smul])]
    rw [map_add, ih₁, ih₂,
      ← Finsupp.sum_add_index' (h := fun i c => c • T (x i))
        (fun i => by simp) (fun i b₁ b₂ => by rw [add_smul])]
  | single a b =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_smul]

/-- The normalized descendant bulk coefficient of a finitely supported sum of
pointwise scalar multiples of evaluations is the corresponding finitely supported
sum of the normalized bulk coefficients. -/
theorem descendantBulkCoefficient_finsupp_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    {I : Type*} [LinearOrder I] {R : Type*} [AddCommGroup R] [Module ℚ R] [Module A R]
    (hcompat : ∀ (q : ℚ) (x : R), q • x = (algebraMap ℚ A q) • x)
    (odd : I → Bool) (m : I →₀ ℕ) {N : ℕ} (f : Fin N →₀ A) (g : Fin N → List I → R) :
    descendantBulkCoefficient odd m (fun word => f.sum fun a c => c • g a word) =
      f.sum fun a c => c • descendantBulkCoefficient odd m (g a) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    simp only [Finsupp.sum_zero_index]
    exact descendantBulkCoefficient_zero odd m
  | add f₁ f₂ ih₁ ih₂ =>
    have hfg : ∀ word : List I, (f₁ + f₂).sum (fun a c => c • g a word) =
        f₁.sum (fun a c => c • g a word) + f₂.sum (fun a c => c • g a word) :=
      fun word => Finsupp.sum_add_index' (h := fun a c => c • g a word)
        (fun i => by simp) (fun i b₁ b₂ => by rw [add_smul])
    rw [show (fun word => (f₁ + f₂).sum (fun a c => c • g a word)) =
          fun word => f₁.sum (fun a c => c • g a word) + f₂.sum (fun a c => c • g a word)
        from funext hfg]
    rw [descendantBulkCoefficient_add, ih₁, ih₂]
    rw [Finsupp.sum_add_index' (h := fun a c => c • descendantBulkCoefficient odd m (g a))
      (fun i => by simp) (fun i b₁ b₂ => by rw [add_smul])]
  | single a b =>
    rw [show (fun word => (Finsupp.single a b).sum (fun a' c => c • g a' word)) =
          fun word => b • g a word
        from funext fun word => Finsupp.sum_single_index (by simp)]
    rw [descendantBulkCoefficient_smul_of_commute hcompat odd m b (g a)]
    rw [Finsupp.sum_single_index (by simp)]

/-- The genus-zero fundamental solution is homogeneous in its input class:
expanding the input against a finite basis-like family of Borel classes moves
the coefficients out front. -/
theorem genusZeroFundamentalSolution_basis_sum {N : ℕ} {J : Type*} [LinearOrder J]
    {D : Type*} [Zero D] :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) (bulk : J → H) (odd : J → Bool)
      (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (hadd : ∀ (d : D) (k : ℕ) (pre post : List H) (x y : H),
        correlator d k (pre ++ (x + y) :: post) =
          correlator d k (pre ++ x :: post) + correlator d k (pre ++ y :: post))
      (hsmul : ∀ (d : D) (k : ℕ) (pre post : List H) (c : Polynomial ℂ) (x : H),
        correlator d k (pre ++ (c • x) :: post) = c • correlator d k (pre ++ x :: post))
      (basis : Fin N → H) (f : Fin N →₀ Polynomial ℂ) (aOdd : Bool) (d : D) (m : J →₀ ℕ)
      (zPower : ℕ),
      genusZeroFundamentalSolution pairing bulk odd correlator
          (f.sum fun a c => c • basis a) aOdd d m zPower =
        f.sum fun a c => c • genusZeroFundamentalSolution pairing bulk odd correlator
          (basis a) aOdd d m zPower := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro pairing bulk odd correlator hadd hsmul basis f aOdd d m zPower
  classical
  have hcompat : ∀ (q : ℚ) (x : Module.Dual (Polynomial ℂ) H),
      q • x = (algebraMap ℚ (Polynomial ℂ) q) • x := fun q x =>
    (IsScalarTower.algebraMap_smul (Polynomial ℂ) q x).symm
  rcases zPower with _ | k
  · by_cases hdm : d = 0 ∧ m = 0
    · have hfun : (fun (a : Fin N) (c : Polynomial ℂ) => c • genusZeroFundamentalSolution pairing bulk odd correlator
            (basis a) aOdd d m 0) = (fun (a : Fin N) (c : Polynomial ℂ) => c • basis a) := by
        funext a
        funext c
        unfold genusZeroFundamentalSolution
        simp [hdm]
      rw [hfun]
      unfold genusZeroFundamentalSolution
      simp [hdm]
    · have hfun : (fun (a : Fin N) (c : Polynomial ℂ) => c • genusZeroFundamentalSolution pairing bulk odd correlator
            (basis a) aOdd d m 0) = (fun (_a : Fin N) (_c : Polynomial ℂ) => (0 : H)) := by
        funext a
        funext c
        unfold genusZeroFundamentalSolution
        simp [hdm]
      rw [hfun]
      unfold genusZeroFundamentalSolution
      simp [hdm]
  · by_cases hdm : d = 0 ∧ m = 0
    · have hfun : (fun (a : Fin N) (c : Polynomial ℂ) => c • genusZeroFundamentalSolution pairing bulk odd correlator
            (basis a) aOdd d m (k + 1)) = (fun (_a : Fin N) (_c : Polynomial ℂ) => (0 : H)) := by
        funext a
        funext c
        unfold genusZeroFundamentalSolution
        simp [hdm]
      rw [hfun]
      unfold genusZeroFundamentalSolution
      simp [hdm]
    · unfold genusZeroFundamentalSolution
      dsimp only
      simp only [if_neg hdm]
      have hF : (fun (word : List J) =>
            correlator d k ((f.sum fun a c => c • basis a) :: word.map bulk)) =
          fun (word : List J) => f.sum fun (a : Fin N) (c : Polynomial ℂ) => c • correlator d k (basis a :: word.map bulk) :=
        funext fun word => eval_slot_basis (Z := Z) basis (fun L => correlator d k L)
          (fun pre post x y => hadd d k pre post x y)
          (fun pre post c x => hsmul d k pre post c x)
          f [] (word.map bulk)
      rw [hF]
      rw [descendantBulkCoefficient_finsupp_sum hcompat odd m f
        (fun (a : Fin N) (word : List J) => correlator d k (basis a :: word.map bulk))]
      rw [LinearEquiv.map_finsupp_sum_smul pairing.symm f
        (fun a => descendantBulkCoefficient odd m (fun word =>
          correlator d k (basis a :: word.map bulk)))]
      rw [Finsupp.sum_smul_smul]
      have hfun : (fun (a : Fin N) (c : Polynomial ℂ) =>
            ((-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0) * c) •
              pairing.symm (descendantBulkCoefficient odd m (fun word =>
                correlator d k (basis a :: word.map bulk)))) =
          fun (a : Fin N) (c : Polynomial ℂ) =>
            c • (-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0) •
              pairing.symm (descendantBulkCoefficient odd m (fun word =>
                correlator d k (basis a :: word.map bulk))) := by
        funext a
        funext c
        rw [smul_smul, mul_comm]
      rw [hfun]

end HodgeAtoms
