module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.exchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.marked_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The ordinary cohomology ring has a finite homogeneous basis which contains the unit. -/
theorem exists_homogeneous_basis_with_unit (Y : SmoothProjectiveComplexVariety) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (deg : Fin N → ℕ) (u : Fin N), (∀ a, ∃ x, b a = DirectSum.of _ (deg a) x) ∧
        b u = 1 ∧ deg u = 0 := by
  obtain ⟨N₀, b₀, deg₀, -⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  have : FiniteDimensional ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Finite.of_basis b₀
  have hne : (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ≠ 0 := by
    intro h
    have : AlgebraicGeometry.IsIntegral Y.over.left := Y.isIntegral
    have : Smooth Y.over.hom := Y.smooth
    have : LocallyOfFiniteType Y.over.hom := inferInstance
    obtain ⟨p⟩ : Nonempty (ComplexPoint Y.over) := inferInstance
    rw [one_ordinaryCohomologyRing] at h
    have h0 := DirectSum.of_injective (β := fun n : ℕ =>
      ((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0 (h.trans (map_zero _).symm)
    have he := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ)
      (X := TopCat.of (ComplexPoint Y.over)) p
    rw [h0, map_zero] at he
    exact zero_ne_one he
  obtain ⟨L, hL, b, e, hb, hbv, he⟩ := exists_homogeneousBasis_extending (K := ℂ)
    (V := fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0
    (fun _ => (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (fun _ => 0)
    (fun _ => ⟨_, one_ordinaryCohomologyRing _⟩)
    (linearIndependent_unique_iff (ι := Fin 1) |>.mpr hne)
  exact ⟨L + 1, b, e, _, hb, hbv 0, he 0⟩

/-- The solution value `M(τ)v` to first order in the bulk variables, on a ray of exponents `k • q`
where `τ` vanishes and `v` is the unit at the trivial bulk monomial. Curve classes may have
exponents on the ray. If the first-order part of `v` along `x` vanishes at all lower exponents of
the ray, then the first-order part of the value at `z ≥ -1` is the first-order part of `v`
together with the first-order part of `τ` at `z = -1`. -/
@[blueprint "ordinary_fourier_solution_ray_linear_value"]
theorem ordinaryFourierSolution_ray_linear_value (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (C : AddSubmonoid L) (q : L)
    (hray : ∀ a ∈ C, ∀ c ∈ C, ∀ k : ℕ, a + c = k • q → ∃ i j : ℕ, a = i • q ∧ c = j • q ∧ i + j = k)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (hsupp : ∀ (l : L) (m : J →₀ ℕ), l ∉ C → τ l m = 0 ∧ v l m = 0)
    (hτ0 : ∀ i : ℕ, τ (i • q) 0 = 0)
    (hv0 : ∀ i : ℕ, v (i • q) 0 = if i = 0 then 1 else 0)
    (x : J →₀ ℂ) (k₀ : ℕ)
    (hP : ∀ i < k₀, x.sum (fun j c => c • v (i • q) (Finsupp.single j 1)) = 0)
    (z : ℤ) (hz : -1 ≤ z) :
    x.sum (fun j c => c • out (k₀ • q) (Finsupp.single j 1) z) =
      (if 0 ≤ z then
        (x.sum fun j c => c • v (k₀ • q) (Finsupp.single j 1)).coeff z.toNat else 0) +
      (if z = -1 then x.sum fun j c => c • τ (k₀ • q) (Finsupp.single j 1) else 0) := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  obtain ⟨B, cor, hIn, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree
    exponent character τ v out).mp hVal
  obtain ⟨N, b, deg, u, hdeg, hu, hdu⟩ := exists_homogeneous_basis_with_unit Y
  have hout : x.sum (fun j c => c • out (k₀ • q) (Finsupp.single j 1) z) =
      x.sum fun j c => c • ∑ᶠ t, ordinaryFourierSolutionRawTerm bulkDegree exponent character
        b deg B cor τ v (k₀ • q) (Finsupp.single j 1) z t :=
    Finset.sum_congr rfl fun j _ => congrArg (x j • ·)
      (hall N b deg hdeg (k₀ • q) (Finsupp.single j 1) z).2
  let t' : L → Bool → H := fun l f =>
    cond f (x.sum fun j c => c • τ l (Finsupp.single j 1)) (τ l 0)
  let v' : L → Bool → Polynomial H := fun l f =>
    cond f (x.sum fun j c => c • v l (Finsupp.single j 1)) (v l 0)
  let M : Fin N → effectiveNumericalCurveClasses Y.structureMap → (Fin N →₀ ℕ) → ℕ → H :=
    fun a d m p => genusZeroFundamentalSolution B b (fun i => decide (deg i % 2 = 1)) cor (b a)
      (decide (deg a % 2 = 1)) d m p
  let W : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (L × Bool) ×
      List (Fin N × (L × Bool)) → H := fun s =>
    if exponent s.1 + (s.2.2.2.1.1 + (s.2.2.2.2.map fun y => y.2.1).sum) ≠ k₀ • q ∨
        (s.2.2.2.1.2 :: s.2.2.2.2.map fun y => y.2.2).count true ≠ 1 ∨ (s.2.1 : ℤ) < z ∨
        ¬ (s.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) then 0
    else (character s.1 * (b.repr ((v' s.2.2.2.1.1 s.2.2.2.1.2).coeff s.2.1) s.2.2.1 *
        (s.2.2.2.2.map fun y => b.repr (t' y.2.1 y.2.2) y.1).prod)) •
      M s.2.2.1 s.1 ((s.2.2.2.2.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
        ((s.2.1 : ℤ) - z).toNat
  rw [hout, sum_finsum_rawTerm_single bulkDegree exponent character b deg B cor τ v (k₀ • q) z x
    t' v' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun j => (hall N b deg hdeg (k₀ • q) (Finsupp.single j 1) z).1) W
    (fun _ _ _ _ _ _ => rfl)]
  refine finsum_marked_ray exponent character b u hu M ?_ ?_ ?_ C q hray hexC hex0 hex00 hchar
    t' v' k₀ ?_ hτ0 hv0 hP z hz W (fun _ _ _ _ _ _ => rfl)
  · intro a d m
    refine (genusZeroFundamentalSolution_zero _ _ _ _ _ _ _ _).trans ?_
    congr
  · intro a j
    exact (genusZeroFundamentalSolution_succ _ _ _ _ _ _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  · intro i d
    have h := basisSolution_unit_derivative Y b deg hdeg B cor hIn u hu hdu i d 0 0
      fun _ _ => Nat.zero_le _
    dsimp only at h
    rw [fourierLeftBulkCoefficient_zero, Int.cast_one, one_smul, zero_add, zero_add,
      basisSolution_def, basisSolution_zero] at h
    refine h.trans ?_
    by_cases hd : d = 0
    · rw [ite_eq_left ⟨hd, rfl⟩, ite_eq_left hd]
    · rw [ite_eq_right fun h' => hd h'.1, ite_eq_right hd]
  · intro l f hl
    have h := fun m => hsupp l m hl
    cases f
    · exact h 0
    · exact ⟨Finset.sum_eq_zero fun j _ =>
          (congrArg (x j • ·) (h (Finsupp.single j 1)).1).trans (smul_zero _),
        Finset.sum_eq_zero fun j _ =>
          (congrArg (x j • ·) (h (Finsupp.single j 1)).2).trans (smul_zero _)⟩

/-- If moreover the first-order part of the value along `x` has no nonnegative powers of `z` except
possibly none, then the first-order part of `τ` on the ray is the `z⁻¹` coefficient of the first
order part of the value. -/
@[blueprint "ordinary_fourier_solution_ray_linear_parameter"]
theorem ordinaryFourierSolution_ray_linear_parameter (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (C : AddSubmonoid L) (q : L)
    (hray : ∀ a ∈ C, ∀ c ∈ C, ∀ k : ℕ, a + c = k • q → ∃ i j : ℕ, a = i • q ∧ c = j • q ∧ i + j = k)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (hsupp : ∀ (l : L) (m : J →₀ ℕ), l ∉ C → τ l m = 0 ∧ v l m = 0)
    (hτ0 : ∀ i : ℕ, τ (i • q) 0 = 0)
    (hv0 : ∀ i : ℕ, v (i • q) 0 = if i = 0 then 1 else 0)
    (x : J →₀ ℂ)
    (hnn : ∀ k n : ℕ, x.sum (fun j c => c • out (k • q) (Finsupp.single j 1) (n : ℤ)) = 0) :
    ∀ k : ℕ, x.sum (fun j c => c • τ (k • q) (Finsupp.single j 1)) =
      x.sum (fun j c => c • out (k • q) (Finsupp.single j 1) (-1)) := by
  have hv : ∀ k : ℕ, x.sum (fun j c => c • v (k • q) (Finsupp.single j 1)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      refine Polynomial.ext fun n => ?_
      have h := ordinaryFourierSolution_ray_linear_value Y bulkDegree exponent character τ v out
        hVal C q hray hexC hex0 hex00 hchar hsupp hτ0 hv0 x k ih (n : ℤ) (by omega)
      rw [hnn, ite_eq_left (by omega), ite_eq_right (by omega), add_zero, Int.toNat_natCast] at h
      rw [Polynomial.coeff_zero]
      exact h.symm
  intro k
  have h := ordinaryFourierSolution_ray_linear_value Y bulkDegree exponent character τ v out
    hVal C q hray hexC hex0 hex00 hchar hsupp hτ0 hv0 x k (fun i _ => hv i) (-1) le_rfl
  rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add] at h
  exact h.symm

end HodgeAtoms
