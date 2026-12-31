module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.euler_operator_basis_independent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_quantum_kappa_multiplication_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- At bulk exponent `0` the restricted product coefficient is the three-point correlator. -/
theorem restrictedProductCoefficient_zero
    (Y : SmoothProjectiveComplexVariety) (s m : ℕ)
    (φ : Fin (s + 1) →
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (α β γ :
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    restrictedProductCoefficient Y s m φ δ α β γ 0 =
      numericalPrimaryCorrelator Y 3 δ ![α, β, γ] := by
  have aux : ∀ (l : List (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))), l = [] →
      numericalPrimaryCorrelator Y (3 + l.length) δ (Fin.append ![α, β, γ] l.get) =
        numericalPrimaryCorrelator Y 3 δ ![α, β, γ] := by
    rintro l rfl
    change numericalPrimaryCorrelator Y 3 δ _ = _
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold restrictedProductCoefficient
  simp only [Finsupp.coe_zero, Pi.zero_apply, List.replicate_zero,
    List.nil_append, Finsupp.prod_zero_index, Nat.cast_one, div_one]
  exact aux _ (by simp)

/-- Pairing the matrix of the restricted quantum Euler operator against a class `z` and reading
the coefficient at a curve class `β` and bulk exponent `0` gives the three-point correlator of
`c₁(T_Y)`, the input class and `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_bulk_pairing"]
theorem restrictedQuantumEulerOperator_zeroBulk_pairing
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) M
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let B := (canonicalPoincarePairing Y).1
    let toHC := complexBettiToTauCeti T
    let c₁ : X := DirectSum.of (fun r => Singular.Cohomology ℂ T r) 2
      (complexifiedTangentChernClass Y)
    ∀ (J : Type) [Fintype J] (v : J → X) (N : Matrix J J Cbar),
      IsScalarExtensionMatrix (k := ℂ) κ v N →
      ∀ (j : J) (z : X) (β : M),
        ∑ l, B (v l) z * (N l j).coeff β 0 =
          numericalPrimaryCorrelator Y 3 β ![toHC c₁, toHC (v j), toHC z] := by
  intro T X M Cbar κ B toHC c₁ J _ v N hN j z β
  let S := restrictedCorrelatorSeries Y A hA s m φ
  have hS : ∃ Tr : X →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] Cbar, ∀ x y z, Tr x y z = S x y z := by
    choose Tc hTc using fun (d : M)
        (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) =>
      exists_trilinear_restrictedProductCoefficient Y s m
        (fun j => toHC (restrictedBulkInsertion Y s φ j)) d ex
    have hcoef : ∀ (x y z : X) d ex,
        MvPowerSeries.coeff ex ((S x y z).coeff d) = Tc d ex (toHC x) (toHC y) (toHC z) := by
      intro x y z d ex
      rw [hTc]
      rfl
    refine exists_trilinear_of_slots S ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      (apply TauCeti.NovikovSeries.ext; intro d; ext ex
       simp [hcoef, TauCeti.NovikovSeries.coeff_add, TauCeti.NovikovSeries.coeff_smul])
  obtain ⟨Tr, hTr⟩ := hS
  have hconstr : (e.constr ℂ (fun a => e.constr ℂ (fun c => e.constr ℂ (fun d =>
      S (e a) (e c) (e d))))) = Tr := by
    refine e.ext fun a => e.ext fun c => e.ext fun d => ?_
    simp [hTr]
  let co : Cbar →ₗ[ℂ] ℂ :=
    { toFun := fun f => MvPowerSeries.coeff 0 (f.coeff β)
      map_add' := fun a b =>
        (congrArg (MvPowerSeries.coeff 0) (TauCeti.NovikovSeries.coeff_add a b β)).trans
          (map_add (MvPowerSeries.coeff 0) _ _)
      map_smul' := fun c a =>
        (congrArg (MvPowerSeries.coeff 0) (TauCeti.NovikovSeries.coeff_smul c a β)).trans
          (map_smul (MvPowerSeries.coeff 0) c _) }
  have hcoX : ∀ (w : Option {i : Fin (s + 1) // m < i.val}) (g : Cbar),
      co ((TauCeti.NovikovSeries.single 0 (MvPowerSeries.X w) : Cbar) * g) = 0 := by
    intro w g
    change MvPowerSeries.coeff 0 ((TauCeti.NovikovSeries.single 0 (MvPowerSeries.X w) * g).coeff β) = 0
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul]
    exact MvPowerSeries.coeff_zero_X_mul _ w
  have hcoTr : co (Tr c₁ (v j) z) =
      numericalPrimaryCorrelator Y 3 β ![toHC c₁, toHC (v j), toHC z] := by
    rw [hTr]
    exact restrictedProductCoefficient_zero Y s m
      (fun j => toHC (restrictedBulkInsertion Y s φ j)) β _ _ _
  let u : Cbar := TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)
  let unit : X := DirectSum.of (fun r => Singular.Cohomology ℂ T r) 0
    (Singular.cohomologyUnitZero ℂ T)
  let compareC (r : ℕ) :
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
        Singular.Cohomology ℂ T r :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let uliftC (r : ℕ) :=
    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans (compareC r)
  let toX := DirectSum.congrLinearEquiv (fun r => uliftC r)
  let φ' : {i : Fin (s + 1) // m < i.val} → X := fun i => toX (φ i.1).val
  let t : {i : Fin (s + 1) // m < i.val} → Cbar := fun i =>
    ((1 : ℂ) - (deg i.1 : ℂ) / 2) •
      (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i)) : Cbar)
  have hEC : restrictedEulerClass Y A s m φ deg =
      (c₁ ⊗ₜ[ℂ] (1 : Cbar)) + (unit ⊗ₜ[ℂ] u) +
        ∑ i ∈ Finset.univ, φ' i ⊗ₜ[ℂ]
          (((1 : ℂ) - (((0 : {i : Fin (s + 1) // m < i.val} → ℤ) i : ℤ) : ℂ)) • t i) := by
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero, one_smul]
    unfold restrictedEulerClass
    rfl
  have hco_t : ∀ i (g : Cbar),
      co ((((1 : ℂ) - (((0 : {i : Fin (s + 1) // m < i.val} → ℤ) i : ℤ) : ℂ)) • t i) * g) = 0 := by
    intro i g
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero, one_smul]
    have hsm : t i * g = ((1 : ℂ) - (deg i.1 : ℂ) / 2) •
        ((TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i)) : Cbar) * g) :=
      Algebra.smul_mul_assoc _ _ _
    rw [hsm, map_smul, hcoX, smul_zero]
  have hchar := restrictedQuantumKappaMultiplication_pairing_characterization e B
    (canonicalPoincarePairing Y).2 Tr c₁ unit (v j) z φ' u t
    (0 : {i : Fin (s + 1) // m < i.val} → ℤ) Finset.univ
  have hκ : restrictedQuantumKappaMultiplication e B (canonicalPoincarePairing Y).2 Tr c₁ unit φ'
      u t (0 : {i : Fin (s + 1) // m < i.val} → ℤ) Finset.univ (v j ⊗ₜ[ℂ] (1 : Cbar)) =
      κ (v j ⊗ₜ[ℂ] (1 : Cbar)) := by
    rw [restrictedQuantumKappaMultiplication_apply, ← hEC, ← hconstr]
    rfl
  rw [hκ, hN j] at hchar
  have hL : (B.baseChange Cbar) ((TensorProduct.comm ℂ Cbar X).symm
      (∑ l, v l ⊗ₜ[ℂ] N l j)) ((1 : Cbar) ⊗ₜ[ℂ] z) = ∑ l, B (v l) z • N l j := by
    rw [map_sum]
    refine (map_sum ((B.baseChange Cbar).flip ((1 : Cbar) ⊗ₜ[ℂ] z)) _ _).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    change (B.baseChange Cbar) (N l j ⊗ₜ[ℂ] v l) ((1 : Cbar) ⊗ₜ[ℂ] z) = _
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one]
  rw [hL] at hchar
  have happ := congrArg co hchar
  rw [map_sum, map_add, map_add, map_sum, hcoTr, hcoX] at happ
  simp only [hco_t, Finset.sum_const_zero, add_zero, map_smul, smul_eq_mul] at happ
  exact happ

end HodgeAtoms
