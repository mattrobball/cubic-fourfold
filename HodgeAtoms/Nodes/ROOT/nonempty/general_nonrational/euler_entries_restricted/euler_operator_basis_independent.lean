module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A function of three vectors that is additive and homogeneous in each slot is a trilinear
map. -/
theorem exists_trilinear_of_slots {R E F : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F] (S : E → E → E → F)
    (a1 : ∀ x x' y z, S (x + x') y z = S x y z + S x' y z)
    (s1 : ∀ (r : R) x y z, S (r • x) y z = r • S x y z)
    (a2 : ∀ x y y' z, S x (y + y') z = S x y z + S x y' z)
    (s2 : ∀ (r : R) x y z, S x (r • y) z = r • S x y z)
    (a3 : ∀ x y z z', S x y (z + z') = S x y z + S x y z')
    (s3 : ∀ (r : R) x y z, S x y (r • z) = r • S x y z) :
    ∃ T : E →ₗ[R] E →ₗ[R] E →ₗ[R] F, ∀ x y z, T x y z = S x y z :=
  ⟨LinearMap.mk₂ R
    (fun x y => { toFun := S x y, map_add' := a3 x y, map_smul' := fun r z => s3 r x y z })
    (fun x x' y => LinearMap.ext fun z => a1 x x' y z)
    (fun r x y => LinearMap.ext fun z => s1 r x y z)
    (fun x y y' => LinearMap.ext fun z => a2 x y y' z)
    (fun r x y => LinearMap.ext fun z => s2 r x y z), fun _ _ _ => rfl⟩

/-- A multilinear map on `3 + n` slots with the last `n` slots fixed is trilinear in the first
three slots. -/
theorem exists_trilinear_of_multilinear {R E F : Type*} [CommSemiring R] [AddCommMonoid E]
    [Module R E] [AddCommMonoid F] [Module R F] {n : ℕ}
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (3 + n) => E) F) (b : Fin n → E) :
    ∃ T : E →ₗ[R] E →ₗ[R] E →ₗ[R] F, ∀ x y z, T x y z = g (Fin.append ![x, y, z] b) := by
  have upd : ∀ (w : Fin 3 → E) (p : Fin 3) (x : E),
      Fin.append (Function.update w p x) b =
        Function.update (Fin.append w b) (Fin.castAdd n p) x := by
    intro w p x
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · by_cases h : a = p
      · subst h; simp
      · have h' : Fin.castAdd n a ≠ Fin.castAdd n p := fun hc => h (Fin.castAdd_injective _ _ hc)
        simp [Function.update_of_ne h, Function.update_of_ne h']
    · have h' : Fin.natAdd 3 a ≠ Fin.castAdd n p := by
        intro hc
        have := congrArg Fin.val hc
        simp at this
        omega
      simp [Function.update_of_ne h']
  have h0 : ∀ x₀ x y z : E, Fin.append ![x, y, z] b =
      Function.update (Fin.append ![x₀, y, z] b) (Fin.castAdd n 0) x := by
    intro x₀ x y z
    rw [← upd]; congr 1; funext i; fin_cases i <;> simp
  have h1 : ∀ x y₀ y z : E, Fin.append ![x, y, z] b =
      Function.update (Fin.append ![x, y₀, z] b) (Fin.castAdd n 1) y := by
    intro x y₀ y z
    rw [← upd]; congr 1; funext i; fin_cases i <;> simp
  have h2 : ∀ x y z₀ z : E, Fin.append ![x, y, z] b =
      Function.update (Fin.append ![x, y, z₀] b) (Fin.castAdd n 2) z := by
    intro x y z₀ z
    rw [← upd]; congr 1; funext i; fin_cases i <;> simp
  refine exists_trilinear_of_slots (fun x y z => g (Fin.append ![x, y, z] b)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x x' y z
    have h := g.map_update_add (Fin.append ![x, y, z] b) (Fin.castAdd n 0) x x'
    rw [← h0, ← h0, ← h0] at h
    exact h
  · intro r x y z
    have h := g.map_update_smul (Fin.append ![x, y, z] b) (Fin.castAdd n 0) r x
    rw [← h0, ← h0] at h
    exact h
  · intro x y y' z
    have h := g.map_update_add (Fin.append ![x, y, z] b) (Fin.castAdd n 1) y y'
    rw [← h1, ← h1, ← h1] at h
    exact h
  · intro r x y z
    have h := g.map_update_smul (Fin.append ![x, y, z] b) (Fin.castAdd n 1) r y
    rw [← h1, ← h1] at h
    exact h
  · intro x y z z'
    have h := g.map_update_add (Fin.append ![x, y, z] b) (Fin.castAdd n 2) z z'
    rw [← h2, ← h2, ← h2] at h
    exact h
  · intro r x y z
    have h := g.map_update_smul (Fin.append ![x, y, z] b) (Fin.castAdd n 2) r z
    rw [← h2, ← h2] at h
    exact h

/-- The restricted product coefficient is trilinear in its three external insertions. -/
theorem exists_trilinear_restrictedProductCoefficient
    (Y : SmoothProjectiveComplexVariety) (s m : ℕ)
    (φ : Fin (s + 1) →
      ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    ∃ T : (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
        (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
        (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ] ℂ,
      ∀ α β γ, T α β γ = restrictedProductCoefficient Y s m φ δ α β γ ex := by
  obtain ⟨n, g, b, c, h⟩ : ∃ (n : ℕ)
      (g : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (3 + n) =>
        ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) ℂ)
      (b : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (c : ℂ),
      ∀ α β γ, restrictedProductCoefficient Y s m φ δ α β γ ex =
        g (Fin.append ![α, β, γ] b) / c :=
    ⟨_, numericalPrimaryCorrelator Y _ δ, _, _, fun _ _ _ => rfl⟩
  obtain ⟨T, hT⟩ := exists_trilinear_of_multilinear g b
  refine ⟨(c⁻¹) • T, fun α β γ => ?_⟩
  simp [h, hT, div_eq_inv_mul]

/-- The restricted quantum Euler operator does not depend on the auxiliary basis of the full
cohomology used to build it. -/
theorem restrictedQuantumEulerOperator_basis_independent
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
    (L L' : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (e' : Module.Basis (Fin (L' + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e =
      restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L' e' := by
  let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
  let S := restrictedCorrelatorSeries Y A hA s m φ
  have hS : ∃ T : X →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] _, ∀ x y z, T x y z = S x y z := by
    let toHC := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    choose Tc hTc using fun (d : effectiveNumericalCurveClasses Y.structureMap)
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
  obtain ⟨T, hT⟩ := hS
  have hconstr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ X),
      (b.constr ℂ (fun a => b.constr ℂ (fun c => b.constr ℂ (fun d => S (b a) (b c) (b d))))) =
        T := by
    intro ι _ _ b
    refine b.ext fun a => b.ext fun c => b.ext fun d => ?_
    simp [hT]
  unfold restrictedQuantumEulerOperator restrictedProduct restrictedProductValue
  rw [show (e.constr ℂ fun a => e.constr ℂ fun b => e.constr ℂ fun c =>
      restrictedCorrelatorSeries Y A hA s m φ (e a) (e b) (e c)) = T from hconstr e,
    show (e'.constr ℂ fun a => e'.constr ℂ fun b => e'.constr ℂ fun c =>
      restrictedCorrelatorSeries Y A hA s m φ (e' a) (e' b) (e' c)) = T from hconstr e',
    restrictedFiniteDualProduct_basis_independent e e']

end HodgeAtoms
