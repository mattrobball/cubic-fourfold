module

public import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Whitney
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

public section

open Bundle CategoryTheory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-!
# The Euler class of an iterated Whitney sum of a complex line bundle

For a complex line bundle `E → B`, the `n`-fold Whitney sum `E ⊕ … ⊕ E` is the
`n + 1`-fold fiberwise product bundle built by recursion. Its complex Euler class is the
`n + 1`-fold cup product of the Euler class of `E` with itself, by the Whitney formula
`TauCeti.complexEulerClass_prod` applied inductively.

The rank-`r` case is used for the Borel associated bundle of a weight-`-1` line over a point,
which is what the `master_borel_support_restrictions` argument needs at one point of `Z`.
-/

/-- The fibre model of the `n`-fold Whitney sum of complex line bundles: a nested product of
`n + 1` copies of `ℂ` (`n = 0` is a single copy of `ℂ`). -/
abbrev iteratedWhitneyFibre : ℕ → Type
  | 0 => ℂ
  | n + 1 => iteratedWhitneyFibre n × ℂ

/-- The `n`-fold Whitney sum `E ⊕ … ⊕ E` of a complex line bundle `E → B`, as a family of
fibres; it carries the direct-sum bundle structure at each stage. -/
abbrev iteratedWhitney {B : Type} (E : B → Type) : ℕ → B → Type
  | 0 => E
  | n + 1 => iteratedWhitney E n ×ᵇ E

noncomputable instance normAddCommGroupIteratedWhitneyFibre (n : ℕ) :
    NormedAddCommGroup (iteratedWhitneyFibre n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance normSpaceRealIteratedWhitneyFibre (n : ℕ) :
    NormedSpace ℝ (iteratedWhitneyFibre n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance normSpaceComplexIteratedWhitneyFibre (n : ℕ) :
    NormedSpace ℂ (iteratedWhitneyFibre n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance isScalarTowerRealComplexIteratedWhitneyFibre (n : ℕ) :
    IsScalarTower ℝ ℂ (iteratedWhitneyFibre n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance finiteDimensionalIteratedWhitneyFibre (n : ℕ) :
    FiniteDimensional ℂ (iteratedWhitneyFibre n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance addCommGroupIteratedWhitney {B : Type} (E : B → Type)
    [∀ b, AddCommGroup (E b)] (n : ℕ) (b : B) :
    AddCommGroup (iteratedWhitney E n b) := by
  induction n with
  | zero =>
    exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance moduleComplexIteratedWhitney {B : Type} (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] (n : ℕ) (b : B) :
    Module ℂ (iteratedWhitney E n b) := by
  induction n with
  | zero =>
    exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance moduleRealIteratedWhitney {B : Type} (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    (n : ℕ) (b : B) :
    Module ℝ (iteratedWhitney E n b) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance isScalarTowerIteratedWhitney {B : Type} (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    (n : ℕ) (b : B) :
    IsScalarTower ℝ ℂ (iteratedWhitney E n b) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance topologicalSpaceIteratedWhitney {B : Type} (E : B → Type)
    [∀ b, TopologicalSpace (E b)] (n : ℕ) (b : B) :
    TopologicalSpace (iteratedWhitney E n b) := by
  induction n with
  | zero =>
    exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance topologicalSpaceTotalSpaceIteratedWhitney {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace ℂ E)] (n : ℕ) :
    TopologicalSpace (TotalSpace (iteratedWhitneyFibre n) (iteratedWhitney E n)) := by
  induction n with
  | zero =>
    exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance fiberBundleIteratedWhitney {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (n : ℕ) :
    FiberBundle (iteratedWhitneyFibre n) (iteratedWhitney E n) := by
  induction n with
  | zero =>
    exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

noncomputable instance vectorBundleIteratedWhitney {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (n : ℕ) :
    VectorBundle ℂ (iteratedWhitneyFibre n) (iteratedWhitney E n) := by
  induction n with
  | zero =>
    exact inferInstance
  | succ n ih =>
    letI := ih
    exact inferInstance

/-- The complex rank of the `n`-fold Whitney sum of line bundles is `n + 1`. -/
theorem finrank_iteratedWhitneyFibre (n : ℕ) :
    Module.finrank ℂ (iteratedWhitneyFibre n) = n + 1 := by
  induction n with
  | zero => exact Module.finrank_self ℂ
  | succ n ih =>
    have e : (iteratedWhitneyFibre n × ℂ) ≃ₗ[ℂ] (iteratedWhitneyFibre (n + 1)) :=
      LinearEquiv.refl ℂ _
    rw [← LinearEquiv.finrank_eq e, Module.finrank_prod, ih, Module.finrank_self]

/-- The `n + 1`-fold cup product of the Euler class of a complex line bundle `E → B`,
in the degree of the Euler class of a rank-`n + 1` complex bundle. -/
noncomputable def eulerClassPower {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] (n : ℕ) :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * n + 2) :=
  Nat.rec (motive := fun n => (TopCat.of B).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * n + 2))
    (TauCeti.complexEulerClass ℂ E (Module.finrank_self ℂ))
    (fun n ih =>
      (TopCat.of B).singularCup ℤ TauCeti.integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
        (2 * n + 2) (2 * 0 + 2) (2 * (n + 1) + 2) (by omega)
        ih (TauCeti.complexEulerClass ℂ E (Module.finrank_self ℂ)))
    n

/-- **Whitney formula, iterated.** The complex Euler class of the `n`-fold Whitney sum of a
complex line bundle `E → B` is the `n + 1`-fold cup product of the Euler class of `E` with
itself. -/
theorem complexEulerClass_iteratedWhitney {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] (n : ℕ) :
    TauCeti.complexEulerClass (iteratedWhitneyFibre n) (iteratedWhitney E n)
        (finrank_iteratedWhitneyFibre n) = eulerClassPower E n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := TauCeti.complexEulerClass_prod
      (B := B) (F₁ := iteratedWhitneyFibre n) (E₁ := iteratedWhitney E n)
      (F₂ := ℂ) (E₂ := E) (r₁ := n) (r₂ := 0) (r := n + 1)
      (hF₁ := finrank_iteratedWhitneyFibre n) (hF₂ := Module.finrank_self ℂ) (by omega)
    rw [ih] at h
    exact h

end HodgeAtoms
