module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkNormalMonomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile

public section

open scoped BigOperators TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- The basis vectors of a filtered admissible substitution are parity-homogeneous:
`φ l` lies in the parity piece indexed by the degree of `l` modulo 2. -/
theorem basis_mem {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (l : L) : φ l ∈ 𝒱 ((deg l : ZMod 2)) := by
  unfold filteredActualQuantumCoefficientSubstitution at hfil
  obtain ⟨_, _, _, _, _, _, _, hφmem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hfil
  exact hφmem l

/-- The evaluated product of a filtered admissible substitution on homogeneous pure
tensors is the Koszul-signed scalar multiple of its values on unit pure tensors. -/
theorem star_tmul {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (i j k l : ZMod 2) (x y : A) (α β : V)
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hα : α ∈ 𝒱 k) (hβ : β ∈ 𝒱 l) :
    star (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
      ((-1 : A) ^ (k.val * j.val) * (x * y)) • star (1 ⊗ₜ[ℂ] α) (1 ⊗ₜ[ℂ] β) := by
  unfold filteredActualQuantumCoefficientSubstitution at hfil
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstar, _, _, _⟩ :=
    hfil
  exact hstar i j k l x y α β hx hy hα hβ

/-- The coefficient algebra of a filtered admissible substitution is supercommutative
for its parity grading: homogeneous coefficients of parities `i` and `j` commute up
to the Koszul sign. -/
theorem supercommute {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (i j : ZMod 2) (x y : A) (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    x * y = (-1 : A) ^ (i.val * j.val) * (y * x) := by
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hfil
  obtain ⟨_, _, _, _, _, _, hsuper, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hfil
  exact hsuper i j x y hx hy

/-- A bidegree piece of the coefficient algebra of a filtered admissible substitution
lies in the corresponding parity piece. -/
theorem grading_mem_parity {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (d : ℤ) (p : ZMod 2) (x : A) (hx : x ∈ grading (d, p)) : x ∈ 𝒜 p := by
  unfold filteredActualQuantumCoefficientSubstitution at hfil
  obtain ⟨_, _, _, _, _, h6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfil
  exact h6 d p x hx

/-- The parameter coordinates of a filtered admissible substitution lie in the
bidegree pieces of total degree two prescribed by the degrees of the basis. -/
theorem u_mem_grading {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (l : L) : u l ∈ grading (2 - deg l, (deg l : ZMod 2)) := by
  unfold filteredActualQuantumCoefficientSubstitution at hfil
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfil
  exact (h13 l).2


/-- Unfolding API for the sealed filtered substitution predicate: turns a proof of
`filteredActualQuantumCoefficientSubstitution` into its defining conjunction. -/
theorem unfolding
    {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hpred : filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F φ l₀ deg B d_dual BA
      pair c_Y a u h v u' exp_v c_eval star) :
  let w' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℤ := fun l => deg l.1
  let par : L → ZMod 2 := fun l => (deg l : ZMod 2)
  let monomial_u' (I : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) : A :=
    (((Finset.univ : Finset {l : L // l ≠ l₀ ∧ deg l ≠ 2}).sort (· ≤ ·)).map
      (fun l => (u' l) ^ (I l))).prod
  Antitone F ∧
  (∀ c : ℂ, algebraMap ℂ A c ∈ grading (0, 0)) ∧
  (∀ x : A, (∀ n, x ∈ F n) → x = 0) ∧
  (∀ w : ℤ, TauCeti.IsCompleteFiltration (fun n =>
    ((F n).restrictScalars ℂ).comap (⨆ p : ZMod 2, grading (w, p)).subtype)) ∧
  deg l₀ = 0 ∧
  (∀ (d : ℤ) (p : ZMod 2) (x : A), x ∈ grading (d, p) → x ∈ 𝒜 p) ∧
  (∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
    x * y = (-1 : A) ^ (i.val * j.val) * (y * x)) ∧
  (∀ l : L, φ l ∈ 𝒱 (par l)) ∧
  B.Nondegenerate ∧
  (∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ 0 → B x y = 0) ∧
  (∀ i j : L, B (d_dual i) (φ j) = if j = i then 1 else 0) ∧
  (∀ (i j k l : ZMod 2) (x y : A) (α β : V),
    x ∈ 𝒜 i → y ∈ 𝒜 j → α ∈ 𝒱 k → β ∈ 𝒱 l →
    BA (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
      (-1 : A) ^ (k.val * j.val) * (x * y * algebraMap ℂ A (B α β))) ∧
  (∀ l : L, (φ.constr ℂ u) (φ l) = u l ∧
    u l ∈ grading (2 - deg l, (deg l : ZMod 2))) ∧
  (∀ l : {l : L // l ≠ l₀ ∧ deg l = 2},
    u l.1 = algebraMap ℂ A (h l) + v l ∧ v l ∈ grading (0, 0)) ∧
  (∀ l : {l : L // l ≠ l₀ ∧ deg l ≠ 2},
    u l.1 = u' l ∧ u' l ∈ grading (2 - deg l.1, (deg l.1 : ZMod 2))) ∧
  (∀ (l : {l : L // l ≠ l₀ ∧ deg l = 2}) (m : ℕ),
    ∃ N : ℕ, ∀ n ≥ N, (v l) ^ n ∈ F m) ∧
  (∀ d₀ : M_Y, exp_v d₀ ∈ grading (0, 0)) ∧
  (∀ (d₀ : M_Y) (m : ℕ),
    ∃ N : ℕ, ∀ n ≥ N,
      exp_v d₀ - ∑ r ∈ Finset.range n,
        (((Nat.factorial r : ℂ)⁻¹) •
          (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, (pair l d₀) • v l) ^ r) ∈ F m) ∧
  (∃ eval_u' : BulkSuperPolynomialAlgebra ℂ w' →ₗ[ℂ] A,
    eval_u' 1 = 1 ∧
    (∀ P Q : BulkSuperPolynomialAlgebra ℂ w', eval_u' (P * Q) = eval_u' P * eval_u' Q) ∧
    (∀ j : {l : L // l ≠ l₀ ∧ deg l ≠ 2},
      eval_u' (bulkGenerator ℂ w' j) = u' j) ∧
    (∀ (m : ℕ) (ℓ : Fin m → {l : L // l ≠ l₀ ∧ deg l ≠ 2}),
      eval_u' ((List.ofFn fun a => bulkGenerator ℂ w' (ℓ a)).prod) =
        (List.ofFn fun a => u' (ℓ a)).prod) ∧
    (∀ I : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ,
      (∀ j, Odd (w' j) → I j ≤ 1) →
      eval_u' (bulkNormalMonomial ℂ w' I) = monomial_u' I) ∧
    (∀ (m : ℕ) (ℓ : Fin m → {l : L // l ≠ l₀ ∧ deg l ≠ 2})
      (I : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ),
      (∀ j, Odd (w' j) → I j ≤ 1) →
      bulkProfile ℓ = I →
      (List.ofFn fun a => u' (ℓ a)).prod =
        (bulkKoszulSign w' ℓ : ℤ) • monomial_u' I)) ∧
  (∀ (i j k : L) (m : ℕ),
    {p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) |
      (a i j k p.1 p.2 *
        Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
        (c_Y p.1 * exp_v p.1 * monomial_u' p.2) ∉ F m}.Finite) ∧
  (∀ (i j k : L) (m : ℕ)
    (S : Finset (M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ))),
    (∀ p,
      (a i j k p.1 p.2 *
        Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
        (c_Y p.1 * exp_v p.1 * monomial_u' p.2) ∉ F m → p ∈ S) →
    c_eval i j k - ∑ p ∈ S,
      (a i j k p.1 p.2 *
        Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
        (c_Y p.1 * exp_v p.1 * monomial_u' p.2) ∈ F m) ∧
  (∀ (i j k l : ZMod 2) (x y : A) (α β : V),
    x ∈ 𝒜 i → y ∈ 𝒜 j → α ∈ 𝒱 k → β ∈ 𝒱 l →
    star (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
      ((-1 : A) ^ (k.val * j.val) * (x * y)) • star (1 ⊗ₜ[ℂ] α) (1 ⊗ₜ[ℂ] β)) ∧
  (∀ i j k : L,
    BA (star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j)) (1 ⊗ₜ[ℂ] φ k) = c_eval i j k) ∧
  (∀ i j : L,
    star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j) = ∑ k : L, c_eval i j k • (1 ⊗ₜ[ℂ] d_dual k)) ∧
  (∀ star' : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V),
    (∀ (i j k l : ZMod 2) (x y : A) (α β : V),
      x ∈ 𝒜 i → y ∈ 𝒜 j → α ∈ 𝒱 k → β ∈ 𝒱 l →
      star' (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
        ((-1 : A) ^ (k.val * j.val) * (x * y)) • star' (1 ⊗ₜ[ℂ] α) (1 ⊗ₜ[ℂ] β)) →
    (∀ i j k : L,
      BA (star' (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j)) (1 ⊗ₜ[ℂ] φ k) = c_eval i j k) →
    star' = star) := by
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hpred
  exact hpred

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
