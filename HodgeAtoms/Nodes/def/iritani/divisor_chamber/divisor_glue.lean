module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_match
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_family
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.flow_pair
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_data.api
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.marked_seed
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.specialize_pair.api
import Mathlib.Tactic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_bounds
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_derivative
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.restrict_submonoid
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.Ring

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials

namespace HodgeAtoms

/-- Finite ordinary solutions are transported by the signed divisor transform
after the scalar quantum Riemann-Roch correction. -/
theorem divisor_glue_solution
    (Z : SmoothProjectiveComplexVariety)
    {B : Type} [LinearOrder B]
    (θ weight lambdaPower : B → ℤ)
    (hθ_odd : ∀ b : B, Odd (θ b) ↔ Odd (weight b))
    (ρHom : glueCurveGroup Z →+ ℤ)
    (ρ_C : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)

    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    (inc : LaurentPolynomial R →+* LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (hC : ∀ a : ℂ, inc (algebraMap ℂ (LaurentPolynomial R) a) =
      LaurentPolynomial.C (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) a))
    (ht : ∀ j : ℤ, inc (LaurentPolynomial.T j) = LaurentPolynomial.T j)
    (e : LaurentPolynomial R) (he : inc e = LaurentPolynomial.C ρ_C)
    {N_b : ℕ}
    (b : Module.Basis (Fin N_b) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (deg : Fin N_b → ℕ)
    (B_pair : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (cor : effectiveNumericalCurveClasses Z.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (u₀ r₀ : Fin N_b) (δ : effectiveNumericalCurveClasses Z.structureMap → ℂ)
    (N_op : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (ηr_coeff : ℂ)
    (hIn : OrdinaryFundamentalSolutionInputs Z B_pair cor)
    (hbu : b u₀ = 1) (hdu : deg u₀ = 0) (hdr_ev : Even (deg r₀))
    (hb : ∀ t, ∃ c : ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun n : ℕ => ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (deg t) c)
    (hSu : ∀ t d (P : Fin N_b →₀ ℕ) k,
      ((P u₀ : ℂ) + 1) • basisSolution Z B_pair cor b deg t (d, P + Finsupp.single u₀ 1) k =
        if k = 0 then 0 else basisSolution Z B_pair cor b deg t (d, P) (k - 1))
    (hSr : ∀ t d (P : Fin N_b →₀ ℕ) k,
      ((P r₀ : ℂ) + 1) • basisSolution Z B_pair cor b deg t (d, P + Finsupp.single r₀ 1) k =
        δ d • basisSolution Z B_pair cor b deg t (d, P) k +
          if k = 0 then 0 else N_op (basisSolution Z B_pair cor b deg t (d, P) (k - 1)))
    (hηr_deg : ηr_coeff ≠ 0 → deg r₀ = 2)
    (hδ_eq : ∀ d : effectiveNumericalCurveClasses Z.structureMap, -(ρHom d.val : ℂ) = δ d * ηr_coeff)
    (hN_pow : ∀ (i : ℕ) (x : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      (ηr_coeff ^ i) • ((N_op ^ i) x) = ρ_C ^ i * x)
    (U : Finset B)
    (V : effectiveNumericalCurveClasses Z.structureMap → (↥U →₀ ℕ) →
      LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)))
    (off : glueCurveGroup Z → (↥U →₀ ℕ) → ℤ)
    (hoff : ∀ d m, off d m = ρHom d - m.sum (fun u n => (n : ℤ) * lambdaPower u.1))
    (hV : ∀ (d : effectiveNumericalCurveClasses Z.structureMap) m j,
      j < off d.val m → (V d m).coeff j = 0)
    (t₀ : effectiveNumericalCurveClasses Z.structureMap × ℤ → (↥U →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (v₀ : effectiveNumericalCurveClasses Z.structureMap × ℤ → (↥U →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (ht₀0 : t₀ 0 0 = 0) (hv₀0 : v₀ 0 0 = Polynomial.C (1 : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (hsupp₀ : ∀ x m, x.2 < 0 ∨ (∃ u : ↥U, Odd (θ u.1) ∧ 1 < m u) → t₀ x m = 0 ∧ v₀ x m = 0)
    (hP₀ : ∀ x m,
      (∀ a : ℕ, (a : ℤ) + (letI := smoothOfRelativeDimension_dim Z
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
          m.sum (fun u count => (count : ℤ) * weight u.1)) ≠ 2 → t₀ x m a = 0) ∧
      (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + (letI := smoothOfRelativeDimension_dim Z
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
          Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
          m.sum (fun u count => (count : ℤ) * weight u.1)) ≠ 0 → ((v₀ x m).coeff n) a = 0))
    (hord₀ : OrdinaryFourierSolutionValue Z (fun u : ↥U => θ u.1) (fun d => (d, 0)) (fun _ => 1) t₀ v₀
      (fun x m p => ((V x.1 m).coeff (x.2 + off x.1.val m)).coeff p)) :
    ∃ (t : effectiveNumericalCurveClasses Z.structureMap × ℤ → (↥U →₀ ℕ) →
        OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (v : effectiveNumericalCurveClasses Z.structureMap × ℤ → (↥U →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)),
      t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) ∧
      (∀ x m, x.2 < 0 ∨ (∃ u : ↥U, Odd (θ u.1) ∧ 1 < m u) → t x m = 0 ∧ v x m = 0) ∧
      (∀ x m,
        (∀ a : ℕ, (a : ℤ) + (letI := smoothOfRelativeDimension_dim Z
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            m.sum (fun u count => (count : ℤ) * weight u.1)) ≠ 2 → t x m a = 0) ∧
        (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + (letI := smoothOfRelativeDimension_dim Z
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            m.sum (fun u count => (count : ℤ) * weight u.1)) ≠ 0 → ((v x m).coeff n) a = 0)) ∧
      OrdinaryFourierSolutionValue Z (fun u : ↥U => θ u.1) (fun d => (d, 0)) (fun _ => 1) t v
        (fun x m p => ((divisorTransform (inc e) ((scalarDelSeries e).map inc * V x.1 m)).coeff
          (x.2 + off x.1.val m)).coeff p) := by
  let D := effectiveNumericalCurveClasses Z.structureMap
  let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  let N_grp := glueCurveGroup Z
  let y (d : D) m (L : ℤ) := (V d m).coeff (L + off d.val m)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    smoothOfRelativeDimension_dim Z
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap :=
    smoothOfRelativeDimension_dim Z
  have : IsProper (Z.over.left ↘ Spec (.of Complex)) := inferInstanceAs (IsProper Z.structureMap)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.over.left ↘ Spec (.of Complex)) := smoothOfRelativeDimension_dim Z
  let Hc := integerDegreePart ℂ
    (fun k : ℕ => ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
  let ν : N_grp →+ ℤ :=
    (gradingOfCurveMonomials (k := Complex) (X := Z.over.left)
      (TopologicalSpace.dim Z.over.left) 0).comp
      { toFun := fun d => (d, 0)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  have hν_even : ∀ d : N_grp, Even (ν d) := fun d =>
    gradingOfCurveMonomials_even (k := Complex) (X := Z.over.left)
      (TopologicalSpace.dim Z.over.left) 0 (d, 0)
  have hν_eff : ∀ d : D, ν d.val =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
        Z.over (TopologicalSpace.dim Z.over.left) d := fun _ => rfl
  have hν_tan : ∀ d : D, ν d.val =
      2 * numericalTangentFirstChernDegree (k := Complex) (X := Z.over.left)
        (TopologicalSpace.dim Z.over.left) d := fun d =>
    (hν_eff d).trans (actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree
      Z.over (TopologicalSpace.dim Z.over.left) d)
  let wtL : (N_grp × ℤ) →+ ℤ :=
    (ν.comp (AddMonoidHom.fst N_grp ℤ)) + ((-2 : ℤ) • (AddMonoidHom.snd N_grp ℤ))
  have hwtL_apply : ∀ l : N_grp × ℤ, wtL l = ν l.1 - 2 * l.2 := fun l => by
    simp [wtL]
    ring
  have hwtL_even : ∀ l : N_grp × ℤ, Even (wtL l) := fun l => by
    rw [hwtL_apply]
    exact (hν_even l.1).sub (even_two_mul l.2)
  have hwtL_exp : ∀ d : D, wtL (d.val, 0) =
      2 * numericalTangentFirstChernDegree (k := Complex) (X := Z.over.left)
        (TopologicalSpace.dim Z.over.left) d := fun d => by
    rw [hwtL_apply, mul_zero, sub_zero, hν_tan]
  let θ_U : ↥U → ℤ := fun u => weight u.1
  have hθ_oddU : ∀ u : ↥U, Odd (θ u.1) ↔ Odd (θ_U u) := fun u => hθ_odd u.1
  obtain ⟨am, ham, hDfin⟩ := exists_ample_heat_rank_data Z
  let S := basisSolution Z B_pair cor b deg
  let wD : D → ℤ := fun d => 2 * numericalTangentFirstChernDegree (k := Complex)
    (X := Z.over.left) (TopologicalSpace.dim Z.over.left) d
  let A₀ : AddSubmonoid ((N_grp × ℤ) × (↥U →₀ ℕ)) := glueCone D U
  have hA₀ := glueCone_finite D am ham hDfin U
  let wt₀ : ((N_grp × ℤ) × (↥U →₀ ℕ)) →+ ℤ := glueWeight ν weight U
  let rk₀ : ((N_grp × ℤ) × (↥U →₀ ℕ)) →+ ℤ :=
    { toFun := fun g => am g.1.1 + g.1.2 + (g.2.degree : ℕ)
      map_zero' := by simp
      map_add' := fun a b => by
        show am (a.1.1 + b.1.1) + (a.1.2 + b.1.2) + (((a.2 + b.2).degree : ℕ) : ℤ) = _
        rw [map_add, map_add]
        push_cast
        ring }
  have hrk₀ : ∀ g ∈ A₀, g ≠ 0 → 0 < rk₀ g := by
    intro g hg hg0
    obtain ⟨h1, h2⟩ := (glueCone_mem D U g).mp hg
    have h3 : 0 ≤ am g.1.1 := by
      by_cases h : g.1.1 = 0
      · rw [h, map_zero]
      · exact (ham _ h1 h).le
    show 0 < am g.1.1 + g.1.2 + (g.2.degree : ℕ)
    by_contra hle
    have hdeg : g.2.degree = 0 := by omega
    have hg2 : g.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp hdeg
    have hg1 : g.1.1 = 0 := by
      by_contra h
      have := ham _ h1 h
      omega
    exact hg0 (Prod.ext (Prod.ext hg1 (show g.1.2 = 0 by omega)) hg2)
  let E₁ := novikovSeries θ_U A₀ hA₀ (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1)
  have hexpFib : ∀ x : N_grp × ℤ, {d : D | (d.val, (0 : ℤ)) = x}.Finite := by
    intro x
    by_cases hx : x.1 ∈ D
    · refine (Set.finite_singleton (⟨x.1, hx⟩ : D)).subset fun d hd => ?_
      rw [Set.mem_singleton_iff]
      exact Subtype.ext (congrArg Prod.fst hd)
    · have hemp : {d : D | (d.val, (0 : ℤ)) = x} = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx ((congrArg Prod.fst h) ▸ d.2)
      rw [hemp]
      exact Set.finite_empty
  have hSD₀ : SolutionData (familyTwist θ_U A₀ hA₀) Hc wt₀ rk₀ E₁ S b (fun i => (deg i : ℤ)) wD :=
    solutionData_basisSolution Z b deg hb B_pair cor hIn θ_U (fun d : D => (d.val, (0 : ℤ)))
      (fun _ => 1) A₀ hA₀ u₀ hbu hdu wt₀ rk₀ hrk₀ rfl rfl
      (fun d => (glueCone_mem D U _).mpr ⟨d.2, le_rfl⟩)
      (fun d hd h => hd (Subtype.ext (congrArg Prod.fst h))) hexpFib
      (fun d => by rw [glueWeight_apply, mul_zero, sub_zero, Finsupp.sum_zero_index, add_zero, hν_tan])
  let eD : (D × ℤ) →+ (N_grp × ℤ) :=
    { toFun := fun x => (x.1.val, x.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have heD : Function.Injective eD := fun a b h =>
    Prod.ext (Subtype.ext (congrArg (Prod.fst : N_grp × ℤ → N_grp) h))
      (congrArg (Prod.snd : N_grp × ℤ → ℤ) h)
  have hord₀_wt : OrdinaryFourierSolutionValue Z θ_U (fun d : D => (d, 0)) (fun _ => 1) t₀ v₀
      (fun x m p => (y x.1 m x.2).coeff p) :=
    (ordinaryFourierSolutionValue_congr_odd Z (fun u : ↥U => θ u.1) θ_U hθ_oddU _ _ _ _ _).mp hord₀
  have hord₀_ext := ordinaryFourierSolutionValue_extend Z θ_U (fun d : D => (d, 0)) (fun _ => 1)
    eD heD hord₀_wt
  let τ₀_grp : (N_grp × ℤ) × (↥U →₀ ℕ) → H := fun g => Function.extend eD t₀ 0 g.1 g.2
  let v₀_grp : (N_grp × ℤ) × (↥U →₀ ℕ) → Polynomial H := fun g => Function.extend eD v₀ 0 g.1 g.2
  have hτ₀_on : ∀ (d : D) (n : ℤ) (m : ↥U →₀ ℕ), τ₀_grp ((d.val, n), m) = t₀ (d, n) m := by
    intro d n m
    change Function.extend eD t₀ 0 (eD (d, n)) m = t₀ (d, n) m
    rw [heD.extend_apply]
  have hv₀_on : ∀ (d : D) (n : ℤ) (m : ↥U →₀ ℕ), v₀_grp ((d.val, n), m) = v₀ (d, n) m := by
    intro d n m
    change Function.extend eD v₀ 0 (eD (d, n)) m = v₀ (d, n) m
    rw [heD.extend_apply]
  have hτ₀_off : ∀ (l : N_grp × ℤ), l.1 ∉ D → ∀ m, τ₀_grp (l, m) = 0 := by
    intro l hl m
    have hnot : ¬ ∃ x : D × ℤ, eD x = l := fun ⟨x, hx⟩ => hl (hx ▸ x.1.2)
    change Function.extend eD t₀ 0 l m = 0
    rw [Function.extend_apply' _ _ _ hnot]
    rfl
  have hv₀_off : ∀ (l : N_grp × ℤ), l.1 ∉ D → ∀ m, v₀_grp (l, m) = 0 := by
    intro l hl m
    have hnot : ¬ ∃ x : D × ℤ, eD x = l := fun ⟨x, hx⟩ => hl (hx ▸ x.1.2)
    change Function.extend eD v₀ 0 l m = 0
    rw [Function.extend_apply' _ _ _ hnot]
    rfl
  have hFP₀ : FactorPair (familyTwist θ_U A₀ hA₀) Hc wt₀ 1 τ₀_grp v₀_grp := by
    refine ⟨fun g => ?_, fun g k => ?_, fun g hg => ?_, fun g hg => ?_, ?_, ?_⟩
    · by_cases hd : g.1.1 ∈ D
      · let d : D := ⟨g.1.1, hd⟩
        rw [show g = ((d.val, g.1.2), g.2) from rfl, hτ₀_on, mem_integerDegreePart]
        intro a ha
        have h1 := (hP₀ (d, g.1.2) g.2).1 a
        have h2 : (a : ℤ) + (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) d - 2 * g.1.2 +
            g.2.sum (fun u count => (count : ℤ) * weight u.1)) = 2 := by
          by_contra hne
          exact ha (h1 hne)
        rw [glueWeight_apply, hν_eff d]
        dsimp only at h2 ⊢
        omega
      · rw [hτ₀_off g.1 hd g.2]
        exact zero_mem _
    · by_cases hd : g.1.1 ∈ D
      · let d : D := ⟨g.1.1, hd⟩
        rw [show g = ((d.val, g.1.2), g.2) from rfl, hv₀_on, mem_integerDegreePart]
        intro a ha
        have h1 := (hP₀ (d, g.1.2) g.2).2 k a
        have h2 : (a : ℤ) + 2 * (k : ℤ) +
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
              Z.over (TopologicalSpace.dim Z.over.left) d - 2 * g.1.2 +
              g.2.sum (fun u count => (count : ℤ) * weight u.1)) = 0 := by
          by_contra hne
          exact ha (h1 hne)
        rw [glueWeight_apply, hν_eff d]
        dsimp only at h2 ⊢
        omega
      · rw [hv₀_off g.1 hd g.2, Polynomial.coeff_zero]
        exact zero_mem _
    · by_cases hd : g.1.1 ∈ D
      · let d : D := ⟨g.1.1, hd⟩
        rw [show g = ((d.val, g.1.2), g.2) from rfl, hτ₀_on]
        refine (hsupp₀ (d, g.1.2) g.2 ?_).1
        by_contra hcond
        push Not at hcond
        apply hg
        refine ⟨(familyTwist_mem_K θ_U A₀ hA₀ g).mpr ((glueCone_mem D U g).mpr ⟨hd, by omega⟩),
          (familyTwist_good θ_U A₀ hA₀ g).mpr fun u hu => hcond.2 u ((hθ_oddU u).mpr hu)⟩
      · exact hτ₀_off g.1 hd g.2
    · by_cases hd : g.1.1 ∈ D
      · let d : D := ⟨g.1.1, hd⟩
        rw [show g = ((d.val, g.1.2), g.2) from rfl, hv₀_on]
        refine (hsupp₀ (d, g.1.2) g.2 ?_).2
        by_contra hcond
        push Not at hcond
        apply hg
        refine ⟨(familyTwist_mem_K θ_U A₀ hA₀ g).mpr ((glueCone_mem D U g).mpr ⟨hd, by omega⟩),
          (familyTwist_good θ_U A₀ hA₀ g).mpr fun u hu => hcond.2 u ((hθ_oddU u).mpr hu)⟩
      · exact hv₀_off g.1 hd g.2
    · exact (hτ₀_on 0 0 0).trans ht₀0
    · change v₀_grp (((0 : D).val, 0), 0) = Polynomial.C (1 • (1 : H))
      rw [hv₀_on 0 0 0]
      change v₀ 0 0 = Polynomial.C (1 • (1 : H))
      rw [hv₀0, one_smul]
  have hMV₀ : ∀ (d : D) (L : ℤ) (m : ↥U →₀ ℕ) (p : ℤ),
      familyValue (familyTwist θ_U A₀ hA₀) E₁ S b τ₀_grp v₀_grp ((d.val, L), m) p =
        (y d m L).coeff p := by
    intro d L m p
    have h1 := OrdinaryFourierSolutionValue.eq_familyValue Z B_pair cor hIn b deg hb θ_U
      (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1) A₀ hA₀
      (fun d => (glueCone_mem D U _).mpr ⟨d.2, le_rfl⟩)
      (fun l m h => hFP₀.tau_supp (l, m) fun h' => h ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h'.1))
      (fun l m h => hFP₀.v_supp (l, m) fun h' => h ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h'.1))
      hord₀_ext (d.val, L) m p
    change Function.extend eD (fun x m p => (y x.1 m x.2).coeff p) 0
      (eD (d, L)) m p = _ at h1
    rw [heD.extend_apply] at h1
    exact h1.symm
  have hy_rep : ∀ (d : D) (m : ↥U →₀ ℕ), (∃ u : ↥U, Odd (weight u.1) ∧ 1 < m u) →
      ∀ (L : ℤ), y d m L = 0 := by
    intro d m ⟨u, hu, hlt⟩ L
    refine LaurentPolynomial.ext fun p => ?_
    have h0 : familyValue (familyTwist θ_U A₀ hA₀) E₁ S b τ₀_grp v₀_grp ((d.val, L), m) p = 0 :=
      familyValue_eq_zero E₁ S b τ₀_grp v₀_grp ((d.val, L), m)
        (fun h => absurd (((familyTwist_good θ_U A₀ hA₀ _).mp h.2) u hu) (not_le.mpr hlt)) p
    rw [hMV₀ d L m p] at h0
    exact h0.trans (by simp)
  let U' := WithBot (WithBot ↥U)
  let s : U' := ⊥
  let ε : U' := WithBot.some (⊥ : WithBot ↥U)
  have hsε : s ≠ ε := WithBot.bot_ne_coe
  let ι : ↥U ↪o U' :=
    ⟨⟨fun u => WithBot.some (WithBot.some u), fun a b h =>
      WithBot.coe_injective (WithBot.coe_injective h)⟩,
     fun {a b} => by
       change WithBot.some (WithBot.some a) ≤ WithBot.some (WithBot.some b) ↔ a ≤ b
       simp⟩
  have hs_not_range : s ∉ Set.range ι := by
    rintro ⟨u, hu⟩
    exact WithBot.bot_ne_coe hu.symm
  have hε_not_range : ε ∉ Set.range ι := by
    rintro ⟨u, hu⟩
    exact WithBot.bot_ne_coe (WithBot.coe_injective hu).symm
  have hrange_U' : ∀ a : U', a ∉ Set.range ι → a = s ∨ a = ε := by
    intro a ha
    induction a using WithBot.recBotCoe with
    | bot => exact Or.inl rfl
    | coe x =>
      induction x using WithBot.recBotCoe with
      | bot => exact Or.inr rfl
      | coe u => exact absurd ⟨u, rfl⟩ ha
  let θ' : U' → ℤ := fun a =>
    match a with
    | none => 2
    | some none => 2
    | some (some u) => θ_U u
  obtain ⟨A',rk',hcone,hrk,hrkpos,hbound,hA'⟩ :=
    exists_divisorTaylorCone D am ham hDfin s ε
  let wt' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ :=
    (wtL.comp (AddMonoidHom.fst (N_grp × ℤ) (U' →₀ ℕ))) +
      ((Finsupp.weight (R := ℕ) θ').comp (AddMonoidHom.snd (N_grp × ℤ) (U' →₀ ℕ)))
  have hwt'_apply : ∀ (l : N_grp × ℤ) (m : U' →₀ ℕ),
      wt' (l, m) = wtL l + m.sum (fun a e => (e : ℤ) * θ' a) := fun l m => by
    simp [wt', Finsupp.weight_apply]
  let E_χ' := novikovSeries θ' A' hA' (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1)
  have hSD' : SolutionData (familyTwist θ' A' hA') Hc wt' rk' E_χ' S b
      (fun i => (deg i : ℤ)) wD :=
    solutionData_basisSolution Z b deg hb B_pair cor hIn θ' (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1)
      A' hA' u₀ hbu hdu wt' rk' hrkpos rfl rfl
      (fun d => (hcone _).mpr ⟨d.2, by simp⟩)
      (fun d hd h => hd (Subtype.ext (congrArg Prod.fst h))) hexpFib
      (fun d => by rw [hwt'_apply, Finsupp.sum_zero_index, add_zero, hwtL_exp])
  have hone : (1 : H) ∈ Hc 0 := by
    rw [one_ordinaryCohomologyRing (ComplexPoint Z.over)]
    exact of_mem_integerDegreePart 0 _

  obtain ⟨W,hw,hstep,hbase,hdiag⟩ := divisor_marked_seed D U weight lambdaPower s ε hsε
    ι hs_not_range hε_not_range hrange_U' θ' (fun _ => rfl) rfl rfl hA₀ A' hcone hA'
    ν ρHom hν_even wtL hwtL_apply wt' hwt'_apply b deg u₀ r₀ hbu hdu hdr_ev Hc S wD hSu
    δ N_op ηr_coeff hSr hηr_deg hδ_eq rk' hSD' rk₀ hSD₀ inc hC ht e ρ_C he hN_pow
    V off hoff hV τ₀_grp v₀_grp hFP₀ hMV₀
  have hAs (l : N_grp × ℤ) (m : U' →₀ ℕ) (k : ℕ)
      (hm : (l,m + Finsupp.single s k) ∈ A') :
      (l,m) ∈ A' ∧ (k : ℤ) ≤ l.2 := by
    rw [hcone] at hm ⊢
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hsε.symm,
      add_zero,Nat.cast_add] at hm
    exact ⟨⟨hm.1,by dsimp; omega⟩,by omega⟩
  have hAε (l : N_grp × ℤ) (m : U' →₀ ℕ)
      (hm : (l,m + Finsupp.single ε 1) ∈ A') : (l,m) ∈ A' := by
    rw [hcone] at hm ⊢
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hsε,
      add_zero,Nat.cast_add] at hm
    exact ⟨hm.1,by dsimp; omega⟩
  obtain ⟨τ₃,v₃,hFP₃,hMV₃⟩ := exists_divisorTaylorPair Z B_pair cor hIn b deg hb θ'
    (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1) A' hA' rfl (fun _ _ => (one_mul _).symm)
    (fun _ _ => rfl) (fun _ h => Subtype.ext (congrArg Prod.fst h)) hexpFib
    (fun d => (hcone _).mpr ⟨d.2, by simp⟩)
    wtL hwtL_even hwtL_exp wt' hwt'_apply s ε rfl rfl (fun l m hm => (hAs l m 1 hm).1)
    hAε rk' (fun g => g.1.2.toNat) (fun k l m hm => by
      obtain ⟨ha,hk⟩ := hAs l m k hm
      exact ⟨by dsimp; omega,hk.trans (hbound _ ha)⟩)
    E_χ' rfl S rfl wD hSD' hone hsε
    (fun k => by rw [hrk]; simp [Finsupp.degree_single])
    (by rw [hrk]; simp [Finsupp.degree_single, Finsupp.single_eq_of_ne hsε])
    W hw hstep hbase
  obtain ⟨τ₄,v₄,hFP₄,hspec⟩ := divisor_spec_push D U weight s ε hsε ι
    hs_not_range hε_not_range hrange_U' θ' (fun _ => rfl) rfl rfl hA₀ A' hcone hA' ν
    wtL hwtL_apply wt' hwt'_apply b deg Hc S wD rk' hSD' τ₃ v₃ hFP₃
  let E_χ := novikovSeries θ_U A₀ hA₀ (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1)

  let out (x : D × ℤ) m p := ((divisorTransform (inc e) ((scalarDelSeries e).map inc * V x.1 m)).coeff
    (x.2 + off x.1.val m)).coeff p
  have hMV₄ (d : D) (n : ℤ) (m : ↥U →₀ ℕ) (p : ℤ) :
      familyValue (familyTwist θ_U A₀ hA₀) E_χ S b τ₄ v₄ ((d.val,n),m) p = out (d,n) m p := by
    by_cases hm : ∀ u, Odd (weight u.1) → m u ≤ 1
    · by_cases hn : 0 ≤ n
      · rw [hspec d n m hn hm p]
        exact (Finset.sum_congr rfl fun j _ => hMV₃ _ _).trans (hdiag d n m hm p).symm
      · rw [familyValue_eq_zero E_χ S b τ₄ v₄ _ (fun h =>
          hn (((glueCone_mem D U _).mp ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h.1)).2)) p]
        obtain ⟨F,hs,_,_,hd⟩ := exists_divisorTaylorFamily inc (ht 1) e (V d m)
          (off d.val m) (hV d m)
        dsimp only [out]
        rw [hd _ 0 (by omega),Finset.sum_range_one,hs _ _ _ (by omega)]
        rfl
    · push Not at hm
      have hzero : V d m = 0 := by
        apply HahnSeries.ext
        funext j
        simpa [y] using hy_rep d m hm (j - off d.val m)
      obtain ⟨u,hu,hlt⟩ := hm
      rw [familyValue_eq_zero E_χ S b τ₄ v₄ _
        (fun h => absurd (((familyTwist_good θ_U A₀ hA₀ _).mp h.2) u hu) (not_le.mpr hlt)) p]
      unfold out
      rw [hzero,mul_zero]
      simp
  have hparity₄ : ∀ (l : N_grp × ℤ) (m : ↥U →₀ ℕ) (a : ℕ), (τ₄ (l, m)) a ≠ 0 →
      (Odd a ↔ Odd (m.sum fun u e => (e : ℤ) * θ_U u)) := by
    intro l m a ha
    have hmem := mem_integerDegreePart.mp (hFP₄.tau_mem (l, m)) a ha
    rw [glueWeight_apply] at hmem
    obtain ⟨q, hq⟩ := hν_even l.1
    dsimp only [θ_U] at hmem ⊢
    rw [hq] at hmem
    rw [← Int.odd_natCast, Int.odd_iff, Int.odd_iff]
    omega
  have hord₄_grp := ordinaryFourierSolutionValue_familyValue_of_cone Z B_pair cor b deg θ_U
    (fun d : D => (d.val, (0 : ℤ))) (fun _ => 1) A₀ hA₀ hexpFib
    (fun d => (glueCone_mem D U _).mpr ⟨d.2, le_rfl⟩)
    (fun l m => τ₄ (l, m)) (fun l m => v₄ (l, m))
    (fun l m h => hFP₄.tau_supp (l, m) fun h' => h ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h'.1))
    hFP₄.tau_zero
    (fun l m h => hFP₄.v_supp (l, m) fun h' => h ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h'.1))
    hparity₄ hIn hb
  have hord₄_res := ordinaryFourierSolutionValue_restrict_submonoid Z θ_U (fun _ => 1)
    (fun l m => τ₄ (l, m)) (fun l m => v₄ (l, m))
    (fun l m p => familyValue (familyTwist θ_U A₀ hA₀) E_χ S b τ₄ v₄ (l, m) p)
    (fun l hl m => hFP₄.tau_supp (l, m) fun h' =>
      hl ((glueCone_mem D U _).mp ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h'.1)).1)
    (fun l hl m => hFP₄.v_supp (l, m) fun h' =>
      hl ((glueCone_mem D U _).mp ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h'.1)).1)
    hord₄_grp
  have hord₄_θ : OrdinaryFourierSolutionValue Z (fun u : ↥U => θ u.1) (fun d : D => (d, 0)) (fun _ => 1)
      (fun x m => τ₄ ((x.1.val, x.2), m)) (fun x m => v₄ ((x.1.val, x.2), m))
      out := by
    rw [ordinaryFourierSolutionValue_congr_odd Z (fun u : ↥U => θ u.1) θ_U hθ_oddU]
    have hout_eq : (fun (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) =>
        familyValue (familyTwist θ_U A₀ hA₀) E_χ S b τ₄ v₄ ((x.1.val, x.2), m) p) =
      out := funext fun x => funext fun m => funext fun p => hMV₄ x.1 x.2 m p
    rwa [hout_eq] at hord₄_res
  refine ⟨fun x m => τ₄ ((x.1.val, x.2), m), fun x m => v₄ ((x.1.val, x.2), m),
    hFP₄.tau_zero, ?_, ?_, ?_, hord₄_θ⟩
  · dsimp only
    rw [show (((0 : D × ℤ).1.val, (0 : D × ℤ).2), (0 : ↥U →₀ ℕ)) = 0 from rfl, hFP₄.v_zero,
      one_smul]
  · intro x m hcond
    have hnot : ¬ (((x.1.val, x.2), m) ∈ (familyTwist θ_U A₀ hA₀).K ∧
        (familyTwist θ_U A₀ hA₀).good ((x.1.val, x.2), m)) := by
      rintro ⟨hK, hg⟩
      rcases hcond with hneg | ⟨u, hu, hlt⟩
      · have hge : 0 ≤ x.2 :=
          ((glueCone_mem D U _).mp ((familyTwist_mem_K θ_U A₀ hA₀ _).mp hK)).2
        omega
      · exact absurd (((familyTwist_good θ_U A₀ hA₀ _).mp hg) u ((hθ_oddU u).mp hu))
          (not_le.mpr hlt)
    exact ⟨hFP₄.tau_supp _ hnot, hFP₄.v_supp _ hnot⟩
  · rintro ⟨d, n⟩ m
    dsimp only
    refine ⟨fun a ha => ?_, fun k a ha => ?_⟩
    · by_contra hne
      have h1 := mem_integerDegreePart.mp (hFP₄.tau_mem ((d.val, n), m)) a hne
      rw [glueWeight_apply, hν_eff d] at h1
      dsimp only at h1 ⊢
      omega
    · by_contra hne
      have h1 := mem_integerDegreePart.mp (hFP₄.v_mem ((d.val, n), m) k) a hne
      rw [glueWeight_apply, hν_eff d] at h1
      dsimp only at h1 ⊢
      omega

end HodgeAtoms
