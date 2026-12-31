module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_dual_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

public section

namespace HodgeAtoms

/-- The pairing from `OrdinaryFundamentalSolutionInputs` is the graded Poincaré
pairing on homogeneous classes: the dual-basis insertions are homogeneous of
complementary degree, basis degrees are at most twice the dimension, and pairing
a basis class with a dual class gives the Koszul sign. -/
theorem ordinaryPairing_dual_properties (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) :
    (∀ e, deg e ≤ 2 * TopologicalSpace.dim Y.over.left) ∧
    (∀ e, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (2 * TopologicalSpace.dim Y.over.left - deg e)),
      B.symm (Module.Basis.coord b e) =
        DirectSum.of _ (2 * TopologicalSpace.dim Y.over.left - deg e) c) ∧
    (∀ e j, B (b j) (B.symm (Module.Basis.coord b e)) =
      (-1 : ℂ) ^ (deg e) * (if j = e then 1 else 0)) := by
  classical
  set D := TopologicalSpace.dim Y.over.left with hDdef
  haveI : SmoothOfRelativeDimension D Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have htop := topological_duality D Y.over
  have hbody := And.left htop
  have hinst := And.left hbody
  haveI : CompactSpace (ComplexPoint Y.over) := And.left hinst
  haveI : T2Space (ComplexPoint Y.over) :=
    And.left (And.right (And.right hinst))
  haveI : IsManifold 𝓘(ℂ, Fin D → ℂ) ω (ComplexPoint Y.over) :=
    And.right (And.right (And.right (And.right hinst)))
  have hvanCoh : ∀ k : ℕ, 2 * D < k → Subsingleton
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj
        (Opposite.op (TopCat.of (ComplexPoint Y.over)))) :=
    And.left (And.right (And.right htop))
  letI : ChartedSpace (Fin (2 * D) → ℝ) (ComplexPoint Y.over) :=
    complexChartRealCharts D (ComplexPoint Y.over)
  have hspan : ∀ r, Submodule.span ℂ (Set.range
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r)) = ⊤ :=
    fun r => compactManifold_rationalToComplex_span_eq_top (2 * D)
      (ComplexPoint Y.over) r
  have h1ℚ : (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) =
      DirectSum.of _ 0 ((TopCat.of (ComplexPoint Y.over)).singularCochainComplex
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) |>.homologyπ 0
        ((TopCat.of (ComplexPoint Y.over)).constSingularCocycle ℚ
          (𝟙 (ModuleCat.of ℚ ℚ)))) :=
    (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℚ).2.1
  set u : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) :=
    (TopCat.of (ComplexPoint Y.over)).singularCochainComplex
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) |>.homologyπ 0
      ((TopCat.of (ComplexPoint Y.over)).constSingularCocycle ℚ
        (𝟙 (ModuleCat.of ℚ ℚ))) with hudef
  have hpair : ∀ (p q : ℕ)
      (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p))
      (b : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)),
      B (DirectSum.of _ p
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) p a))
        (DirectSum.of _ q
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) q b)) =
      ((descendantCorrelators Y 3 (fun _ => 0)).2 0
        ![DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) p a, DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) q b, 1] : ℂ) := by
    intro p q a b
    have h := hIn.1 (DirectSum.of _ p a) (DirectSum.of _ q b)
    simp only [DirectSum.map_of] at h
    exact h
  have htuple : ∀ (p q : ℕ)
      (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p))
      (b : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)),
      (fun i => DirectSum.of _ (![p, q, 0] i) ((@Fin.cons 2 (fun j => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (![p, q, 0] j))) a (@Fin.cons 1 _ b (@Fin.cons 0 _ u (fun i => (Nat.not_lt_zero i.val i.isLt).elim)))) i)) =
        ![DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) p a, DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) q b, 1] := by
    intro p q a b
    funext i
    fin_cases i <;> first | rfl | exact h1ℚ.symm
  have hvanishRat : ∀ (p q : ℕ)
      (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p))
      (b : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)), p + q ≠ 2 * D →
      (descendantCorrelators Y 3 (fun _ => 0)).2 0
        ![DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) p a, DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) q b, 1] = 0 := by
    intro p q a b hpq
    haveI : IsProper (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (IsProper Y.over.hom)
    haveI : SmoothOfRelativeDimension D (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension D Y.over.hom)
    have h := descendantCorrelators_eq_zero_of_homogeneous_degree Y D 3
      (fun _ => 0) 0 ![p, q, 0]
      (@Fin.cons 2 (fun j => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (![p, q, 0] j))) a (@Fin.cons 1 _ b (@Fin.cons 0 _ u (fun i => (Nat.not_lt_zero i.val i.isLt).elim)))) (by
        have hsum : ((∑ x : Fin 3, ![p, q, 0] x : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) := by
          rw [Fin.sum_univ_three]
          simp
        intro hEq
        have hc1 : (numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) D)
            (0 : effectiveNumericalCurveClasses Y.over.hom) = 0 := map_zero _
        have hg : (∑ _i : Fin 3, ((0 : ℕ) : ℤ)) = 0 := by simp
        omega)
    rwa [htuple p q a b] at h
  have hsymmBase : ∀ (p q : ℕ)
      (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p))
      (b : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)),
      B (DirectSum.of _ p
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) p a))
        (DirectSum.of _ q
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) q b)) =
      (-1 : ℂ) ^ (p * q) *
        B (DirectSum.of _ q
            (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) q b))
          (DirectSum.of _ p
            (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) p a)) := by
    intro p q a b
    rw [hpair, hpair]
    have h := descendantCorrelators_two_perm_homogeneous Y 3 0 (Equiv.swap 0 1)
      ![p, q, 0] (@Fin.cons 2 (fun j => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (![p, q, 0] j))) a (@Fin.cons 1 _ b (@Fin.cons 0 _ u (fun i => (Nat.not_lt_zero i.val i.isLt).elim))))
    have ht1 : (fun i => DirectSum.of _ (![p, q, 0] ((Equiv.swap (0 : Fin 3) 1) i))
        ((@Fin.cons 2 (fun j => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (![p, q, 0] j))) a (@Fin.cons 1 _ b (@Fin.cons 0 _ u (fun i => (Nat.not_lt_zero i.val i.isLt).elim)))) ((Equiv.swap (0 : Fin 3) 1) i))) =
        ![DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) q b, DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) p a, 1] := by
      funext i
      fin_cases i <;> first | rfl | exact h1ℚ.symm
    rw [ht1, htuple p q a b,
      bulkKoszulSign_swap_adjacent (fun i => (![p, q, 0] i : ℤ)) 0 1 rfl] at h
    have hodd1 : Odd ((p : ℤ)) ∧ Odd ((q : ℤ)) ↔ Odd p ∧ Odd q := by
      simp only [Int.odd_natCast]
    by_cases hpq : Odd p ∧ Odd q
    · have hsign : (-1 : ℂ) ^ (p * q) = -1 := (hpq.1.mul hpq.2).neg_one_pow
      have hodd : Odd ((![p, q, 0] (0 : Fin 3) : ℤ)) ∧
          Odd ((![p, q, 0] (1 : Fin 3) : ℤ)) := by
        simpa using hpq
      simp only [hodd, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at h
      rw [hsign]
      have hc := congrArg (fun x : ℚ => (x : ℂ)) h
      simp only [smul_eq_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_mul] at hc
      rw [hc]
      simp
    · have hsign : (-1 : ℂ) ^ (p * q) = 1 := by
        have hev : Even (p * q) := by
          rcases Nat.even_or_odd p with hp | hp
          · exact hp.mul_right q
          · rcases Nat.even_or_odd q with hq | hq
            · exact hq.mul_left p
            · exact (hpq ⟨hp, hq⟩).elim
        exact hev.neg_one_pow
      have hodd : ¬ (Odd ((![p, q, 0] (0 : Fin 3) : ℤ)) ∧
          Odd ((![p, q, 0] (1 : Fin 3) : ℤ))) := by
        simpa using hpq
      rw [if_neg hodd, Int.cast_one, one_smul] at h
      rw [hsign]
      have hc := congrArg (fun x : ℚ => (x : ℂ)) h
      simp only [smul_eq_mul, Rat.cast_one, Rat.cast_mul, one_mul] at hc
      rw [hc, one_mul]
  have hofAdd : ∀ (r : ℕ)
      (x1 x2 : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      DirectSum.of (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r (x1 + x2) = DirectSum.of (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r x1 + DirectSum.of (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r x2 :=
    fun r x1 x2 => map_add (DirectSum.lof ℂ ℕ (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r) x1 x2
  have hofSmul : ∀ (r : ℕ) (c : ℂ)
      (x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      DirectSum.of (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r (c • x) = c • DirectSum.of (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r x :=
    fun r c x => map_smul (DirectSum.lof ℂ ℕ (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) r) c x
  have hB : ∀ (p q : ℕ)
      (x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p))
      (y : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)),
      (p + q ≠ 2 * D → B (DirectSum.of _ p x) (DirectSum.of _ q y) = 0) ∧
      (B (DirectSum.of _ p x) (DirectSum.of _ q y) =
        (-1 : ℂ) ^ (p * q) * B (DirectSum.of _ q y) (DirectSum.of _ p x)) := by
    intro p q x y
    have hx : x ∈ Submodule.span ℂ (Set.range
        (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) p)) := by
      rw [hspan p]
      exact Submodule.mem_top
    have hy : y ∈ Submodule.span ℂ (Set.range
        (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) q)) := by
      rw [hspan q]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact ⟨fun hne => by rw [hpair, hvanishRat p q a b hne]; simp,
          hsymmBase p q a b⟩
      | zero =>
        constructor <;> simp [map_zero (DirectSum.lof ℂ ℕ (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) q)]
      | add y₁ y₂ _ _ ih1 ih2 =>
        constructor
        · intro hne
          rw [hofAdd, map_add, ih1.1 hne, ih2.1 hne, add_zero]
        · simp only [hofAdd, map_add, LinearMap.add_apply]
          rw [ih1.2, ih2.2]
          ring
      | smul c y _ ih =>
        constructor
        · intro hne
          rw [hofSmul, map_smul, ih.1 hne, smul_zero]
        · simp only [hofSmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [ih.2]
          ring
    | zero =>
      constructor <;> simp [map_zero (DirectSum.lof ℂ ℕ (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) p)]
    | add x₁ x₂ _ _ ih1 ih2 =>
      constructor
      · intro hne
        rw [hofAdd, map_add, LinearMap.add_apply, ih1.1 hne, ih2.1 hne, add_zero]
      · simp only [hofAdd, map_add, LinearMap.add_apply]
        rw [ih1.2, ih2.2]
        ring
    | smul c x _ ih =>
      constructor
      · intro hne
        rw [hofSmul, map_smul, LinearMap.smul_apply, smul_eq_mul, ih.1 hne, mul_zero]
      · simp only [hofSmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [ih.2]
        ring
  have hvan : ∀ k, 2 * D < k → Subsingleton
      (↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) := by
    intro k hk
    haveI := hvanCoh k hk
    let e2 : ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of (ComplexPoint Y.over)))) ≃ₗ[ℂ]
        AlgebraicTopology.Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) k :=
      ((Iso.refl _).trans ((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
        (ComplexShape.up ℕ) k).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ)
          (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv
    haveI : Subsingleton (AlgebraicTopology.Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint Y.over)) k) :=
      ⟨fun x y => by
        obtain ⟨x', rfl⟩ := e2.surjective x
        obtain ⟨y', rfl⟩ := e2.surjective y
        rw [Subsingleton.elim x' y']⟩
    exact ⟨fun x y => (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) k).injective
      (Subsingleton.elim _ _)⟩
  obtain ⟨bdual, ⟨hdualδ, hdualHom, hdualSign⟩, -⟩ :=
    graded_dual_basis (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) D B.toLinearMap
      (fun p q x y hne => (hB p q x y).1 hne)
      (fun p q x y => (hB p q x y).2)
      (by
        intro x hx
        apply LinearEquiv.injective B
        apply LinearMap.ext
        intro y
        simp only [map_zero, LinearMap.zero_apply]
        exact hx y)
      (by
        intro y hy
        by_contra hy0
        have hex : ∃ e, b.repr y e ≠ 0 := by
          by_contra hall
          push_neg at hall
          exact hy0 (b.repr.injective (by ext e; simp [hall e]))
        obtain ⟨e, he⟩ := hex
        have h0 : b.repr y e = 0 := by
          have hh := hy (B.symm (Module.Basis.coord b e))
          simpa [Module.Basis.coord_apply] using hh
        exact he h0)
      hvan b deg hb
  have hdualEq : ∀ e, B.symm (Module.Basis.coord b e) = bdual e := by
    intro e
    apply LinearEquiv.injective B
    rw [LinearEquiv.apply_symm_apply]
    apply Module.Basis.ext b
    intro j
    show Module.Basis.coord b e (b j) = B.toLinearMap (bdual e) (b j)
    rw [hdualδ e j, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    by_contra hgt
    push_neg at hgt
    obtain ⟨c, hc⟩ := hdualHom e
    obtain ⟨γ, hγ⟩ := hb e
    have h1' : B (DirectSum.of _ (2 * D - deg e) c)
        (DirectSum.of _ (deg e) γ) = 1 := by
      rw [← hc, ← hγ]
      simpa using hdualδ e e
    have h0 := (hB (2 * D - deg e) (deg e) c γ).1 (by omega)
    rw [h0] at h1'
    exact zero_ne_one h1'
  · intro e
    obtain ⟨c, hc⟩ := hdualHom e
    exact ⟨c, by rw [hdualEq e, hc]⟩
  · intro e j
    rw [hdualEq e]
    exact hdualSign e j

/-- Dual-basis gluing for the pairing of the identified correlator: evaluating a
linear functional on the pairing inverse of a dual class is the signed sum over the
basis of the dual class at the dual basis times the functional on the basis. -/
theorem ordinaryCor_hglue (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (F : Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (G : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ) :
    G (B.symm F) = ∑ e : Fin N, ((-1 : ℂ) ^ (if odd e = true then 1 else 0)) *
      F (B.symm (Module.Basis.coord b e)) * G (b e) := by
  obtain ⟨-, -, hsign⟩ := ordinaryPairing_dual_properties Y b deg hb B cor hIn
  have hcoeff : ∀ e, b.repr (B.symm F) e =
      ((-1 : ℂ) ^ (if odd e = true then 1 else 0)) *
        F (B.symm (Module.Basis.coord b e)) := by
    intro e
    have hF : F (B.symm (Module.Basis.coord b e)) =
        ((-1 : ℂ) ^ (deg e)) * b.repr (B.symm F) e := by
      have h1 : F (B.symm (Module.Basis.coord b e)) =
          B (B.symm F) (B.symm (Module.Basis.coord b e)) := by
        rw [LinearEquiv.apply_symm_apply]
      rw [h1]
      conv_lhs => rw [← b.sum_repr (B.symm F)]
      rw [map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single e]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hsign e e, ↓reduceIte, mul_one]
        ring
      · intro s _ hse
        simp [LinearMap.smul_apply, smul_eq_mul, hsign e s, hse]
      · simp
    have hsignsq : ((-1 : ℂ) ^ (deg e)) * ((-1 : ℂ) ^ (deg e)) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul (deg e)).neg_one_pow
    have hpar : ((-1 : ℂ) ^ (deg e)) =
        (-1 : ℂ) ^ (if odd e = true then 1 else 0) := by
      by_cases he : odd e = true
      · rw [if_pos he, pow_one]
        have hodd : Odd (deg e) := by
          rw [Nat.odd_iff]
          have h2 := he
          rw [hodd e] at h2
          exact of_decide_eq_true h2
        exact hodd.neg_one_pow
      · rw [if_neg he, pow_zero]
        have heven : Even (deg e) := by
          rw [← Nat.not_odd_iff_even]
          intro hodddeg
          apply he
          rw [hodd e]
          simp [Nat.odd_iff.mp hodddeg]
        exact heven.neg_one_pow
    calc b.repr (B.symm F) e =
          ((-1 : ℂ) ^ (deg e)) * (((-1 : ℂ) ^ (deg e)) * b.repr (B.symm F) e) := by
          rw [← mul_assoc, hsignsq, one_mul]
      _ = ((-1 : ℂ) ^ (deg e)) * F (B.symm (Module.Basis.coord b e)) := by
          rw [← hF]
      _ = ((-1 : ℂ) ^ (if odd e = true then 1 else 0)) *
            F (B.symm (Module.Basis.coord b e)) := by
          rw [hpar]
  rw [← b.sum_repr (B.symm F), map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, hcoeff e, smul_eq_mul]

theorem ordinaryCor_ridx_odd (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hdeg_le : ∀ e, deg e ≤ 2 * TopologicalSpace.dim Y.over.left) :
    ∀ w, Odd ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) w) ↔ (Sum.elim odd odd) w = true := by
  classical
  set ridx : Fin N ⊕ Fin N → ℕ := Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg with hridxdef
  intro w
  have hdegOdd : ∀ e : Fin N, Odd (deg e) ↔ odd e = true := by
    intro e
    simp only [hodd e, decide_eq_true_eq, Nat.odd_iff]
  cases w with
  | inl e =>
    simp only [hridxdef, Sum.elim_inl]
    have hle := hdeg_le e
    rw [Nat.odd_iff]
    constructor <;> intro h
    · exact (hdegOdd e).mp (by rw [Nat.odd_iff]; omega)
    · have ho := (hdegOdd e).mpr h
      rw [Nat.odd_iff] at ho
      omega
  | inr e =>
    simp only [hridxdef, Sum.elim_inr]
    exact hdegOdd e

theorem ordinaryCor_ridx_parity_sum (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hdeg_le : ∀ e, deg e ≤ 2 * TopologicalSpace.dim Y.over.left) :
    ∀ l' : List (Fin N ⊕ Fin N),
      (∑ i : Fin l'.length, (Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) (l'.get i)) % 2 =
        l'.countP (Sum.elim odd odd) % 2 := by
  classical
  set ridx : Fin N ⊕ Fin N → ℕ := Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg with hridxdef
  have hodd_ridx : ∀ w, Odd (ridx w) ↔ (Sum.elim odd odd) w = true :=
    ordinaryCor_ridx_odd Y deg odd hodd hdeg_le
  intro l'
  induction l' with
  | nil => simp
  | cons a l' ih =>
    have ha2 : ridx a % 2 =
        (if (Sum.elim odd odd) a = true then 1 else 0) := by
      by_cases h : Odd (ridx a)
      · simp [Nat.odd_iff.mp h, (hodd_ridx a).mp h]
      · have h2 : ¬ (Sum.elim odd odd) a = true :=
          fun hl => h ((hodd_ridx a).mpr hl)
        simp [Nat.even_iff.mp (Nat.not_odd_iff_even.mp h), h2]
    have hsum : (∑ i : Fin (l'.length + 1), ridx ((a :: l').get i)) =
        ridx a + ∑ i : Fin l'.length, ridx (l'.get i) := by
      rw [Fin.sum_univ_succ]
      congr 1 <;> simp [List.get_eq_getElem, List.getElem_cons_succ]
    have hcount : (a :: l').countP (Sum.elim odd odd) =
        (if (Sum.elim odd odd) a = true then 1 else 0) +
          l'.countP (Sum.elim odd odd) := by
      by_cases ha : (Sum.elim odd odd) a = true <;>
        simp [ha, List.countP_cons] <;> omega
    show (∑ i : Fin (l'.length + 1), ridx ((a :: l').get i)) % 2 =
        ((a :: l').countP (Sum.elim odd odd)) % 2
    rw [hsum, hcount]
    omega

theorem ordinaryCor_hvanish_rat (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hdeg_le : ∀ e, deg e ≤ 2 * TopologicalSpace.dim Y.over.left)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (l : List (Fin N ⊕ Fin N)) (z : Fin N ⊕ Fin N)
    (hpar : (l.countP (Sum.elim odd odd) +
      (if (Sum.elim odd odd) z = true then 1 else 0)) % 2 = 1)
    (e : Fin (l.length + 1) → ℕ)
    (he : e = Fin.snoc (fun i => (Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) (l.get i)) (Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg z)) :
    ∀ a : ∀ j : Fin (l.length + 1),
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (e j)),
      (descendantCorrelators Y (l.length + 1) (Fin.snoc (fun _ => 0) k)).2 d
        (fun j => DirectSum.of _ (e j) (a j)) = 0 := by
  classical
  set ridx : Fin N ⊕ Fin N → ℕ := Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg with hridxdef
  have hodd_ridx : ∀ w, Odd (ridx w) ↔ (Sum.elim odd odd) w = true :=
    ordinaryCor_ridx_odd Y deg odd hodd hdeg_le
  have hparsum : ∀ l' : List (Fin N ⊕ Fin N),
      (∑ i : Fin l'.length, ridx (l'.get i)) % 2 =
        l'.countP (Sum.elim odd odd) % 2 :=
    fun l' => ordinaryCor_ridx_parity_sum Y deg odd hodd hdeg_le l'
  intro a
  subst he
  haveI : IsProper (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsProper Y.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension _ Y.over.hom)
  refine descendantCorrelators_eq_zero_of_homogeneous_degree Y
    (TopologicalSpace.dim Y.over.left) (l.length + 1) (Fin.snoc (fun _ => 0) k) d
    (Fin.snoc (α := fun _ : Fin (l.length + 1) => ℕ) (fun i => ridx (l.get i)) (ridx z)) a ?_
  intro hEq
  have hOddSum : Odd (∑ j : Fin (l.length + 1),
      (Fin.snoc (α := fun _ : Fin (l.length + 1) => ℕ) (fun i => ridx (l.get i)) (ridx z)) j) := by
    rw [Nat.odd_iff]
    have h1 : (∑ j : Fin (l.length + 1),
        (Fin.snoc (α := fun _ : Fin (l.length + 1) => ℕ) (fun i => ridx (l.get i)) (ridx z)) j) % 2 =
        ((∑ i : Fin l.length, ridx (l.get i)) + ridx z) % 2 := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, Nat.add_mod]
    rw [h1, Nat.add_mod, hparsum l]
    have hz2 : ridx z % 2 =
        (if (Sum.elim odd odd) z = true then 1 else 0) := by
      by_cases h : Odd (ridx z)
      · simp [Nat.odd_iff.mp h, (hodd_ridx z).mp h]
      · have h2 : ¬ (Sum.elim odd odd) z = true :=
          fun hl => h ((hodd_ridx z).mpr hl)
        simp [Nat.even_iff.mp (Nat.not_odd_iff_even.mp h), h2]
    omega
  have hmod : ((∑ j : Fin (l.length + 1),
      (Fin.snoc (α := fun _ : Fin (l.length + 1) => ℕ) (fun i => ridx (l.get i)) (ridx z)) j : ℕ) : ℤ) % 2 = 1 := by
    have h1 : (∑ j : Fin (l.length + 1),
        (Fin.snoc (α := fun _ : Fin (l.length + 1) => ℕ) (fun i => ridx (l.get i)) (ridx z)) j) % 2 = 1 :=
      Nat.odd_iff.mp hOddSum
    omega
  omega


/-- The identified correlator vanishes on a tuple of homogeneous insertions whose
degrees sum to an odd number. -/
theorem ordinaryCor_eq_zero_of_odd_sum (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) {n : ℕ} {ι : Type}
    (xs : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (w : Fin (n + 1) → ι) (ridx : ι → ℕ)
    (γcomp : ∀ w' : ι, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (ridx w')))
    (hγ : ∀ j, Fin.snoc (α := fun _ : Fin (n + 1) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y j =
      DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (ridx (w j)) (γcomp (w j)))
    (hpar : (∑ j : Fin (n + 1), ridx (w j)) % 2 = 1) :
    cor d k (List.ofFn xs) y = 0 := by
  classical
  rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k n xs y]
  have htupleEq : Fin.snoc (α := fun _ : Fin (n + 1) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y =
      fun j => DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (ridx (w j)) (γcomp (w j)) := funext hγ
  rw [htupleEq]
  refine complexDescendantCorrelator_eq_zero_of_rational_homogeneous_vanishing Y (n + 1)
    (Fin.snoc (fun _ => 0) k) d (fun j => ridx (w j)) ?_ (fun j => γcomp (w j))
  intro a
  haveI : IsProper (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsProper Y.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension _ Y.over.hom)
  refine descendantCorrelators_eq_zero_of_homogeneous_degree Y
    (TopologicalSpace.dim Y.over.left) (n + 1) (Fin.snoc (fun _ => 0) k) d
    (fun j => ridx (w j)) a ?_
  intro hEq
  have hmod : ((∑ j : Fin (n + 1), ridx (w j) : ℕ) : ℤ) % 2 = 1 := by omega
  omega

theorem ordinaryCor_homog_snoc (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hdualHom : ∀ e, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (2 * TopologicalSpace.dim Y.over.left - deg e)),
      B.symm (Module.Basis.coord b e) =
        DirectSum.of _ (2 * TopologicalSpace.dim Y.over.left - deg e) c) :
    ∃ γcomp : ∀ w : Fin N ⊕ Fin N,
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) w)),
      ∀ w, (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) w = DirectSum.of _ ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) w) (γcomp w) := by
  classical
  choose γOf hγOf using hb
  choose γDual hγDual using hdualHom
  set ridx : Fin N ⊕ Fin N → ℕ := Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg with hridxdef
  refine ⟨fun w => Sum.rec (motive := fun w =>
    ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (ridx w))) γDual γOf w, ?_⟩
  intro w
  cases w with
  | inl e => exact hγDual e
  | inr e => exact hγOf e

/-- Graded symmetry of the identified correlator at cotangent power zero under
swapping the last insertion with the final test class. -/
theorem ordinaryCor_hsymFull0 (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (l₁ : List (Fin N ⊕ Fin N)) (x y : Fin N ⊕ Fin N) :
    cor d 0 ((l₁ ++ [x]).map (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b))
        (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b y) =
      ((-1 : ℂ) ^ (if (Sum.elim odd odd) x = true ∧ (Sum.elim odd odd) y = true
        then 1 else 0)) •
        cor d 0 ((l₁ ++ [y]).map (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b))
          (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b x) := by
  classical
  obtain ⟨hdeg_le, hdualHom, -⟩ := ordinaryPairing_dual_properties Y b deg hb B cor hIn
  set ridx : Fin N ⊕ Fin N → ℕ :=
    Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg with hridxdef
  have hodd_ridx : ∀ w, Odd (ridx w) ↔ (Sum.elim odd odd) w = true :=
    ordinaryCor_ridx_odd Y deg odd hodd hdeg_le
  set ins : Fin N ⊕ Fin N →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b with hinsdef
  obtain ⟨γcomp, hγw⟩ := ordinaryCor_homog_snoc Y b deg hb B hdualHom
  have hlenx : ∀ i : Fin (l₁.length + 1), i.val < (l₁ ++ [x]).length := by
    intro i
    have hi := i.isLt
    simp only [List.length_append, List.length_singleton] at hi ⊢
    omega
  have hlen : ∀ j : Fin (l₁.length + 2), j.val < (l₁ ++ [x, y]).length := by
    intro j
    have hj := j.isLt
    simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢
    omega
  set xs : Fin (l₁.length + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun i => ins ((l₁ ++ [x])[i.val]'(hlenx i)) with hxsdef
  set r : Fin (l₁.length + 2) → ℕ :=
    fun j => if hj : j.val < l₁.length + 2 then
      ridx ((l₁ ++ [x, y])[j.val]'(by
        simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢
        omega))
      else ridx y with hrdef
  set γ : ∀ j : Fin (l₁.length + 2),
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r j)) :=
    fun j => if hj : j.val < l₁.length + 2 then
      cast (congrArg (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) (by simp only [hrdef, hridxdef, dif_pos hj] : (Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) ((l₁ ++ [x, y])[j.val]'(by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢
          omega)) = r j))
        (γcomp ((l₁ ++ [x, y])[j.val]'(by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢
          omega)))
      else cast (congrArg (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) (by simp only [hrdef, hridxdef, dif_neg hj] : (Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) y = r j)) (γcomp y) with hγdef
  have hofcast : ∀ {a b : ℕ} (h : a = b)
      (x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)),
      DirectSum.of (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) b (cast (congrArg (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) h) x) =
        DirectSum.of _ a x := by
    intro a b h x
    subst h
    rfl
  have hγ : ∀ j, Fin.snoc (α := fun _ : Fin (l₁.length + 2) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs (ins y) j =
      DirectSum.of _ (r j) (γ j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · have hpos : (Fin.last (l₁.length + 1)).val < l₁.length + 2 := by
        simp only [Fin.val_last]; omega
      have hlast : (l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1))) = y := by
        simp
      have hr_last : r (Fin.last (l₁.length + 1)) =
          ridx ((l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1)))) := by
        simp only [hrdef, dif_pos hpos, Fin.val_last]
      rw [Fin.snoc_last]
      simp only [hrdef, hγdef, dif_pos hpos, Fin.val_last]
      calc ins y = (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b) y := rfl
        _ = (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b)
            ((l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1)))) := by
            rw [hlast]
        _ = DirectSum.of _
            ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg)
              ((l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1)))))
            (γcomp ((l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1))))) :=
            hγw _
        _ = DirectSum.of _ (r (Fin.last (l₁.length + 1)))
            (cast (congrArg (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) (by simp only [hrdef, hridxdef, dif_pos hpos, Fin.val_last] : ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) ((l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1))))) = r (Fin.last (l₁.length + 1))))
              (γcomp ((l₁ ++ [x, y])[l₁.length + 1]'(hlen (Fin.last (l₁.length + 1)))))) :=
            (hofcast (by simp only [hrdef, hridxdef, dif_pos hpos, Fin.val_last]) _).symm
    · intro i
      have hpos : i.castSucc.val < l₁.length + 2 := by
        simp only [Fin.val_castSucc]; omega
      have hget : (l₁ ++ [x, y])[i.val]'(hlen i.castSucc) =
          (l₁ ++ [x])[i.val]'(hlenx i) := by
        by_cases hi : i.val < l₁.length
        · simp [List.getElem_append_left hi]
        · have hival : i.val = l₁.length := by omega
          simp [hival]
      have hr_cast : r i.castSucc = ridx ((l₁ ++ [x])[i.val]'(hlenx i)) := by
        simp only [hrdef, dif_pos hpos, Fin.val_castSucc, hget]
      rw [Fin.snoc_castSucc]
      simp only [hxsdef, hrdef, hγdef, dif_pos hpos, Fin.val_castSucc]
      calc ins ((l₁ ++ [x])[i.val]'(hlenx i)) =
            (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b)
              ((l₁ ++ [x, y])[i.val]'(hlen i.castSucc)) := by
            rw [hget]
        _ = DirectSum.of _
            ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg)
              ((l₁ ++ [x, y])[i.val]'(hlen i.castSucc)))
            (γcomp ((l₁ ++ [x, y])[i.val]'(hlen i.castSucc))) :=
            hγw _
        _ = DirectSum.of _ (r i.castSucc)
            (cast (congrArg (fun i => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) (by simp only [hrdef, hridxdef, dif_pos hpos, Fin.val_castSucc] : ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg) ((l₁ ++ [x, y])[i.val]'(hlen i.castSucc))) = r i.castSucc))
              (γcomp ((l₁ ++ [x, y])[i.val]'(hlen i.castSucc)))) :=
            (hofcast (by simp only [hrdef, hridxdef, dif_pos hpos, Fin.val_castSucc]) _).symm

  have htup := ordinaryCor_adjacent_swap_tuple Y B cor hIn d (l₁.length + 1) xs (ins y)
    r γ hγ ⟨l₁.length, by omega⟩
  have hofFnX : List.ofFn xs = (l₁ ++ [x]).map ins := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, hxsdef]
  have hofFnY : List.ofFn (fun i => (Fin.snoc (α := fun _ : Fin (l₁.length + 2) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs (ins y))
        ((Equiv.swap (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).castSucc
          (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ) i.castSucc)) =
      (l₁ ++ [y]).map ins := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map]
      have hi1 : i < l₁.length + 1 := by
        have hh := h1
        simp only [List.length_ofFn] at hh
        exact hh
      by_cases hi : i < l₁.length
      · have hswap : (Equiv.swap (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).castSucc
            (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ)
            (⟨i, hi1⟩ : Fin (l₁.length + 1)).castSucc =
            (⟨i, hi1⟩ : Fin (l₁.length + 1)).castSucc := by
          apply Equiv.swap_apply_of_ne_of_ne <;> intro hh <;>
            have hv := congrArg Fin.val hh <;> simp at hv <;> omega
        rw [hswap, Fin.snoc_castSucc]
        simp [hxsdef, List.get_eq_getElem, List.getElem_append_left hi]
      · have hival : i = l₁.length := by omega
        have hi' : (⟨i, hi1⟩ : Fin (l₁.length + 1)) = ⟨l₁.length, by omega⟩ :=
          Fin.ext hival
        simp only [hi']
        rw [Equiv.swap_apply_left]
        have hsucc : (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ =
            Fin.last (l₁.length + 1) := Fin.ext rfl
        rw [hsucc, Fin.snoc_last]
        simp [hival, List.get_eq_getElem]
  have hlastIns : (Fin.snoc (α := fun _ : Fin (l₁.length + 2) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs (ins y))
        ((Equiv.swap (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).castSucc
          (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ)
          (Fin.last (l₁.length + 1))) = ins x := by
    have hsucc : (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ =
        Fin.last (l₁.length + 1) := Fin.ext rfl
    rw [← hsucc, Equiv.swap_apply_right, Fin.snoc_castSucc]
    simp [hxsdef, List.get_eq_getElem]
  rw [hofFnY, hlastIns, hofFnX] at htup
  have hr1 : r (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).castSucc = ridx x := by
    simp [hrdef]
  have hr2 : r (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ = ridx y := by
    have hsucc : (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ =
        Fin.last (l₁.length + 1) := Fin.ext rfl
    simp [hrdef, hsucc]
  rw [bulkKoszulSign_swap_adjacent (fun i => ((r i : ℕ) : ℤ))
    (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).castSucc
    (⟨l₁.length, by omega⟩ : Fin (l₁.length + 1)).succ rfl, hr1, hr2] at htup
  by_cases hxy : (Sum.elim odd odd) x = true ∧ (Sum.elim odd odd) y = true
  · have hodd : Odd ((ridx x : ℤ)) ∧ Odd ((ridx y : ℤ)) := by
      simp only [Int.odd_natCast]
      exact ⟨(hodd_ridx x).mpr hxy.1, (hodd_ridx y).mpr hxy.2⟩
    simp only [hodd, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at htup
    simp only [hxy, ↓reduceIte, pow_one]
    rw [htup]
    simp [smul_smul]
  · have hodd : ¬ (Odd ((ridx x : ℤ)) ∧ Odd ((ridx y : ℤ))) := by
      simp only [Int.odd_natCast, hodd_ridx]
      exact hxy
    simp only [hodd, ↓reduceIte, Int.cast_one, one_smul] at htup
    simp only [hxy, ↓reduceIte, pow_zero, one_smul]
    exact htup.symm


/-- Parity vanishing for the identified correlator on basis and dual-basis insertions:
when the number of odd insertions including the final test class is odd, the value
is zero. -/
theorem ordinaryCor_hvanish (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (l : List (Fin N ⊕ Fin N)) (z : Fin N ⊕ Fin N)
    (hpar : (l.countP (Sum.elim odd odd) +
      (if (Sum.elim odd odd) z = true then 1 else 0)) % 2 = 1) :
    cor d k (l.map (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b))
      (Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b z) = 0 := by
  classical
  obtain ⟨hdeg_le, hdualHom, -⟩ := ordinaryPairing_dual_properties Y b deg hb B cor hIn
  set ridx : Fin N ⊕ Fin N → ℕ := Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg with hridxdef
  have hodd_ridx : ∀ w, Odd (ridx w) ↔ (Sum.elim odd odd) w = true :=
    ordinaryCor_ridx_odd Y deg odd hodd hdeg_le
  have hparsum : ∀ l' : List (Fin N ⊕ Fin N),
      (∑ i : Fin l'.length, ridx (l'.get i)) % 2 =
        l'.countP (Sum.elim odd odd) % 2 :=
    fun l' => ordinaryCor_ridx_parity_sum Y deg odd hodd hdeg_le l'
  set ins : Fin N ⊕ Fin N →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    Sum.elim (fun e => B.symm (Module.Basis.coord b e)) ⇑b with hinsdef
  obtain ⟨γcomp, hγw⟩ := ordinaryCor_homog_snoc Y b deg hb B hdualHom
  have hofFn : List.ofFn (fun i : Fin l.length => ins (l.get i)) = l.map ins := by
    show List.ofFn (ins ∘ l.get) = l.map ins
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← hofFn]
  refine ordinaryCor_eq_zero_of_odd_sum Y B cor hIn d k (fun i => ins (l.get i)) (ins z)
    (Fin.snoc (fun i => l.get i) z) ridx γcomp ?_ ?_
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hγw z
    · intro i
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hγw (l.get i)
  have h1 : (∑ j : Fin (l.length + 1),
      ridx ((Fin.snoc (α := fun _ : Fin (l.length + 1) => Fin N ⊕ Fin N) (fun i => l.get i) z) j)) % 2 =
      ((∑ i : Fin l.length, ridx (l.get i)) + ridx z) % 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, Nat.add_mod]
  rw [h1, Nat.add_mod, hparsum l]
  have hz2 : ridx z % 2 =
      (if (Sum.elim odd odd) z = true then 1 else 0) := by
    by_cases h : Odd (ridx z)
    · simp [Nat.odd_iff.mp h, (hodd_ridx z).mp h]
    · have h2 : ¬ (Sum.elim odd odd) z = true :=
        fun hl => h ((hodd_ridx z).mpr hl)
      simp [Nat.even_iff.mp (Nat.not_odd_iff_even.mp h), h2]
  omega

/-- The topological recursion relation for the identified correlator, in subset form
with the sign for moving the distinguished markings `b i`, `b t` and the test marking
into correlator order, summed over degree splittings with the dual basis. -/
theorem ordinaryCor_twoPointVanishing (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) :
    ∀ (kk : ℕ) (x z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      cor 0 kk [x] z = 0 := by
  intro kk x z
  have hCDC0 : complexDescendantCorrelator Y 2 (Fin.snoc (fun _ => 0) kk) 0 = 0 := by
    apply (existsUnique_complexDescendantCorrelator Y 2 (Fin.snoc (fun _ => 0) kk) 0).unique
    · exact complexDescendantCorrelator_rational Y 2 _ 0
    · intro v
      simp [descendantCorrelators_two_unstable Y 2 (by norm_num : (2 : ℕ) < 3)
        (Fin.snoc (fun _ => 0) kk)]
  rw [show [x] = List.ofFn (fun _ : Fin 1 => x) from by simp [List.ofFn_succ],
    ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn 0 kk 1
      (fun _ => x) z, hCDC0]
  simp
end HodgeAtoms
