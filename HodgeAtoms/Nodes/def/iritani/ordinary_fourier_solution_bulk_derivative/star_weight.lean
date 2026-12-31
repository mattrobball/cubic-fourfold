module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.Complex.CoordinateRealification
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


/-- The pairing vanishes on homogeneous classes of non-complementary degrees. -/
theorem bulkPairing_eq_zero_of_degree_ne
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (s r : ℕ)
    (xs : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s))
    (yr : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (hdeg : s + r ≠ 2 * TopologicalSpace.dim Y.over.left) :
    B (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) s xs)
      (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r yr) = 0 := by
  haveI : ChartedSpace (Fin (2 * TopologicalSpace.dim Y.over.left) → ℝ)
      (ComplexPoint Y.over) :=
    (TauCeti.complexPiEquivRealPi (TopologicalSpace.dim Y.over.left)).toHomeomorph.chartedSpaceComp _
  have hspan_s : Submodule.span ℂ (Set.range
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) s)) = ⊤ :=
    compactManifold_rationalToComplex_span_eq_top (2 * TopologicalSpace.dim Y.over.left) (ComplexPoint Y.over) s
  have hspan_r : Submodule.span ℂ (Set.range
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r)) = ⊤ :=
    compactManifold_rationalToComplex_span_eq_top (2 * TopologicalSpace.dim Y.over.left) (ComplexPoint Y.over) r
  have hxs : xs ∈ Submodule.span ℂ (Set.range
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) s)) := by
    rw [hspan_s]
    trivial
  obtain ⟨u0, hu0⟩ : ∃ u : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) 0),
      DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) 0 u = 1 :=
    ⟨_, DirectSum.of_zero_one (A := fun k : ℕ =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k))⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxs
  · rintro _ ⟨q, rfl⟩
    have hyr : yr ∈ Submodule.span ℂ (Set.range
        (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r)) := by
      rw [hspan_r]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hyr
    · rintro _ ⟨q', rfl⟩
      have hof1 : DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) s
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) s q) =
          DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) s q) :=
        (DirectSum.map_of (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) s q).symm
      have hof2 : DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r q') =
          DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) r q') :=
        (DirectSum.map_of (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) r q').symm
      have h1 := hIn.1 (DirectSum.of _ s q) (DirectSum.of _ r q')
      rw [hof1, hof2, h1]
      have hdesc0 : (descendantCorrelators Y 3 (fun _ => 0)).2 0
          ![DirectSum.of _ s q, DirectSum.of _ r q', 1] = 0 := by
        have h := descendantCorrelators_eq_zero_of_homogeneous_degree Y
          (TopologicalSpace.dim Y.over.left) 3 (fun _ => 0) 0 ![s, r, 0]
          (Fin.cons q (Fin.cons q' (Fin.cons u0
            (fun i => absurd i.2 (Nat.not_lt_zero _))))) (by
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
            simp only [Nat.cast_add, Nat.cast_zero, add_zero]
            have hc1 : numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
                (TopologicalSpace.dim Y.over.left)
                (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 := by
              exact map_zero _
            rw [hc1]
            simp only [Int.reduceAdd, Int.reduceSub, sub_zero, add_zero]
            omega)
        convert h using 2
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact hu0.symm
      rw [hdesc0]
      simp
    · simp
    · intro x y _ _ ihx ihy
      simp only [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
    · intro c y _ ih
      simp only [DirectSum.of_smul, map_smul, LinearMap.smul_apply, ih, smul_zero]
  · simp
  · intro x y _ _ ihx ihy
    simp only [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
  · intro c x _ ih
    simp only [DirectSum.of_smul, map_smul, LinearMap.smul_apply, ih, smul_zero]

/-- The ordinary descendant correlator at psi power zero vanishes on
homogeneous insertions and a homogeneous test class of the wrong total degree. -/
theorem bulkCor_eq_zero_of_homogeneous_degree_ne
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ) (e : Fin n → ℕ)
    (ins : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hins : ∀ i, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (e i)),
      ins i = DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) c)
    (test : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (r : ℕ)
    (htest : ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r),
      test = DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r c)
    (hdeg : ((∑ i, e i : ℕ) : ℤ) + (r : ℤ) ≠
      2 * ((TopologicalSpace.dim Y.over.left : ℤ) +
        numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d + (n : ℤ) + 1 - 3)) :
    cor d 0 (List.ofFn ins) test = 0 := by
  haveI : ChartedSpace (Fin (2 * TopologicalSpace.dim Y.over.left) → ℝ)
      (ComplexPoint Y.over) :=
    (TauCeti.complexPiEquivRealPi (TopologicalSpace.dim Y.over.left)).toHomeomorph.chartedSpaceComp _
  obtain ⟨M, hM⟩ := hIn.2.1 d 0 n
  choose c hc using hins
  obtain ⟨ct, hct⟩ := htest
  have hspan : ∀ k, Submodule.span ℂ (Set.range
      (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) k)) = ⊤ :=
    fun k => compactManifold_rationalToComplex_span_eq_top
      (2 * TopologicalSpace.dim Y.over.left) (ComplexPoint Y.over) k
  have hcombo : ∀ i, ∃ coeff : (↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) (e i))) →₀ ℂ,
      (coeff.sum fun a coeff_a => coeff_a • rationalToComplexCohomology
        (TopCat.of (ComplexPoint Y.over)) (e i) a) = c i :=
    fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (by rw [hspan (e i)]; trivial)
  choose coeff hcoeff using hcombo
  obtain ⟨coeff_t, hcoeff_t⟩ : ∃ coeff_t : (↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) r) →₀ ℂ),
      (coeff_t.sum fun a coeff_a => coeff_a • rationalToComplexCohomology
        (TopCat.of (ComplexPoint Y.over)) r a) = ct :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (by rw [hspan r]; trivial)
  have hins_eq : ins = fun i => ∑ a ∈ (coeff i).support, (coeff i) a •
      DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
        (DirectSum.of _ (e i) a) := by
    funext i
    rw [hc i, ← hcoeff i]
    simp only [Finsupp.sum, map_sum, DirectSum.of_smul, DirectSum.map_of]
  have htest_eq : test = ∑ a ∈ coeff_t.support, coeff_t a •
      DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
        (DirectSum.of _ r a) := by
    rw [hct, ← hcoeff_t]
    simp only [Finsupp.sum, map_sum, DirectSum.of_smul, DirectSum.map_of]
  rw [← hM ins, hins_eq, htest_eq, MultilinearMap.map_sum_finset]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hterm0 : M (fun i => DirectSum.map (rationalToComplexCohomology
        (TopCat.of (ComplexPoint Y.over))) (DirectSum.of _ (e i) (ρ i)))
      (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
        (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) r b)) = 0 := by
    rw [hM]
    have h3 := hIn.2.2 d 0 (List.ofFn (fun i => DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) (e i) (ρ i)))
      (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) r b)
    have hof_eq : ∀ {i j : ℕ} (h : i = j)
        {a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) i)}
        {b : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) j)}, HEq a b ->
        DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) i a =
          DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) j b := by
      intro i j h a b hab
      subst h
      have hab' : a = b := eq_of_heq hab
      rw [hab']
    have hdesc0 : (descendantCorrelators Y (n + 1) (fun _ => 0)).2 d
        (Fin.snoc (fun i => DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) (e i) (ρ i)) (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) r b)) = 0 := by
      have h := descendantCorrelators_eq_zero_of_homogeneous_degree Y
        (TopologicalSpace.dim Y.over.left) (n + 1) (fun _ => 0) d (Fin.snoc e r)
        (Fin.snoc (fun i => cast (by rw [Fin.snoc_castSucc]) (ρ i))
          (cast (by rw [Fin.snoc_last]) b)) (by
          simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
            Finset.sum_const_zero, Nat.cast_zero, sub_zero]
          push_cast
          rw [← Nat.cast_sum]
          omega)
      convert h using 2
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hof_eq (Fin.snoc_last (α := fun _ : Fin (n + 1) => ℕ) r e) (cast_heq _ b)).symm
      · intro j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hof_eq (Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℕ) r e j) (cast_heq _ (ρ j))).symm
    rw [show List.ofFn (fun i => DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint Y.over))) (DirectSum.of _ (e i) (ρ i))) =
        (List.ofFn (fun i => DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) (e i) (ρ i))).map
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))) from by
        simp only [List.map_ofFn]
        congr 1]
    rw [h3]
    have hgen : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) Rat))
        (p : Fin l.length → ℕ), (∀ i, p i = 0) →
        ∀ (m : ℕ) (f : Fin m → OrdinaryCohomologyRing (ComplexPoint Y.over) Rat),
        l = List.ofFn f →
        (descendantCorrelators Y l.length p).2 d l.get =
          (descendantCorrelators Y m (fun _ => 0)).2 d f := by
      rintro l p hp m f rfl
      obtain rfl : p = fun _ => 0 := funext hp
      have key : ∀ (k : ℕ) (hk : k = m) (u : Fin k → OrdinaryCohomologyRing (ComplexPoint Y.over) Rat),
          (∀ i, u i = f (Fin.cast hk i)) →
          (descendantCorrelators Y k (fun _ => 0)).2 d u =
            (descendantCorrelators Y m (fun _ => 0)).2 d f := by
        rintro k rfl u hu
        obtain rfl : u = f := funext hu
        rfl
      exact key _ List.length_ofFn _ fun i => List.get_ofFn f i
    have hl : (List.ofFn (fun i => DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) (e i) (ρ i))) ++
          [DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) r b] =
        List.ofFn (Fin.snoc (fun i => DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) (e i) (ρ i)) (DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)) r b)) := by
      rw [Fin.snoc_eq_append, List.ofFn_add]
      simp [List.ofFn_cons]
    exact (congrArg (fun q : ℚ => (q : ℂ))
      ((hgen _ _ (fun i => by split_ifs <;> rfl) (n + 1) _ hl).trans hdesc0)).trans Rat.cast_zero
  simp only [MultilinearMap.map_smul_univ, LinearMap.smul_apply, hterm0, smul_zero]

end HodgeAtoms
