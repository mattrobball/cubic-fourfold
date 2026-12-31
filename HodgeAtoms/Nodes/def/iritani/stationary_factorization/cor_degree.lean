module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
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

variable (Y : SmoothProjectiveComplexVariety)

/-- The rational descendant correlators only depend on the insertions and powers as functions of the
position. -/
private theorem descendantCorrelators_list
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (l : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)) (p : Fin l.length → ℕ) (m : ℕ)
    (f : Fin m → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) (q : Fin m → ℕ)
    (hl : l = List.ofFn f) (hp : ∀ i j, i.val = j.val → p i = q j) :
    (descendantCorrelators Y l.length p).2 d l.get = (descendantCorrelators Y m q).2 d f := by
  subst hl
  have key : ∀ (k : ℕ) (hk : k = m) (u : Fin k → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
      (r : Fin k → ℕ), (∀ i, u i = f (Fin.cast hk i)) → (∀ i j, i.val = j.val → r i = q j) →
      (descendantCorrelators Y k r).2 d u = (descendantCorrelators Y m q).2 d f := by
    rintro k rfl u r hu hr
    have h1 : u = f := funext hu
    have h2 : r = q := funext fun i => hr i i rfl
    rw [h1, h2]
  exact key _ List.length_ofFn _ p (fun i => List.get_ofFn f i) hp

/-- The ordinary descendant correlator with a power of the cotangent class at the last marking
vanishes on homogeneous insertions and a homogeneous test class of the wrong total degree. -/
theorem cor_eq_zero_of_homogeneous_degree_ne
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
    (d : effectiveNumericalCurveClasses Y.structureMap) (k n : ℕ) (e : Fin n → ℕ)
    (ins : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hins : ∀ i, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (e i)),
      ins i = DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (e i) c)
    (r : ℕ)
    (ct : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (hdeg : ((∑ i, e i : ℕ) : ℤ) + (r : ℤ) ≠
      2 * ((TopologicalSpace.dim Y.over.left : ℤ) +
        numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d + (n : ℤ) + 1 - 3 - k)) :
    cor d k (List.ofFn ins) (DirectSum.of (fun k : ℕ => ↥((TopCat.of
      (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r ct) =
      0 := by
  have : ChartedSpace (Fin (2 * TopologicalSpace.dim Y.over.left) → ℝ)
      (ComplexPoint Y.over) :=
    (TauCeti.complexPiEquivRealPi (TopologicalSpace.dim Y.over.left)).toHomeomorph.chartedSpaceComp _
  let HQ : ℕ → Type := fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of Rat Rat) Rat (ModuleCat.of Rat Rat) k)
  let change := rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))
  have hof : ∀ (k : ℕ) (a : HQ k), DirectSum.map change (DirectSum.of HQ k a) =
      DirectSum.of (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) k (change k a) := fun k a =>
    DirectSum.map_of (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) k a
  obtain ⟨M, hM⟩ := hIn.2.1 d k n
  choose c hc using hins
  have hspan : ∀ k, Submodule.span ℂ (Set.range (change k)) = ⊤ :=
    fun k => compactManifold_rationalToComplex_span_eq_top
      (2 * TopologicalSpace.dim Y.over.left) (ComplexPoint Y.over) k
  have hcombo : ∀ i, ∃ coeff : HQ (e i) →₀ ℂ,
      (coeff.sum fun a coeff_a => coeff_a • change (e i) a) = c i :=
    fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (by rw [hspan (e i)]; trivial)
  choose coeff hcoeff using hcombo
  obtain ⟨coeff_t, hcoeff_t⟩ : ∃ coeff_t : HQ r →₀ ℂ,
      (coeff_t.sum fun a coeff_a => coeff_a • change r a) = ct :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (by rw [hspan r]; trivial)
  have hins_eq : ins = fun i => ∑ a ∈ (coeff i).support, (coeff i) a •
      DirectSum.map change (DirectSum.of HQ (e i) a) := by
    funext i
    rw [hc i, ← hcoeff i]
    simp only [Finsupp.sum, map_sum, DirectSum.of_smul, hof]
  have htest_eq : DirectSum.of (fun k : ℕ => ↥((TopCat.of
      (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r ct =
      ∑ a ∈ coeff_t.support, coeff_t a • DirectSum.map change (DirectSum.of HQ r a) := by
    rw [← hcoeff_t]
    simp only [Finsupp.sum, map_sum, DirectSum.of_smul, hof]
  have hterm0 : ∀ (ρ : ∀ i, HQ (e i)) (b : HQ r),
      M (fun i => DirectSum.map change (DirectSum.of HQ (e i) (ρ i)))
        (DirectSum.map change (DirectSum.of HQ r b)) = 0 := by
    intro ρ b
    let q : Fin (n + 1) → ℕ := fun i => if i.val = n then k else 0
    have hq : ∑ i, (q i : ℤ) = k := by
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
      · exact congrArg Nat.cast (ite_eq_left (Fin.val_last n))
      · intro i _
        have h1 : q i.castSucc = 0 := ite_eq_right (by rw [Fin.val_castSucc]; exact i.isLt.ne)
        rw [h1, Nat.cast_zero]
    have hof_eq : ∀ {i j : ℕ} (h : i = j) {a : HQ i} {b : HQ j}, HEq a b →
        DirectSum.of HQ i a = DirectSum.of HQ j b := by
      intro i j h a b hab
      subst h
      rw [eq_of_heq hab]
    let f : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
      Fin.snoc (fun i => DirectSum.of HQ (e i) (ρ i)) (DirectSum.of HQ r b)
    have hdesc0 : (descendantCorrelators Y (n + 1) q).2 d f = 0 := by
      have h := descendantCorrelators_eq_zero_of_homogeneous_degree Y
        (TopologicalSpace.dim Y.over.left) (n + 1) q d (Fin.snoc e r)
        (Fin.snoc (fun i => cast (by rw [Fin.snoc_castSucc]) (ρ i))
          (cast (by rw [Fin.snoc_last]) b)) (by
          rw [hq]
          simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          push_cast
          rw [← Nat.cast_sum]
          omega)
      convert h using 2
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [f, Fin.snoc_last]
        exact (hof_eq (Fin.snoc_last (α := fun _ : Fin (n + 1) => ℕ) r e) (cast_heq _ b)).symm
      · intro j
        simp only [f, Fin.snoc_castSucc]
        exact (hof_eq (Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℕ) r e j)
          (cast_heq _ (ρ j))).symm
    have hlist : List.ofFn (fun i => DirectSum.map change (DirectSum.of HQ (e i) (ρ i))) =
        (List.ofFn fun i => DirectSum.of HQ (e i) (ρ i)).map (DirectSum.map change) := by
      rw [List.map_ofFn]
      rfl
    have hl : (List.ofFn fun i => DirectSum.of HQ (e i) (ρ i)) ++ [DirectSum.of HQ r b] =
        List.ofFn f := by
      rw [show f = _ from Fin.snoc_eq_append _ _, List.ofFn_add]
      simp
    rw [hM, hlist]
    refine (hIn.2.2 d k (List.ofFn fun i => DirectSum.of HQ (e i) (ρ i))
      (DirectSum.of HQ r b)).trans ?_
    refine (congrArg (fun q : ℚ => (q : ℂ))
      ((descendantCorrelators_list Y d _ _ (n + 1) f q hl fun i j hij => ?_).trans hdesc0)).trans
        Rat.cast_zero
    show (if i.val = _ then k else 0) = if j.val = n then k else 0
    rw [hij, List.length_ofFn]
  rw [← hM ins, hins_eq, htest_eq, MultilinearMap.map_sum_finset]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [MultilinearMap.map_smul_univ, LinearMap.smul_apply, hterm0, smul_zero]

end HodgeAtoms
