module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open QRR Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Use the represented numerical fibre as the central index of an ordered tuple. -/
theorem bigJFixed_central_class_sum (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom)
    (a : Fin n → CohomologyRing F) (k : Fin n → ℕ) :
    eulerNormalizationTwistedCorrelator F hw V n d a k =
      ∑ b : ↥(representedStableMapNumericalFiber F d),
        eulerTwistedCorrelatorFixedClass F hw V n b.val.2 a k := by
  classical
  rw [eulerNormalizationTwistedCorrelator_def]
  symm
  refine Finset.sum_bij (fun b _ => b.val.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b _
    obtain ⟨h,e⟩ := (mem_representedStableMapNumericalFiber F d _).mp b.property
    rw [e] at h
    exact (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite F d)).mpr h
  · intro b _ c _ h
    exact Subtype.ext (Prod.ext (((mem_representedStableMapNumericalFiber F d _).mp b.property).2.trans
      ((mem_representedStableMapNumericalFiber F d _).mp c.property).2.symm) h)
  · intro β h
    exact ⟨⟨(d,β), (mem_representedStableMapNumericalFiber F d _).mpr
      ⟨(Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite F d)).mp h,rfl⟩⟩, Finset.mem_univ _, rfl⟩

/-- A nonzero central test bounds each smoothing exponent, independently
of the branch moments and of the chosen basis labels. -/
theorem bigJFixed_central_bound (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (s : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (a : Fin (s+1) → CohomologyRing F) (t : Fin s → ℕ) (j : ℕ)
    (h : eulerTwistedCorrelatorFixedClass F hw V (s+1) β a
      (Fin.snoc (α := fun _ => ℕ) t j) ≠ 0) (i : Fin s) :
    t i ∈ Finset.range ((gwVirtualDimension F (s+1) β).toNat + 1) := by
  let k := Fin.snoc (α := fun _ => ℕ) t j
  have le : (k i.castSucc : ℤ) ≤ ∑ l, (k l : ℤ) :=
    Finset.single_le_sum (f := fun l => (k l : ℤ)) (fun _ _ => by positivity) (Finset.mem_univ _)
  have hi : k i.castSucc = t i := Fin.snoc_castSucc _ _ _
  rw [Finset.mem_range]
  by_contra hn
  apply h
  rw [eulerTwistedCorrelatorFixedClass_def,
    qrrTwistedCorrelator_fst_eq_zero_of_lt_sum F hw V (s+1) k β a (by omega), map_zero, mul_zero]

end HodgeAtoms
