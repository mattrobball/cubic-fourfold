module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.change.finite_borel_descendant_stable
import HodgeAtoms.Nodes.change.finite_borel_descendant_sum_over_classes
import HodgeAtoms.Nodes.change.stable_map_borel_descendant_degree_support
import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- A degreewise linear map takes a pure element to a pure element of the same degree. -/
private theorem toModule_lof_comp_of_pure {A B : ℕ → Type} [∀ j, AddCommGroup (A j)]
    [∀ j, Module ℂ (A j)] [∀ j, AddCommGroup (B j)] [∀ j, Module ℂ (B j)]
    (f : ∀ j, A j →ₗ[ℂ] B j) (x : DirectSum ℕ A) (e : ℕ) (hx : x = DirectSum.of A e (x e)) :
    DirectSum.toModule ℂ ℕ (DirectSum ℕ B) (fun j => (DirectSum.lof ℂ ℕ B j).comp (f j)) x =
      DirectSum.of B e (f e (x e)) := by
  conv_lhs => rw [hx, ← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
  rfl

/-- If the assembled descendant class of a pure family of insertions has a nonzero component of
degree `q`, then the term of some represented class at stage `q` has a nonzero component of
degree `q`, for insertions pure of the same degrees. -/
private theorem assembled_component_ne_zero_exists
    {D β : Type*} [Zero D] [DecidableEq D]
    {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (stages : ∀ s, FiniteBorelDescendantStage classes n s (2 * s)
      (borelApproximation Y s) (borelApproximation PUnit s))
    (gamma : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y j)))
    (k : Fin n → ℕ) (bound : ℕ) (e : Fin n → ℕ)
    (hgamma : ∀ i, gamma i = DirectSum.of _ (e i) (gamma i (e i)))
    (bounded) (compatible) (q : ℕ)
    (hq : (tequivariantGromovWittenDescendantTheory d classes numerical represented support Y
      stages gamma k bound bounded compatible) q ≠ 0) :
    ∃ (c : classes) (u : ∀ i, (Hβ : borelApproximation Y q) (e i)),
      let one : Finset PUnit.{1} := Finset.univ
      (finiteBorelDescendantCoefficient d one (fun _ => d) (fun _ => True)
        (by intro z; simp [one]) ((stages q).reindex (fun _ : one => c))
        (fun i => DirectSum.of (Hβ : borelApproximation Y q) (e i) (u i)) k) q ≠ 0 := by
  by_contra hcon
  have hzero : ∀ (c : classes) (u : ∀ i, (Hβ : borelApproximation Y q) (e i)),
      (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
        (fun _ => True) (by intro z; simp)
        ((stages q).reindex (fun _ : (Finset.univ : Finset PUnit.{1}) => c))
        (fun i => DirectSum.of (Hβ : borelApproximation Y q) (e i) (u i)) k) q = 0 :=
    fun c u => by_contra fun h => hcon ⟨c, u, h⟩
  have hst := tequivariantGromovWittenDescendantTheory_stable d classes numerical represented
    support Y stages gamma k bound bounded compatible q q (by omega)
  dsimp only at hst
  rw [finiteBorelDescendantSumOverClasses, DirectSum.sum_apply,
    Finset.sum_eq_zero] at hst
  · have h1 := (LinearEquiv.map_eq_zero_iff _).mp hst
    exact hq ((finiteBorelCohomologyStability PUnit.{1} q q q le_rfl (by omega)).injective
      (((dite_eq_left (le_refl q)).symm.trans h1).trans (map_zero _).symm))
  · intro c _
    exact (congrArg (fun g => (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
      (fun _ => d) (fun _ => True) (by intro z; simp)
      ((stages q).reindex (fun _ : (Finset.univ : Finset PUnit.{1}) => c)) g k) q)
      (funext fun i => toModule_lof_comp_of_pure _ (gamma i) (e i) (hgamma i))).trans (hzero c _)

attribute [local instance] Classical.propDecidable

/-- The degree of a geometric Borel descendant integral value: a nonzero coefficient in position
`r` forces the virtual-dimension degree equation. -/
theorem integral_coeff_eq (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (e : Fin n → ℕ) (ψ : Fin n → ℕ)
    (p : Polynomial ℂ) (hval : IsGeometricBorelDescendantValue Y n d ins ψ p)
    (hins : ∀ i k, (ins i) k ≠ 0 → k = e i) (r : ℕ) (hr : p.coeff r ≠ 0) :
    2 * (r : ℤ) = (∑ i, ((e i : ℤ) + 2 * (ψ i : ℤ))) -
      2 * (TopologicalSpace.dim Y.over.left : ℤ) -
      novikovCurveDegree Y d - 2 * (n : ℤ) + 6 := by
  haveI hS : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  obtain ⟨⟨stages, mark, compat, hvalue⟩, -⟩ := hval
  have hsupport := stableMapBorelDescendantDegreeSupport Y n d ins ψ stages mark
  have hpure : ∀ i, ins i = DirectSum.of _ (e i) (ins i (e i)) := by
    intro i
    refine DFinsupp.ext fun k => ?_
    by_cases hk : k = e i
    · subst hk
      exact Eq.symm (DirectSum.of_eq_same _ _)
    · rw [DirectSum.of_eq_of_ne _ _ _ hk]
      exact by_contra fun h => hk (hins i k h)
  have hne := aeval_borelLambda_punit_component_ne_zero p r hr
  rw [hvalue, geometricBorelDescendantIntegral_eq, representedBorelDescendantAssembly_eq] at hne
  obtain ⟨c, u, hc⟩ := assembled_component_ne_zero_exists d _ _ _ _ _ stages ins ψ _ e hpure _ _
    (2 * r) hne
  have hdeg := not_imp_comm.mp (hsupport.2 (2 * r) c e u (2 * r)) hc
  have hmem := (mem_representedStableMapNumericalFiber Y d c.val).mp c.property
  rw [gwVirtualDimension_eq Y (TopologicalSpace.dim Y.over.left) n c.val.2,
    tangentFirstChern_eq_numerical_of_represented Y (TopologicalSpace.dim Y.over.left) c.val.1
      c.val.2 hmem.1, hmem.2] at hdeg
  have hnov : novikovCurveDegree Y d = 2 * (letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (IsProper Y.structureMap)
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
          (Y.over.left ↘ Spec (.of ℂ)) := hS
      numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d) := by
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of ℂ)) := hS
    exact actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Y.over
      (TopologicalSpace.dim Y.over.left) d
  rw [hnov]
  push_cast at hdeg
  linarith

end HodgeAtoms
