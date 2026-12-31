module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Other.AlgebraicGeometry.Hodge.Filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.cycle_class_type_pp
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_direct

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

open scoped Classical in
/-- The cohomological cycle class of a rational Chow class on a smooth projective complex variety
is a rational Hodge class, read through the canonical comparison of the two singular cochain
models. Outside the range of possible dimensions the Chow class and its cycle class are zero. -/
theorem projectiveCohomologicalClass_hodge
    (V : SmoothProjectiveComplexVariety) (m : ℕ) (k : ℤ)
    [SmoothOfRelativeDimension m V.over.hom] :
    letI : IsLocallyNoetherian V.over.left := inferInstanceAs (IsLocallyNoetherian V.scheme)
    letI : LocallyOfFiniteType (V.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType V.structureMap)
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint V.over), ParacompactSpace U :=
      openParacompactSpace V.over
    ∀ z : TensorProduct ℤ ℚ (ChowGroup V.scheme k),
      let T := TopCat.of (ComplexPoint V.over)
      let cl := projectiveCohomologicalClass V.over m k z
      let p := ((m : ℤ) - k).toNat
      (∀ (_ : 0 ≤ k ∧ k ≤ (m : ℤ)) (he : 2 * (m : ℤ) - 2 * k = ((2 * p : ℕ) : ℤ)),
        let c := Eq.mp (congrArg (fun j : ℤ => ↥(show ModuleCat ℚ from match j with
          | .ofNat t => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) t
          | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) he) cl
        (rationalCohomologyLinearEquivSingularCohomology V.over (2 * p)).symm
          ((cochainModelComparison ℚ T (2 * p)).inv.hom c) ∈ hodgeClasses ℚ V.over p) ∧
      ((k < 0 ∨ (m : ℤ) < k) → z = 0 ∧ cl = 0) := by
  intro z T cl p
  have h := cycleClass_mem_hodgeClasses V m k
  refine ⟨fun hk he => ?_, fun hk => (h.2 hk).1 z⟩
  intro c
  have hc := chosenWitnessTransportDirect T (2 * p) c
  have hc' : (cochainModelComparison ℚ T (2 * p)).inv.hom c =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * p)).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) T)).hom.hom c := hc.symm
  rw [hc']
  have hCycle := h.1 hk z
  dsimp only at hCycle
  dsimp only [c, T, cl, p]
  with_reducible_and_instances exact hCycle

end HodgeAtoms
