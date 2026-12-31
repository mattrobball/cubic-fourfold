module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The complex points of `ℙ¹` form a nonempty space whose singular cohomology with complex
coefficients has rank `1` in degrees `0` and `2` and rank `0` in every other degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.projective_line_cohomology_rank"]
theorem projective_line_cohomology_rank :
    Nonempty (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))) ∧
    ∀ m : ℕ, Module.rank ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
        (Opposite.op (TopCat.of (ComplexPoint
          (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))))))) =
      if Even m ∧ m ≤ 2 then 1 else 0 := by
  let g := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 1
  let f : TauCeti.ComplexProjectiveSpace 1 →
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))) :=
    fun x => ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1) (g x)
  have hc : Continuous f :=
    ComplexProjectiveSpace.continuous_projectivizationToComplexPoint.comp g.continuous
  have hbij : Function.Bijective f :=
    ⟨(projectivization_injective 1).comp g.injective,
      ComplexProjectiveSpace.surjective_projectivizationToComplexPoint.comp g.surjective⟩
  let h := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  refine ⟨⟨f (g.symm (Projectivization.mk ℂ (fun _ => (1 : ℂ))
    (fun h0 => one_ne_zero (congrFun h0 0))))⟩, fun m => ?_⟩
  let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (TauCeti.ComplexProjectiveSpace 1))
      (Y := TopCat.of (ComplexPoint
        (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))))) h).op
  have hRankEq : Module.rank ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
        (Opposite.op (TopCat.of (ComplexPoint
          (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))))))) =
      Module.rank ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
        (Opposite.op (TopCat.of (TauCeti.ComplexProjectiveSpace 1)))) :=
    iso.toLinearEquiv.rank_eq
  rw [hRankEq]
  by_cases hcond : Even m ∧ m ≤ 2
  · rw [if_pos hcond]
    obtain ⟨⟨i, rfl⟩, hm⟩ := hcond
    have hi : i ≤ 1 := by omega
    have e := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℂ (ModuleCat.of ℂ ℂ) (n := 1) (i := i) hi
    have h1 : Module.rank ℂ ((TopCat.of (TauCeti.ComplexProjectiveSpace 1)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (i + i)) = 1 := by
      rw [← two_mul]
      rw [e.rank_eq]
      exact CommSemiring.rank_self ℂ
    change Module.rank ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (i + i)).obj
        (Opposite.op (TopCat.of (TauCeti.ComplexProjectiveSpace 1)))) = 1
    change Module.rank ℂ ((TopCat.of (TauCeti.ComplexProjectiveSpace 1)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (i + i)) = 1
    exact h1
  · rw [if_neg hcond]
    have hzero : CategoryTheory.Limits.IsZero ((TopCat.of (TauCeti.ComplexProjectiveSpace 1)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) := by
      by_cases hEven : Even m
      · have hlt : 2 < m := by
          rw [not_and] at hcond
          have := hcond hEven
          omega
        exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := 1) (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) hlt
      · have hOdd : Odd m := Nat.not_even_iff_odd.mp hEven
        exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := 1) (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) hOdd
    haveI : Subsingleton ((TopCat.of (TauCeti.ComplexProjectiveSpace 1)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) :=
      ModuleCat.subsingleton_of_isZero hzero
    change Module.rank ℂ ((TopCat.of (TauCeti.ComplexProjectiveSpace 1)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) = 0
    exact rank_zero_iff (R := ℂ) (M := _) |>.mpr inferInstance

end HodgeAtoms
