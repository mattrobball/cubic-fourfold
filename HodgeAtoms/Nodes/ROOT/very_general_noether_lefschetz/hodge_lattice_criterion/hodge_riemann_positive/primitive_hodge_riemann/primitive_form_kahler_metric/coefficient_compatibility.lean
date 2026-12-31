module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

/-! The rational-to-complex and real-to-complex coefficient paths agree on an integral class. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.coefficient_compatibility"]
theorem primitiveFormCoefficientCompatibility
    (T : TopCat.{0}) (n : ℕ) (x : AlgebraicTopology.Singular.Cohomology ℤ T n) :
    let EU : ∀ (k : Type) [CommRing k],
        (TauCeti.singularCohomologyFunctor (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) n).obj (Opposite.op T) ≅
          (TauCeti.singularCohomologyFunctor (ModuleCat.of k k) k
            (ModuleCat.of k k) n).obj (Opposite.op T) :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    let ωA := (HodgeAtoms.integralCoefficientMap T n).hom
      ((HodgeAtoms.cochainModelComparison ℤ T n).hom x)
    let x_R := (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.2 n
      ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ T n).hom x)))
    HodgeAtoms.rationalToComplexCohomology T n ωA =
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 n
        ((EU ℝ).inv x_R)) := by
  intro EU ωA x_R
  let z := (HodgeAtoms.cochainModelComparison ℤ T n).hom x
  let zU := (EU ℤ).inv z
  let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
  have hmap : HodgeAtoms.integralCoefficientMap T n =
      (EU ℤ).inv ≫ (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).1.2 n ≫
        R.map (EU ℚ).hom := by
    rw [HodgeAtoms.integralCoefficientMap_eq,
      (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).2.2 n]
    simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
    have nat := (ShortComplex.homologyFunctorIso R).hom.naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).map
        (HodgeAtoms.singularCochainULiftIso ℚ T).1.hom)
    exact congrArg (fun u => (EU ℤ).inv ≫ HomologicalComplex.homologyMap
      (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).1.1 n ≫ u) nat
  have hQ : ωA = (EU ℚ).hom
      (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).1.2 n).hom zU) := by
    dsimp only [ωA]
    rw [hmap]
    rfl
  refine (congrArg (HodgeAtoms.rationalToComplexCohomology T n) hQ).trans ?_
  refine (HodgeAtoms.rationalToComplexCohomology_apply T n _).trans ?_
  change (EU ℂ).hom (((HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n).hom
      ((EU ℚ).inv ((EU ℚ).hom
        (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).1.2 n).hom zU)))) =
    (EU ℂ).hom (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 n).hom
      ((EU ℝ).inv ((EU ℝ).hom
        (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) T).1.2 n).hom zU))))
  have path (k : Type) [CommRing k] (f : k →+* ℂ) :
      ((HodgeAtoms.singularCoefficientChange f T).1.2 n).hom
        ((EU k).inv ((EU k).hom
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom k) T).1.2 n).hom zU))) =
          ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n).hom zU := by
    let v := ((HodgeAtoms.singularCoefficientChange (Int.castRingHom k) T).1.2 n).hom zU
    have cancel : (EU k).inv ((EU k).hom v) = v :=
      congrArg (fun g => g.hom v) (EU k).hom_inv_id
    refine (congrArg ((HodgeAtoms.singularCoefficientChange f T).1.2 n).hom cancel).trans ?_
    refine (HodgeAtoms.singularCoefficientChange_tower T n (Int.castRingHom k) f zU).trans ?_
    exact congrArg (fun ρ : ℤ →+* ℂ =>
      ((HodgeAtoms.singularCoefficientChange ρ T).1.2 n).hom zU) (Subsingleton.elim _ _)
  exact congrArg (fun v => (EU ℂ).hom v)
    ((path ℚ (algebraMap ℚ ℂ)).trans (path ℝ (algebraMap ℝ ℂ)).symm)

end
