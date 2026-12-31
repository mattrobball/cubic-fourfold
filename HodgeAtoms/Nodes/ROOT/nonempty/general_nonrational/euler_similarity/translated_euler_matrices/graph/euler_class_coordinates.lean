module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_euler_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_class_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.euler_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.ambient_weights

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The ambient coordinates of the restricted Euler class retain the unit and the
higher Hodge coordinates, with their integral Euler weights. -/
theorem translatedEulerClass_coordinates
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hk : ∀ i, 2 ≤ k i ∧ deg i.1 = 2 * k i)
    {I : Type} [Fintype I] [DecidableEq I]
    (e : Module.Basis I ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (ret : Fin (s + 1) → I)
    (hret : ∀ i, e (ret i) = complexPointULiftToBetti Y.over (φ i).val) :
    let V := Option {i : Fin (s + 1) // m < i.val}
    let R := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let coord : V → R := fun v => TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)
    let c₁ := DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
      2 (complexifiedTangentChernClass Y)
    restrictedEulerClass Y A s m φ deg =
      ∑ i, e i ⊗ₜ[ℂ] (algebraMap ℂ R (e.repr c₁ i) +
        (if i = ret 0 then coord none else 0) +
        ∑ j : {j : Fin (s + 1) // m < j.val},
          if i = ret j.1 then ((1 : ℤ) - (k j : ℤ)) • coord (some j) else 0) := by
  intro V R coord c₁
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  refine (restrictedEulerClass_eq_coefficient_form Y A s m φ deg hunit k hk).trans ?_
  have hc : complexPointULiftToBetti Y.over (DirectSum.of _ 2
      (actualTangentFirstChernClassTC Y N)) = c₁ := by
    refine (complexPointULiftToBetti_of Y.over (d := 2)
      (actualTangentFirstChernClassTC Y N)).trans ?_
    exact congrArg (DirectSum.of (fun n => Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint Y.over)) n) 2) (tangentChernClass_comparison Y)
  refine Eq.trans ?_ (translatedEulerAmbientWeights e c₁ (ret 0)
    (fun j : {j : Fin (s + 1) // m < j.val} => ret j.1) (coord none)
    (fun j => ((1 : ℤ) - (k j : ℤ)) • coord (some j)))
  simp only [hret]
  congr 2
  exact congrArg (fun z => z ⊗ₜ[ℂ] (1 : R)) hc

end HodgeAtoms
