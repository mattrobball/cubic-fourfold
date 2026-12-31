module

public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import SymplecticGeometry.Geometry.Manifold.Projectivization.HyperplaneClass
import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
import TauCeti.LinearAlgebra.ExtendByZero
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace HodgeAtoms

/-- A hyperplane class and a projective-line cycle on complex projective two-space
 have integral pairing one. -/
theorem complexProjectivePlane_integralPairing_one :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
    ∃ (β : P.integralCohomology 2) (τ : ↑(Singular.Homology ℤ P 2)),
      P.integralKronecker 2 β τ = 1 := by
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let Q := TopCat.of (Projectivization ℂ (Fin 3 → ℂ))
  let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
  let ι : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ Fin.castSucc
  have hi : Function.Injective ι := by
    intro x y h
    have hh := congrArg Fin.init h
    simpa only [ι, Function.ExtendByZero.init_linearMap_castSucc] using hh
  let j : X ⟶ Q := TopCat.ofHom (Projectivization.mapContinuousMap ι hi)
  let eqv : P ≅ Q := TopCat.isoOfHomeo (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2)
  let hyper : Q.integralCohomology 2 := Projectivization.hyperplaneClass (Fin 3 → ℂ)
  let o := SymplecticGeometry.complexManifoldHomologicalOrientation (Fin 1 → ℂ)
    (Projectivization ℂ (Fin 2 → ℂ)) (Module.finrank_fin_fun ℂ)
  let hn : Module.finrank ℝ (Fin 1 → ℂ) = 2 :=
    SymplecticGeometry.finrank_real_of_finrank_complex_eq_add_one (Module.finrank_fin_fun ℂ)
  let v : ↑(Singular.Homology ℤ X 2) := o.intFundamentalClass hn
  have hline : X.integralKronecker 2 (TopCat.singularCohomologyMap j 2 hyper) v = 1 := by
    have hnorm := Projectivization.complexManifoldEvalFundamentalClass_map_hyperplaneClass ι hi
    rw [SymplecticGeometry.complexManifoldEvalFundamentalClass_def] at hnorm
    change o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (ContinuousMap.id _)
      (TopCat.singularCohomologyMap j 2 hyper) = 1 at hnorm
    have ht := o.evalFundamentalClass_eq_singularKronecker_integralCohomologyEquiv hn
      (ContinuousMap.id (Projectivization ℂ (Fin 2 → ℂ)))
      (TopCat.singularCohomologyMap j 2 hyper)
    rw [TopCat.ofHom_id] at ht
    change o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) (ContinuousMap.id _)
        (TopCat.singularCohomologyMap j 2 hyper) =
      (@TopCat.singularKronecker _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        X ℤ _ ModuleCat.instLinear 2 (X.integralCohomologyEquiv 2
          (TopCat.singularCohomologyMap j 2 hyper))).hom
        (Singular.homologyMap ℤ 2 (𝟙 X) v) at ht
    rw [Singular.homologyMap_id] at ht
    simpa only [TopCat.integralKronecker_apply, LinearMap.id_apply] using ht.symm.trans hnorm
  let d : ↑(Singular.Homology ℤ Q 2) := Singular.homologyMap ℤ 2 j v
  let τ : ↑(Singular.Homology ℤ P 2) := Singular.homologyMap ℤ 2 eqv.inv d
  have hp : Singular.homologyMap ℤ 2 eqv.hom τ = d := by
    change Singular.homologyMap ℤ 2 eqv.hom (Singular.homologyMap ℤ 2 eqv.inv d) = d
    rw [← LinearMap.comp_apply, ← Singular.homologyMap_comp, eqv.inv_hom_id,
      Singular.homologyMap_id]
    rfl
  refine ⟨TopCat.singularCohomologyMap eqv.hom 2 hyper, τ, ?_⟩
  rw [TopCat.integralKronecker_naturality]
  change Q.integralKronecker 2 hyper (Singular.homologyMap ℤ 2 eqv.hom τ) = 1
  rw [hp]
  have hnat := TopCat.integralKronecker_naturality j 2 hyper v
  change X.integralKronecker 2 (TopCat.singularCohomologyMap j 2 hyper) v =
    Q.integralKronecker 2 hyper d at hnat
  exact hnat.symm.trans hline

end HodgeAtoms
