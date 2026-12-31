module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicTopology

namespace HodgeAtoms

/-- The degree-two Borel class `λ` restricts to zero along the fibre inclusion
`Y → E_2 ×_T Y`: the projective projection after the fibre inclusion is constant,
so the pullback of `λ` factors through `H^2` of a point. Hence `λ` evaluates to
zero on every ordinary fibre class, obtained by pushing an integral degree-two
homology class of `Y` forward along the fibre inclusion. -/
theorem borelLambda_fibreInclusion_eq_zero {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion Y 2) 2).hom
      (DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
        (borelLambda Y ℂ)) = 0 ∧
    ∀ σ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of Y) 2,
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation Y 2) ℂ 2
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
          (borelLambda Y ℂ))).hom
        (integralToComplexHomology (borelApproximation Y 2) 2
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map (borelFibreInclusion Y 2)).hom σ)) = 0 := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  set lam2 : borelCohomology (ModuleCat.of ℂ ℂ) Y 2 :=
    DirectSum.component ℂ ℕ
      (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
      (borelLambda Y ℂ) with hlam2def
  have hlam : lam2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
        (weightOneChernClass 2) :=
    borelLambda_component_two_eq Y
  have hfconst : ∀ (t : ℂˣ) (y : Y),
      ContinuousMap.const Y PUnit.unit (t • y) =
        t • ContinuousMap.const Y PUnit.unit y :=
    fun t y => Subsingleton.elim _ _
  have hproj : borelApproximationMap (ContinuousMap.const Y PUnit.unit) hfconst 2 ≫
        TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2) =
      TopCat.ofHom (finiteModelProjectiveProjection Y 2) := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjectiveProjection PUnit.{1} 2
        (borelApproximationMap (ContinuousMap.const Y PUnit.unit) hfconst 2
          (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelProjectiveProjection Y 2 (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [borelApproximationMap_mk]
    change TauCeti.ComplexProjectiveSpace.mk 2 _ = TauCeti.ComplexProjectiveSpace.mk 2 _
    congr 1
    apply Subtype.ext
    simp only [TauCeti.coe_normalizeToSphere_apply]
  have hfibrecomp := borelFibreInclusion_borelApproximationMap_comp
    (ContinuousMap.const Y PUnit.unit) hfconst 2
  let x0 : TauCeti.ComplexProjectiveSpace 2 :=
    finiteModelProjectiveProjection PUnit.{1} 2 (borelFibreInclusion PUnit.{1} 2 PUnit.unit)
  have hconst : borelFibreInclusion Y 2 ≫
        TopCat.ofHom (finiteModelProjectiveProjection Y 2) =
      TopCat.const x0 := by
    calc borelFibreInclusion Y 2 ≫ TopCat.ofHom (finiteModelProjectiveProjection Y 2)
        = borelFibreInclusion Y 2 ≫ (borelApproximationMap
            (ContinuousMap.const Y PUnit.unit) hfconst 2 ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2)) :=
          congrArg (fun g => borelFibreInclusion Y 2 ≫ g) hproj.symm
      _ = (borelFibreInclusion Y 2 ≫ borelApproximationMap
            (ContinuousMap.const Y PUnit.unit) hfconst 2) ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2) :=
          (Category.assoc _ _ _).symm
      _ = (TopCat.ofHom (ContinuousMap.const Y PUnit.unit) ≫
            borelFibreInclusion PUnit.{1} 2) ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2) :=
          congrArg (fun g => g ≫ TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2))
            hfibrecomp
      _ = TopCat.ofHom (ContinuousMap.const Y PUnit.unit) ≫
            (borelFibreInclusion PUnit.{1} 2 ≫
              TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2)) :=
          Category.assoc _ _ _
      _ = TopCat.const x0 := by
          ext y
          rfl
  have hconst_pull : ∀ {A B : TopCat.{0}} (x0 : B)
        (c : ↥(B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.const x0 : A ⟶ B) 2).hom c = 0 := by
    intro A B x0 c
    have hz : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.const x0 : A ⟶ B) 2 = 0 :=
      TopCat.singularCohomologyMap_const_eq_zero x0 (by norm_num : (2 : ℕ) ≠ 0)
    rw [hz]
    simp
  have hrestr : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y 2) 2).hom lam2 = 0 := by
    rw [hlam]
    change ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2) ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelFibreInclusion Y 2) 2).hom (weightOneChernClass 2) = 0
    rw [← TopCat.singularCohomologyMap_comp]
    refine (congrArg (fun g => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) g 2).hom (weightOneChernClass 2)) hconst).trans ?_
    exact hconst_pull (A := TopCat.of Y)
      (B := TopCat.of (TauCeti.ComplexProjectiveSpace 2)) x0 (weightOneChernClass 2)
  refine ⟨hrestr, ?_⟩
  intro σ
  have hnat := singularKronecker_integralToComplexHomology_naturality
    (borelFibreInclusion Y 2) lam2 σ
  rw [← hnat]
  have heq : (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2).map (borelFibreInclusion Y 2).op).hom lam2) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion Y 2) 2).hom lam2 := rfl
  rw [heq, hrestr]
  simp

end HodgeAtoms
