module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The coefficient comparison preserves the nonzero degree-zero unit, whose Hodge type is
`(0,0)`. -/
@[blueprint "singular_hodge_unit_lifted"]
theorem singularHodgeUnitULift
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] [Nonempty Y] :
    let T := TopCat.of Y
    let unit (k : Type) [CommRing k] :=
      (((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso k T).1).inv.hom) (TopCat.singularCohomologyZeroOne (k := k) T)
    (complexCoefficients Y 0).1.1 (unit ℚ) = unit ℂ ∧
      unit ℂ ∈ hodgeComponentULift (E := E) Y 0 0 ∧ unit ℂ ≠ 0 := by
  intro T unit
  have hCoefficient : (complexCoefficients Y 0).1.1 (unit ℚ) = unit ℂ := by
    let eQ := (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℚ T).1
    let eC := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℂ T).1
    apply eC.toLinearEquiv.injective
    change eC.hom.hom ((complexCoefficients Y 0).1.1 (unit ℚ)) = eC.hom.hom (unit ℂ)
    have hRHS : eC.hom.hom (unit ℂ) = TopCat.singularCohomologyZeroOne (k := ℂ) T := by
      exact LinearEquiv.apply_symm_apply eC.toLinearEquiv _
    rw [hRHS]
    apply TauCeti.singularCohomologyZero_ext
    intro x
    rw [TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne]
    -- Track the constant 0-cocycle 1 through eQ.inv, singularCoefficientChange, and eC.hom
    let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let BQ := ModuleCat.of ℚ (ULift.{0} ℚ)
    let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
    let DQ := T.singularCochainComplex (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℚ)) ℚ
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℚ))
    let DQU := T.singularCochainComplex BQ ℚ BQ
    let DCU := T.singularCochainComplex BC ℂ BC
    let DC := T.singularCochainComplex (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℂ)) ℂ
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℂ))
    let G := singularCoefficientChange (algebraMap ℚ ℂ) T
    let φQ : DQ.cycles 0 := T.constSingularCocycle ℚ (𝟙 (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℚ)))
    let φQU : DQU.cycles 0 := (HomologicalComplex.cyclesMap (singularCochainULiftIso ℚ T).1.inv 0).hom φQ
    have hunitQ : unit ℚ = DQU.homologyπ 0 φQU := by
      change (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ T).1.inv 0).hom
          (TopCat.singularCohomologyZeroOne (k := ℚ) T) = DQU.homologyπ 0 φQU
      rw [TopCat.singularCohomologyZeroOne_def]
      exact congrArg (fun f => f.hom φQ)
        (HomologicalComplex.homologyπ_naturality (singularCochainULiftIso ℚ T).1.inv 0)
    have hvalQ : ∀ σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 0)),
        ((SSet.ιChainComplex (R := BQ) (TopCat.toSSet.obj T) σ ≫
          DQU.iCycles 0 φQU).hom (ULift.up 1)).down = (1 : ℚ) := by
      intro σ
      rw [← (singularCochainULiftIso ℚ T).2 0 (DQU.iCycles 0 φQU) σ]
      have hcomp : ((singularCochainULiftIso ℚ T).1.hom.f 0).hom (DQU.iCycles 0 φQU) =
          DQ.iCycles 0 φQ := by
        have h1 : (HomologicalComplex.cyclesMap (singularCochainULiftIso ℚ T).1.inv 0 ≫
            DQU.iCycles 0 ≫ (singularCochainULiftIso ℚ T).1.hom.f 0) = DQ.iCycles 0 := by
          rw [HomologicalComplex.cyclesMap_i_assoc,
            ← HomologicalComplex.comp_f, (singularCochainULiftIso ℚ T).1.inv_hom_id,
            HomologicalComplex.id_f, Category.comp_id]
          rfl
        exact congrArg (fun f => f.hom φQ) h1
      rw [hcomp, TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
      rfl
    let ψRU : ((R.mapHomologicalComplex (ComplexShape.up ℕ)).obj DCU).cycles 0 :=
      (HomologicalComplex.cyclesMap G.1.1 0).hom φQU
    let ψCU : DCU.cycles 0 := ((DCU.sc 0).mapCyclesIso R).hom.hom ψRU
    have hcoeff : (complexCoefficients Y 0).1.1 (unit ℚ) = DCU.homologyπ 0 ψCU := by
      have h1 : (complexCoefficients Y 0).1.1 (unit ℚ) = (G.1.2 0).hom (unit ℚ) := rfl
      rw [h1, G.2.2 0, hunitQ]
      change (((DCU.sc 0).mapHomologyIso R).hom.hom
        ((HomologicalComplex.homologyMap G.1.1 0).hom (DQU.homologyπ 0 φQU))) =
          DCU.homologyπ 0 ψCU
      have hnat := congrArg (fun f => f.hom φQU)
        (HomologicalComplex.homologyπ_naturality G.1.1 0)
      change (HomologicalComplex.homologyMap G.1.1 0).hom (DQU.homologyπ 0 φQU) =
        ((R.mapHomologicalComplex (ComplexShape.up ℕ)).obj DCU).homologyπ 0 ψRU at hnat
      rw [hnat]
      exact congrArg (fun f => f.hom ψRU)
        (ShortComplex.homologyπ_comp_mapHomologyIso_hom (DCU.sc 0) R)
    let ψC : DC.cycles 0 := (HomologicalComplex.cyclesMap (singularCochainULiftIso ℂ T).1.hom 0).hom ψCU
    have heC : eC.hom.hom ((complexCoefficients Y 0).1.1 (unit ℚ)) = DC.homologyπ 0 ψC := by
      rw [hcoeff]
      exact congrArg (fun f => f.hom ψCU)
        (HomologicalComplex.homologyπ_naturality (singularCochainULiftIso ℂ T).1.hom 0)
    rw [heC]
    dsimp only [DC]
    rw [TauCeti.singularCohomologyZeroEval_homologyπ]
    have hcompC : DC.iCycles 0 ψC =
        ((singularCochainULiftIso ℂ T).1.hom.f 0).hom (DCU.iCycles 0 ψCU) := by
      exact congrArg (fun f => f.hom ψCU)
        (HomologicalComplex.cyclesMap_i (singularCochainULiftIso ℂ T).1.hom 0)
    rw [hcompC, (singularCochainULiftIso ℂ T).2 0 (DCU.iCycles 0 ψCU) _]
    have hcompR : DCU.iCycles 0 ψCU = (G.1.1.f 0).hom (DQU.iCycles 0 φQU) := by
      have h1 : DCU.iCycles 0 ψCU =
          ((R.mapHomologicalComplex (ComplexShape.up ℕ)).obj DCU).iCycles 0 ψRU :=
        congrArg (fun f => f.hom ψRU)
          (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles (DCU.sc 0) R)
      exact h1.trans (congrArg (fun f => f.hom φQU) (HomologicalComplex.cyclesMap_i G.1.1 0))
    rw [hcompR, G.2.1 0 (DQU.iCycles 0 φQU) _, hvalQ, map_one]
  have hType : unit ℂ ∈ hodgeComponentULift (E := E) Y 0 0 := by
    let u := TopCat.singularCohomologyZeroOne (k := ℂ) T
    refine ⟨u, ?_, rfl⟩
    rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
    obtain ⟨c, hc⟩ := (integrationComparison_bijective_degrees (E := E) Y 0).surjective u
    obtain ⟨φ, rfl⟩ := TauCeti.complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) 0 c
    exact ⟨_, TauCeti.complexDeRhamCohomology.mk_mem_hodgePiece
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y)
      (TauCeti.SmoothForm.isOfType_zero_zero φ.val _), hc⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  refine ⟨hCoefficient, hType, ?_⟩
  intro hZero
  let e := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
    (singularCochainULiftIso ℂ T).1
  have hOne := e.symm.toLinearEquiv.injective (hZero.trans e.inv.hom.map_zero.symm)
  have hEval := congrArg (TauCeti.singularCohomologyZeroEval (k := ℂ) (X := T) x) hOne
  exact one_ne_zero
    ((TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ) (X := T) x).symm.trans
      (hEval.trans (TauCeti.singularCohomologyZeroEval (k := ℂ) (X := T) x).map_zero))

end HodgeAtoms
