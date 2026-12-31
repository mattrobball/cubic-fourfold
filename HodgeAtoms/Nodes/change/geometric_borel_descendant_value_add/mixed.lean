module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.coefficient_eq_of_mixed_unique
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Only classes represented over the chosen numerical degree need a comparison
of their mixed obstruction theories. -/
theorem geometricBorelDescendantValue_add_of_mixed_virtualClass_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v w : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (p q : Polynomial ℂ),
      (∀ (s : ℕ)
        (c : representedStableMapNumericalFiber Y d),
        let β := c.val.2
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
        let M := X.toStackOver
        let q := stackActionQuotientForget T X.stack X.action
        let D := absoluteEdidinGrahamMixedSpaces q
        let j := M.chowDimension + 1
        let ap := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
        let hM := (X.comparisons j).mixedDM ap
        ∀ (Z : Over ap.pair.quotient.left)
          (cover : ap.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map ap.pair.quotient.hom).obj Z)
          (_ : letI := ap.pair.torsorObject.act
            IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := ap.pair.torsorObject.E))
              (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
              ap.pair.torsorObject.π Z cover)
          (smooth : SmoothAlgebraicStackOfDimension (ap.mixed D.baseAction) (s : ℤ))
          (f₁ f₂ : StackOver.Hom (ap.mixed q) (ap.mixed D.baseAction))
          (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth.1)
          (E₂ : RelativePerfectObstructionTheory f₂.left hM.1 smooth.1)
          (r₁₁ r₀₁ r₁₂ r₀₂ : ℕ)
          (H₁ : BehrendFantechiConeWitness hM smooth f₁ E₁ r₁₁ r₀₁)
          (H₂ : BehrendFantechiConeWitness hM smooth f₂ E₂ r₁₂ r₀₂)
          (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
            (ap.mixed D.baseAction) smooth f₁ E₁)
          (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
            (ap.mixed D.baseAction) smooth f₂ E₂)
          (hdeg : (s : ℤ) + (r₀₁ : ℤ) - r₁₁ = (s : ℤ) + (r₀₂ : ℤ) - r₁₂),
          behrendFantechiVirtualClass hM smooth f₁ E₁ H₁ =
            rationalChowReindex hdeg.symm (behrendFantechiVirtualClass hM smooth f₂ E₂ H₂)) →
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d w a q →
      (∀ j, j ≠ i → w j = v j) →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (v i + w i)) a (p + q) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v w a i p q hMixed hp hq hw
  have compare (u : Fin n → H) (s : ℕ)
      (A B : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (hA : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (A.reindex (fun _ : PUnit.{1} => c)))
      (hB : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (B.reindex (fun _ : PUnit.{1} => c))) :
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) A
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (u j)) a =
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) B
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (u j)) a := by
    rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex,
      finiteBorelDescendantCoefficient_eq_sum_singleton_reindex]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc := isGeometricStableMapBorelStage_coefficient_eq_of_mixed_virtualClass_unique
      Y n c.val.2 s (A.reindex (fun _ : PUnit.{1} => c)) (B.reindex (fun _ : PUnit.{1} => c))
      (hA c) (hB c) (hMixed s c) d
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (u j)) a
    simpa only [FiniteBorelDescendantStage.reindex_reindex] using hc
  exact geometricBorelDescendantValue_add_of_stage_unique Y n d v w a i p q
    (compare v) (compare w) hp hq hw

end HodgeAtoms
