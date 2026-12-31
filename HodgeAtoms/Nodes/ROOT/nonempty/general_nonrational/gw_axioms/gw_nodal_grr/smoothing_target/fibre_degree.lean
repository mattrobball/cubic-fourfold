module

public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.component_sum

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Stack

set_option profiler true in
/-- A change of target pushes forward the integral fibre degree, even if it contracts components. -/
theorem markedMapFibreDegree_postcomp_hom
    {A B : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ))
    (fB : B ⟶ Spec (.of ℂ))
    (φ : A ⟶ B) (hφ : φ ≫ fB = fA)
    (θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶ pullback fB (𝟙 (Spec (.of ℂ))))
    (hθ : θ ≫ pullback.snd fB (𝟙 (Spec (.of ℂ))) =
      pullback.snd fA (𝟙 (Spec (.of ℂ))))
    (hθfst : θ ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
      pullback.fst fA (𝟙 (Spec (.of ℂ))) ≫ φ)
    (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) :
    markedMapFibreDegree B fB n
        (⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
          η.of.property⟩⟩ : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n) =
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk φ hφ : Over.mk fA ⟶ Over.mk fB))
        (markedMapFibreDegree A fA n η) := by
  let ξ : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨⟨η.of.obj.curve, η.of.obj.map ≫ θ, by rw [Category.assoc, hθ, η.of.obj.w]⟩,
      η.of.property⟩⟩
  let I := Stack.markedMapFibreNodalAndNormalizationComponents ℂ fA n η
  let hN := I.2.2.2.2.2.2.1 I.2.2.2.2.1 I.2.2.2.2.2.1
  refine pushforward_componentSum_of_comp (Over.homMk φ hφ : Over.mk fA ⟶ Over.mk fB)
    (hN := ?hN) (hW := ?hW)
    (markedMapFibreDegree_eq_finsum_fundamental_choose A fA n η)
    (markedMapFibreDegree_eq_finsum_fundamental_choose B fB n ξ) ?_
  case hN => exact hN
  case hW => exact I.2.2.2.2.2.2.2 I.2.2.2.2.1 I.2.2.2.2.2.1 hN
  apply Over.OverMorphism.ext
  change (η.of.obj.map ≫ θ) ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
    (η.of.obj.map ≫ pullback.fst fA (𝟙 (Spec (.of ℂ)))) ≫ φ
  rw [Category.assoc, hθfst, Category.assoc]

end HodgeAtoms
