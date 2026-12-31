module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_leading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_generation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_surjective
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.blowup_fourier_isomorphism.kirwan_kernel_shift_generation.actual_kirwan_kernel_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

theorem kernelGeneration_surj2
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    ∀ (ρ : BorelCohomologyRing (ComplexPoint (masterBlowup X.over I)) ℂ →ₐ[ℂ]
        BorelCohomologyRing (ComplexPoint X.over) ℂ ×
          BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ ×
            BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
      (hrX : Function.Surjective (Finsupp.mapRange
        (((AlgHom.fst ℂ _ _).comp ρ).toLinearMap)
        ((((AlgHom.fst ℂ _ _).comp ρ).toLinearMap).map_zero) :
        (ℕ →₀ BorelCohomologyRing (ComplexPoint (masterBlowup X.over I)) ℂ) →
          (ℕ →₀ BorelCohomologyRing (ComplexPoint X.over) ℂ)))
      (hrXt : Function.Surjective (Finsupp.mapRange
        (((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap)
        ((((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap).map_zero) :
        (ℕ →₀ BorelCohomologyRing (ComplexPoint (masterBlowup X.over I)) ℂ) →
          (ℕ →₀ BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))),
      Function.Surjective (borelLoopMapLM
        ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap) ∧
      Function.Surjective (borelLoopMapLM
        ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  intro ρ hrX hrXt
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, hx⟩ := borelLoopMap_surjective_of_mapRange
      ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
      (fun q => let ⟨p, hp⟩ := hrXt q; ⟨p, fun n => DFunLike.congr_fun hp n⟩) y
    exact ⟨x, (borelLoopMapLM_apply _ x).trans hx⟩
  · obtain ⟨x, hx⟩ := borelLoopMap_surjective_of_mapRange
      ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
      (fun q => let ⟨p, hp⟩ := hrX q; ⟨p, fun n => DFunLike.congr_fun hp n⟩) y
    exact ⟨x, (borelLoopMapLM_apply _ x).trans hx⟩

end HodgeAtoms
