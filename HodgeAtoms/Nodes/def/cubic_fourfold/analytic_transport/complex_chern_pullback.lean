module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Fiberwise iso + TauCeti pullback: integral line first Chern pulls back along `f(ℂ)`. -/
theorem analyticTransport_lineFirstChern_pullback
    {Y Z : Over (Spec (CommRingCat.of ℂ))}
    (f : Y ⟶ Z) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left)
    [Smooth Y.hom] [Smooth Z.hom] [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [QuasiCompact Y.hom] [QuasiCompact Z.hom] [IsSeparated Y.hom] [IsSeparated Z.hom] :
    let fL := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L
    let coreZ := generalAnalyticLineBundle Z L
    let coreY := generalAnalyticLineBundle Y fL
    let g : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z) :=
      TopCat.ofHom (Point.continuousMap f)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2).hom
      (TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ)) =
    TauCeti.lineFirstChernClass ℂ coreY.Fiber (Module.finrank_self ℂ) := by
  intro fL coreZ coreY g
  have : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  have : T2Space (ComplexPoint Z) := separated_analytic_points_t2 Z
  have : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  have : SecondCountableTopology (ComplexPoint Z) :=
    generalAnalyticLineBundle_finite_type_second_countable Z
  have hlineZ : TauCeti.lineFirstChernClass ℂ coreZ.Fiber (Module.finrank_self ℂ) =
      TauCeti.firstChernClass ℂ coreZ.Fiber :=
    (TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)).symm
  have hlineY : TauCeti.lineFirstChernClass ℂ coreY.Fiber (Module.finrank_self ℂ) =
      TauCeti.firstChernClass ℂ coreY.Fiber :=
    (TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)).symm
  have hpull_first :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2).hom
        (TauCeti.firstChernClass ℂ coreZ.Fiber) =
      TauCeti.firstChernClass ℂ
        ((Point.continuousMap f : ComplexPoint Y → ComplexPoint Z) *ᵖ coreZ.Fiber) :=
    (TauCeti.firstChernClass_pullback (F := ℂ) (E := coreZ.Fiber)
      (Point.continuousMap f)).symm
  obtain ⟨e_fiber, Φ, hΦ, _, _, _⟩ := analytic_pullback_bundle_iso Y Z f L
  have hiso : TauCeti.firstChernClass ℂ coreY.Fiber =
      TauCeti.firstChernClass ℂ
        ((Point.continuousMap f : ComplexPoint Y → ComplexPoint Z) *ᵖ coreZ.Fiber) := by
    refine TauCeti.firstChernClass_eq_of_fiberwise (φ := e_fiber) ?_
    exact Φ.continuous.congr fun p => hΦ p
  rw [hlineZ, hlineY, hpull_first, hiso.symm]

end HodgeAtoms
