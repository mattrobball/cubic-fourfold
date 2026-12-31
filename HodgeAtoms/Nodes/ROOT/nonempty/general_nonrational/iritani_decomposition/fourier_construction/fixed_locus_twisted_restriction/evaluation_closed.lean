module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_equiv.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- In degree zero with three marks the map from any fixed component to
the target is a closed immersion, before taking the coarse space. -/
theorem bigJFixed_evaluation_closed (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (i : Fin 3) {L : StackOver S}
    (p : StackOver.Hom L (stableMapEquivariantChowStack Y T hT 3 0 ρ).toStackOver)
    {c : ConnectedComponents (StackPoints L.X)}
    (D : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT 3 0 ρ) p c) :
    Stack.IsClosedImmersion (D.component.left.vcomp
      (p.left.vcomp (stableMapMarkedEvaluationOver Y T hT 3 0 ρ i).left)) := by
  let e := stableMapMarkedEvaluationOver Y T hT 3 0 ρ i
  have he : e.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 (bigJFixed_evaluation_equiv Y T hT ρ i)
  obtain ⟨f,hf,_,⟨unitIso⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let a := D.component.left
  let b := p.left
  refine (isClosedImmersion_iff_isRepresentableWith _).mpr
    (isRepresentableWith_of_postcomp_fiberwiseEquiv _ f.left hf ?_)
  have cell := (Pseudofunctor.StrongTrans.associator a b e.left).symm
  have hc := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell f.left ≪≫
    Pseudofunctor.StrongTrans.associator (a.vcomp b) e.left f.left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (a.vcomp b) unitIso ≪≫
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a.vcomp b)
  exact isRepresentableWith_of_iso hc.symm (isRepresentableWith_of_iso D.overEvaluation
    ((isClosedImmersion_iff_isRepresentableWith _).mp D.closed))

end HodgeAtoms
