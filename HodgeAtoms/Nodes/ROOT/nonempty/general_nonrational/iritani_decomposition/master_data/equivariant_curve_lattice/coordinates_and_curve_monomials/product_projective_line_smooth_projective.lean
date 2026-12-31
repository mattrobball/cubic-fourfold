module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_public.isProjective_pullback_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_base_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

/-- For every smooth connected projective complex variety `X`, the product `X ×_{Spec ℂ} ℙ¹_ℂ`
is integral, smooth, and projective over `Spec ℂ`. -/
@[blueprint "product_projective_line_smooth_projective"]
theorem productProjectiveLineSmoothProjective (X : SmoothProjectiveComplexVariety) :
    let S := Spec (CommRingCat.of ℂ)
    let XP1 : Over S := Over.mk X.structureMap ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    AlgebraicGeometry.IsIntegral XP1.left ∧ Smooth XP1.hom ∧ IsProjective XP1.hom :=
  let S := Spec (CommRingCat.of ℂ)
  let XP1 : Over S := Over.mk X.structureMap ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  by
  let g : _root_.ProjectiveSpace (Fin 2) S ⟶ S := ProjectiveSpace.toBase (Fin 2) S
  have hleft : XP1.left = pullback X.structureMap g := by
    simp [XP1, g, Over.mk_hom, Over.tensorObj_left]
  have hhom : XP1.hom = pullback.snd X.structureMap g ≫ g := by
    have hfst : XP1.hom = pullback.fst X.structureMap g ≫ X.structureMap := by
      simp [XP1, g, Over.mk_hom, Over.tensorObj_hom]
    exact hfst.trans pullback.condition
  have hInt : AlgebraicGeometry.IsIntegral XP1.left := by
    rw [hleft]
    have : GeometricallyIrreducible X.structureMap :=
      Stacks.AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed ℂ X.scheme X.structureMap
    have : GeometricallyReduced X.structureMap :=
      Stacks.AlgebraicGeometry.geometricallyReduced_of_smooth X.structureMap
    have : GeometricallyIntegral X.structureMap :=
      GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible X.structureMap
    have : AlgebraicGeometry.IsIntegral (_root_.ProjectiveSpace (Fin 2) S) :=
      TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    have : IsLocallyNoetherian S := inferInstance
    have : LocallyOfFiniteType g := inferInstance
    have : IsLocallyNoetherian (_root_.ProjectiveSpace (Fin 2) S) :=
      LocallyOfFiniteType.isLocallyNoetherian g
    infer_instance
  have hSm : Smooth XP1.hom := by
    rw [hhom]
    have : Smooth (pullback.snd X.structureMap g) :=
      MorphismProperty.of_isPullback (P := @Smooth)
        (IsPullback.of_hasPullback X.structureMap g) X.smooth
    have : Smooth g := by
      have : SmoothOfRelativeDimension 1 (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 S ↘ S) :=
        Stacks.AlgebraicGeometry.projectiveSpaceOver.smoothOfRelativeDimension 1 S
      have heq : g = Stacks.AlgebraicGeometry.projectiveSpaceOver 1 S ↘ S := rfl
      rw [heq]
      exact SmoothOfRelativeDimension.smooth 1 (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 S ↘ S)
    exact smooth_comp (pullback.snd X.structureMap g) g
  have hProj : IsProjective XP1.hom := by
    rw [hhom]
    have hg : IsProjective g :=
      ⟨⟨{
        ambientDimension := 1
        immersion := 𝟙 (_root_.ProjectiveSpace (Fin 2) S)
        isClosedImmersion := inferInstance
        immersion_toBase := Category.id_comp _
      }⟩⟩
    have hsnd : IsProjective (pullback.snd X.structureMap g) :=
      isProjective_pullback_snd g X.projective
    obtain ⟨Q⟩ := hsnd.nonempty_presentation
    have hbase : IsProjective
        (ProjectiveSpace.toBase (Fin (Q.ambientDimension + 1)) (_root_.ProjectiveSpace (Fin 2) S) ≫ g) :=
      projectiveSpace_base_projective g hg Q.ambientDimension
    have hci : IsProjective
        (Q.immersion ≫
          (ProjectiveSpace.toBase (Fin (Q.ambientDimension + 1)) (_root_.ProjectiveSpace (Fin 2) S) ≫ g)) :=
      projective_closedImmersion_comp Q.immersion _
        Q.isClosedImmersion hbase
    have heq : Q.immersion ≫
        (ProjectiveSpace.toBase (Fin (Q.ambientDimension + 1)) (_root_.ProjectiveSpace (Fin 2) S) ≫ g) =
        pullback.snd X.structureMap g ≫ g := by
      rw [← Category.assoc, Q.immersion_toBase]
    rw [← heq]
    exact hci
  exact ⟨hInt, hSm, hProj⟩

end HodgeAtoms
