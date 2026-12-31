module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone

public section
open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A map of tautological curves, in particular a stabilization contraction,
induces a map of their marked presentations compatible with restriction. -/
theorem markedCotangent_contraction_lift
    {Y Z : SmoothProjectiveComplexVariety} {n m : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Z.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    {hN : IsDeligneMumford (stableMapDMRealization Z m γ).X}
    (q : StableMapMarkedCotangentPresentation Y n β hM)
    (p : StableMapMarkedCotangentPresentation Z m γ hN)
    (r : (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Z m γ).1) :
    let a := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    ∃ R : q.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor,
      Nonempty ((q.iU ≫ a.whiskerLeft q.eU) ≫ a.whiskerLeft (liftStrongTrans.{1} R) ≅
        r ≫ (p.iU ≫ a.whiskerLeft p.eU)) := by
  intro a
  have h : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((p.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨T⟩) := by
    intro T
    haveI := p.U.isGroupoid T.unop
    refine ⟨fun {X Y} f => ?_⟩
    haveI : IsIso f.down := IsGroupoid.all_isIso f.down
    refine ⟨⟨ULift.up (inv f.down), ?_, ?_⟩⟩
    · apply ULift.ext
      exact IsIso.hom_inv_id f.down
    · apply ULift.ext
      exact IsIso.inv_hom_id f.down
  obtain ⟨R,⟨e⟩,-⟩ := exists_strongTrans_of_sliceInclusion_equiv h q.isSliceInclusion_iU
    q.eU q.eU_isEquivalence (p.iU ≫ a.whiskerLeft p.eU) r
  obtain ⟨c⟩ := nonempty_whiskerLeft_iso a (liftUnliftStrongTransIso R)
  obtain ⟨b⟩ := nonempty_whiskerLeft_comp_iso a q.eU R
  exact ⟨unliftStrongTrans.{1} R, ⟨whiskerLeftIso (q.iU ≫ a.whiskerLeft q.eU) c.symm ≪≫
    associator _ _ _ ≪≫ whiskerLeftIso q.iU b.symm ≪≫ e⟩⟩

end HodgeAtoms.Stack
