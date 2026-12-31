module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cast

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- On the slice, the projection of the marked cotangent presentation agrees
naturally on components with the lifted projection to stable maps. -/
theorem exists_lifted_projection_components {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (P : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let abs := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let U₀ := (tautologicalCurve Y n β).1
    let π := (tautologicalCurve Y n β).2
    ∃ π' : P.U.toSchPseudofunctor ⟶ sliceExtension M₀, HEq π' P.π ∧
      ∃ α : ∀ a, (P.iU ≫ abs.whiskerLeft (P.eU ≫ liftStrongTrans.{1} π')).app a ≅
        (π ≫ liftStrongTrans.{1} P.iM).app a,
        ∀ {a b} (f : a ⟶ b),
          U₀.map f ◁ (α b).hom ≫ ((π ≫ liftStrongTrans.{1} P.iM).naturality f).hom =
            ((P.iU ≫ abs.whiskerLeft (P.eU ≫ liftStrongTrans.{1} π')).naturality f).hom ≫
              (α a).hom ▷ (abs.comp ((sliceExtension M₀).comp catULift.{1})).map f := by
  have := degreeStableMapProperty_isClosed Y n β
  let abs := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
  have hz := P.exists_projection_iso
  let π' := hz.choose
  have hπ := hz.choose_spec.1
  have v := hz.choose_spec.2.some
  have w : abs.whiskerLeft (P.eU ≫ liftStrongTrans.{1} π') ≅
      abs.whiskerLeft P.eU ≫ abs.whiskerLeft (liftStrongTrans.{1} π') := Iso.refl _
  refine ⟨π', hπ, ?_⟩
  have z := liftedProjectionComponents (M := sliceExtension ((degreeStableMapProperty Y n β).fullsubcategory))
    (U := (tautologicalCurve Y n β).1) (V := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1})
    (X := P.iU ≫ abs.whiskerLeft (P.eU ≫ liftStrongTrans.{1} π'))
    (j := P.jM) (i := liftStrongTrans.{1} P.iM) (tautologicalCurve Y n β).2
    (whiskerLeftIso P.iU w ≪≫ (α_ _ _ _).symm ≪≫ v) P.exists_jM_iso_liftStrongTrans
  with_reducible_and_instances exact z

end HodgeAtoms.Stack
