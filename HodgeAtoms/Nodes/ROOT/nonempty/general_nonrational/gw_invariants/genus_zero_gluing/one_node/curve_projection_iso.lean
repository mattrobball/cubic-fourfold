module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_proj
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- The comparison over the tautological curve intertwines the lifted projections
to the stable map stack. -/
theorem curveModelLiftedProjectionIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (P : StableMapMarkedCotangentPresentation Y n β hM) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let U₀ := (tautologicalCurve Y n β).1
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    ∀ (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
      (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1})
      (iM' : M₀ ⟶ abs.comp (sliceExtension M₀)),
      IsSliceInclusion.{1, 0, 0, 1} M₀ iM' → HEq iM iM' →
      IsSliceInclusion.{1, 0, 1, 1} U₀ iU →
      (∃ α : ∀ a,
          (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app a ≅
          ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app a,
        ∀ {a b} (f : a ⟶ b),
          U₀.map f ◁ (α b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
            ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
              (α a).hom ▷ (abs.comp (M.toSchPseudofunctor.comp catULift.{1})).map f) →
      Nonempty (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q) ≅
        P.eU ≫ liftStrongTrans.{1} P.π) := by
  have := degreeStableMapProperty_isClosed Y n β
  intro S abs M₀ U₀ M U iM iU eAbs iM' hiM' heqM hiU h
  obtain ⟨π',hπ',a₂,ha₂⟩ := exists_lifted_projection_components P
  have aux {G : SchPseudofunctor.{0}} (eqG : G = sliceExtension M₀)
      (j : M₀ ⟶ abs.comp G)
      (d : sliceExtension U₀ ⟶ G.comp catULift.{1})
      (π : P.U.toSchPseudofunctor ⟶ G)
      (hj : HEq j iM') (hπ : HEq π' π)
      (h₁ : ∃ α : ∀ a, (iU ≫ abs.whiskerLeft d).app a ≅
          ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} j).app a,
        ∀ {a b} (f : a ⟶ b),
          U₀.map f ◁ (α b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} j).naturality f).hom =
            ((iU ≫ abs.whiskerLeft d).naturality f).hom ≫
              (α a).hom ▷ (abs.comp (G.comp catULift.{1})).map f) :
      Nonempty (d ≅ P.eU ≫ liftStrongTrans.{1} π) := by
    subst eqG
    have ej := eq_of_heq hj
    clear hj
    subst j
    have ep := eq_of_heq hπ
    clear hπ
    subst π
    have eu := isoOfIsSliceInclusion hiM' P.isSliceInclusion_iM
    obtain ⟨a₁,ha₁⟩ := h₁
    refine ⟨@sliceExtension_projection_iso_public
      S M₀ (sliceExtension M₀) U₀ (tautologicalCurve Y n β).2 d
      (P.eU ≫ liftStrongTrans.{1} π') iM' P.iM iU P.iU eu hiU P.isSliceInclusion_iU
      a₁ ?_ a₂ ?_⟩
    · with_reducible_and_instances exact @ha₁
    · with_reducible_and_instances exact @ha₂
  exact aux (G := M.toSchPseudofunctor) (degreeForgetfulMorphism_realization Y n β)
    iM (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q)) P.π
    heqM hπ' h

end HodgeAtoms.Stack
