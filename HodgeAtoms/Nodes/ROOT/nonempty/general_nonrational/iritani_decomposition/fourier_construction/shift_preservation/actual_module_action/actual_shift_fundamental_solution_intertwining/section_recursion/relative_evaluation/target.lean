module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.kernel

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_recovery

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.qc_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

set_option backward.isDefEq.respectTransparency false

/-- Changing the universal kernel's domain by an isomorphism preserves its test bijection. -/
theorem seidelTargetTests
    {C D X Z : Type*} [Category* C] [Category* D] [Category* X] [Category* Z]
    (L : C ⥤ D) (G : C ⥤ X) (R : D ⥤ Z) (F : X ⥤ Z)
    (bc : G ⋙ F ≅ L ⋙ R) {A A' : D} {E : C} (j : A ≅ A') (k : A ⟶ L.obj E) (B : X)
    (h : Function.Bijective (fun x : G.obj E ⟶ B =>
      (R.map k ≫ bc.inv.app E) ≫ F.map x)) :
    Function.Bijective (fun x : G.obj E ⟶ B =>
      (R.map (j.inv ≫ k) ≫ bc.inv.app E) ≫ F.map x) := by
  let e := Iso.homCongr (R.mapIso j) (Iso.refl (F.obj B))
  suffices (fun x : G.obj E ⟶ B =>
      (R.map (j.inv ≫ k) ≫ bc.inv.app E) ≫ F.map x) =
      e ∘ (fun x : G.obj E ⟶ B => (R.map k ≫ bc.inv.app E) ≫ F.map x) by
    rw [this]
    exact e.bijective.comp h
  funext x
  simp [e]

set_option cleanup.letToHave false in
/-- The differential kernel of the chosen resolution represents all quasicoherent tests on the pulled-back universal curve. -/
theorem seidelTargetKernel
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (T : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)) :
    let π : StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom (twoFibreProductStack p q) C := TauCeti.Stack.twoFiberProduct.snd p q
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) T.hM T.hB T.a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) T.hU T.hC T.a'
    let K := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap)
      (SDM Y.scheme) (SDM (Spec (.of ℂ))).isAlgebraicStack T.aS
    let A := (dmStackDerivedPullback T.F (SDM Y.scheme) T.hU).obj
      (K.cotangentObject (SDM Y.scheme) (SDM (Spec (.of ℂ))).isAlgebraicStack)
    let L := dmStackDerivedPullback π T.hM T.hU
    let c := (RelativeDmCotangentDescent T.hM T.hU T.hB T.hC p ρ π q
      (twoFibreProductComm p q) I I').val
    let d := (RelativeDmCotangentDescent (SDM Y.scheme) T.hU (SDM (Spec (.of ℂ))).isAlgebraicStack T.hC
      (schemeStackMap Y.structureMap) ρ T.F T.h T.eF K I').val
    ∃ e : T.pot.presentation = I, IsIso c ∧
      ∃ k : A ⟶ L.obj (DerivedCategory.Q.obj T.pot.resolution), k ≫ L.map (T.pot.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject T.hM T.hB) e)) ≫ c = d ∧
        ∀ (W : Over (Spec (.of ℂ))) (g : StackOver.Hom (schemeOverStack W) (stableMapDMRealization Y n β)),
          let X := schemeStack W.left
          let hT := schemeStack_isDeligneMumford W.left
          let D := twoFibreProductStack π g.left
          let hD := dmStackFibreProduct_isDeligneMumford π g.left T.hU T.hM hT
          let r : StackInGroupoids.Hom D (twoFibreProductStack p q) := TauCeti.Stack.twoFiberProduct.fst π g.left
          let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
          let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose T.hM hT hD g.left t).symm ≪≫
            (dmEtaleDerivedTwoMorphism T.hM hD (twoFibreProductComm π g.left)).symm ≪≫
            dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose T.hM T.hU hD π r
          let Lr := dmStackDerivedPullback r T.hU hD
          let Lt := dmStackDerivedPullback t hT hD
          let Lg := dmStackDerivedPullback g.left T.hM hT
          ∀ (J : DifferentialStackModules X), J.IsQuasicoherent → ∀ i : ℤ,
            Function.Bijective (fun x : Lg.obj (DerivedCategory.Q.obj T.pot.resolution) ⟶
                (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J =>
              (Lr.map k ≫ e.inv.app (DerivedCategory.Q.obj T.pot.resolution)) ≫ Lt.map x) := by
  intro π ρ I I' K A L c d
  obtain ⟨a, hc, k, hk, hbij⟩ := seidelRelativeKernel p q T
  obtain ⟨j, hj⟩ := smoothTargetRelativeDifferential_factor Y.structureMap
    (SDM Y.scheme) (SDM (Spec (.of ℂ))) T.aS T.hU T.hC ρ T.hρ T.a' T.h T.F T.eF
  refine ⟨a, hc, j.inv ≫ k, ?_, ?_⟩
  · rw [Category.assoc, hk]
    exact (congrArg (fun t => j.inv ≫ t) hj.symm).trans (Iso.inv_hom_id_assoc j _)
  · intro W g X hT D hD r t e Lr Lt Lg J hJ i
    exact seidelTargetTests L Lg Lr Lt e j k _ (hbij W g J hJ i)

end HodgeAtoms
