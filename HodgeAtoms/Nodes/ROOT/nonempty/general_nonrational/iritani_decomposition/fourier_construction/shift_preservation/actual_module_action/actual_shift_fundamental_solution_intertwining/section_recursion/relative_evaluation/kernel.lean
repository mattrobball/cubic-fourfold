module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.tests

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

set_option cleanup.letToHave false in
/-- The differential kernel of the chosen resolution represents all quasicoherent tests on the pulled-back universal curve. -/
theorem seidelRelativeKernel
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
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules (twoFibreProductStack p q)) 0).obj
      (dmModulePullbackObj (SDM Y.scheme) T.hU T.F Ω)
    let L := dmStackDerivedPullback π T.hM T.hU
    let c := (RelativeDmCotangentDescent T.hM T.hU T.hB T.hC p ρ π q
      (twoFibreProductComm p q) I I').val
    let d := bigJFixed_target_differential Y.structureMap
      T.aS T.hU T.hC (TauCeti.Stack.twoFiberProduct.snd p q) T.hρ T.a' T.h T.F T.eF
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
  intro π ρ I I' Ω A L c d
  obtain ⟨hFull, _, _, _, _, data⟩ := T.valid
  have data := (stableMapObstructionComplexWith_iff Y.structureMap p q π ρ
    (twoFibreProductComm p q) T.hM T.hU T.hB T.hC T.hρ T.h T.F T.eF T.system T.hc
    (fun condition => condition T.a T.a' T.aS) _).mp data
  obtain ⟨hDesc, _, _, hbc, hproj, hPres, eE, heE⟩ := data
  have : IsIso c := hbc
  let D := (T.system.descent π T.hU T.hM T.hc).data
  have hdual := ((cotangentMorphismDescentOnSquare_iff Y.structureMap p q π ρ
    (twoFibreProductComm p q) T.hM T.hU T.hB T.hC (SDM Y.scheme) (SDM (Spec (.of ℂ))) T.hρ T.h T.F T.eF T.system T.hc).mp hDesc).1
  refine ⟨hPres, hbc, ?_⟩
  exact stableMapTraceKernel_tests Y n β p q T.hM T.hU
    (SDM Y.scheme) (SDM (Spec (.of ℂ))) T.h T.F hFull T.hc T.system
    ((DerivedCategory.singleFunctor (Modules (twoFibreProductStack p q)) (-1)).obj D.line)
    (@NodalTraceData.trace _ _ π T.hU T.hM T.tr D) hdual
    (I'.cotangentObject T.hU T.hC) (I.cotangentObject T.hM T.hB)
    d c (relativeDmCotangent_isLE I T.hM T.hB)
    (relativeDmCotangent_cohomology_isQuasicoherent I T.hM T.hB) hproj
    (DerivedCategory.Q.obj T.pot.resolution) eE _ heE


end HodgeAtoms
