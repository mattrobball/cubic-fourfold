module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.RingUniverseLift
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleCartesianQcohUniverse
import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicQuasicoherent
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentCartesian
import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectFibresAffineConverse
import StacksFrontier.AlgebraicGeometry.DerivedCoherent.ExactFunctor
import StacksFrontier.RingTheory.Dualizing.Complexes.Uniqueness
import StacksFrontier.Deformation.RingThickening.CotangentObstructionBaseChange
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_of_cartesian_affine_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.flasque_ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_change_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- On a scheme, passage from the native Zariski derived category to the small étale site preserves quasi-coherent cohomology in degrees minus one and zero, up to isomorphism. -/
theorem nodalLiftAmplitude (T : Scheme.{u})
    (E : DerivedCategory T.Modules) (K : DerivedCategory (Mod[schemeStack T]))
    (e : K ≅ (J[T]).obj E)
    (h : (∀ i : ℤ, ((DerivedCategory.homologyFunctor T.Modules i).obj E).IsQuasicoherent) ∧
      E.IsGE (-1) ∧ E.IsLE 0) :
    (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[schemeStack T]))
      ((DerivedCategory.homologyFunctor (Mod[schemeStack T]) i).obj K)) ∧
    K.IsGE (-1) ∧ K.IsLE 0 := by
  classical
  rcases h with ⟨hE_qc, hE_ge, hE_le⟩
  have hNativeQc : ∀ (M : T.Modules), M.IsQuasicoherent →
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
        ((nativeZariskiModuleLift T).obj M) := by
    intro M hM
    let eOpens : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let R0comm : (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ CommRingCat.{u} := eOpens.inverse.op ⋙ T.sheaf.obj
    let R0 : (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ RingCat.{u} :=
      R0comm ⋙ forget₂ CommRingCat RingCat.{u}
    let Mre : PresheafOfModules.{u, u + 1, u + 1, u} R0 :=
      (PresheafOfModules.pushforward (F := eOpens.inverse) (R := T.ringCatSheaf.obj)
        (S := R0) (φ := 𝟙 R0)).obj M.val
    let Msec : PresheafOfModules.{u + 1, u + 1, u + 1, u} R0 :=
      Stacks.PresheafOfModules.uliftSections.{u + 1, u, u + 1, u + 1, u} Mre
    let Nlift := (Stacks.Modules.presheafRingULiftUp.{u + 1, u + 1, u, u + 1, u + 1} R0comm).obj Msec
    have hEqV : Nlift = ((nativeZariskiSheafLift T).obj M).val := rfl
    have hcart : ∀ W W' : T.Opens, IsAffineOpen W → IsAffineOpen W' → ∀ hle : W' ≤ W,
        IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
          (R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1.obj)
          ((nativeZariskiSheafLift T).obj M).val
          ((AsSmall.equiv.functor.map (homOfLE hle)).op)) := by
      intro W W' hW hW' hle
      let f0 : (AsSmall.{u + 1} T.Opens)ᵒᵖ := Opposite.op (eOpens.functor.obj W)
      let g0 : (AsSmall.{u + 1} T.Opens)ᵒᵖ := Opposite.op (eOpens.functor.obj W')
      let hfg : f0 ⟶ g0 := ((eOpens.functor.map (homOfLE hle)).op)
      have hMiso : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u, u, u, 0}
          M.val (homOfLE hle).op) :=
        @Stacks.AlgebraicGeometry.CartesianQuasicoherent.isIso_restrictionBaseChange_of_isQuasicoherent
          T M hM W' W hW' hW hle
      have hMre : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u, 0}
          Mre hfg) := by
        change IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u, u, u, 0}
          M.val (homOfLE hle).op)
        exact hMiso
      have hMsec : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u, u + 1}
          Msec hfg) :=
        Stacks.PresheafOfModules.isIso_restrictionBaseChange_uliftSections.{u + 1, u + 1, u + 1, u, 0}
          (R := R0comm) Mre hfg hMre
      have hbij := (Stacks.PresheafOfModules.bijective_restrictionBaseChange_presheafRingULiftUp_iff.{u + 1, u + 1, u, u + 1, 0}
          R0comm Msec hfg).mpr (ConcreteCategory.bijective_of_isIso _)
      have hIsoN : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
          Nlift hfg) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hbij
      exact hEqV ▸ hIsoN
    have hSheaf : SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
        ((nativeZariskiSheafLift T).obj M) :=
      zariskiLiftedQcOfCartesianAffineOpens T ((nativeZariskiSheafLift T).obj M) hcart
    have hiso : (nativeZariskiSheafLift T).obj M ≅ (nativeZariskiModuleLift T).obj M :=
      ((HodgeAtoms.Flasque.nativeZariskiModuleLiftIsoSheafLift T).app M).symm
    exact ObjectProperty.prop_of_iso
      (P := SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
      hiso hSheaf
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let Ering := structureSheafCommRing (schemeStack T).toSchPseudofunctor
  let A := (nativeZariskiDerivedLift T).obj E
  let B := (CategoryTheory.Sheaf.ringedToposTotalLeftPullback Z Ering
    (etaleZariskiRingedToposMorphism T)).obj A
  let F := nativeZariskiModuleLift T
  have hEx := nativeZariskiModuleLift_exact T
  have : F.Additive := hEx.1
  have : PreservesFiniteLimits F := hEx.2.1
  have : PreservesFiniteColimits F := hEx.2.2
  have hA_qc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf Z)) i).obj A) := by
    intro i
    have hIso : (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf Z)) i).obj A ≅
        F.obj ((DerivedCategory.homologyFunctor (Scheme.Modules T) i).obj E) := by
      change (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf Z)) i).obj
        (F.mapDerivedCategory.obj E) ≅ _
      exact (Functor.mapDerivedCategoryCompHomologyFunctorIso F i).app E
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf Z)).prop_of_iso hIso.symm
      (hNativeQc _ (hE_qc i))
  have hA_le : A.IsLE 0 := by
    change (F.mapDerivedCategory.obj E).IsLE 0
    exact Stacks.mapDerivedCategory_isLE F E 0 hE_le
  have hA_ge : A.IsGE (-1) := by
    change (F.mapDerivedCategory.obj E).IsGE (-1)
    have : E.IsGE (-1) := hE_ge
    exact Stacks.Dualizing.mapDerivedCategory_isGE F E (-1)
  have hB_qc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Ering)
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf Ering)) i).obj B) :=
    fun i => schemeEtaleZariskiQcChangeTopology T A hA_qc i
  have hB_ge : B.IsGE (-1) := by
    let _ : HasDerivedCategory (SheafOfModules.{u + 1}
        (zariskiLiftedStructureSheaf.{u, u + 1} T)) := HasDerivedCategory.standard _
    let _ : HasDerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf (schemeStack T).toSchPseudofunctor)) := HasDerivedCategory.standard _
    rcases schemeEtaleZariskiDerivedCoefficientTransport T with
      ⟨eZ, eE, hZQ, hEQ, _, _, ⟨hComp⟩⟩
    let rZ := SheafOfModules.restrictScalars.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom
    let rE := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison (schemeStack T)).hom
    have : PreservesFiniteLimits rZ :=
      (sheafRestrictEquivalence (zariskiLiftedCommRingSheaf.{u, u + 1} T).2).2.1
    have : PreservesFiniteColimits rZ :=
      (sheafRestrictEquivalence (zariskiLiftedCommRingSheaf.{u, u + 1} T).2).2.2
    let eqvZ := sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} T).2
    have : eqvZ.functor.Additive := inferInstanceAs (rZ.Additive)
    have : PreservesFiniteLimits eqvZ.functor := inferInstanceAs (PreservesFiniteLimits rZ)
    have : PreservesFiniteColimits eqvZ.functor := inferInstanceAs (PreservesFiniteColimits rZ)
    have : eqvZ.functor.Faithful := inferInstance
    have : PreservesFiniteLimits rE :=
      (sheafRestrictEquivalence (structureSheafComparison (schemeStack T))).2.1
    have : PreservesFiniteColimits rE :=
      (sheafRestrictEquivalence (structureSheafComparison (schemeStack T))).2.2
    have hObjZ : ∀ M : DerivedCategory (SheafOfModules.{u + 1}
        (zariskiLiftedStructureSheaf.{u, u + 1} T)),
        eZ.functor.obj M ≅ rZ.mapDerivedCategory.obj M := by
      intro M
      let M0 := DerivedCategory.Q.objPreimage M
      let eM : DerivedCategory.Q.obj M0 ≅ M := DerivedCategory.Q.objObjPreimageIso M
      exact (eZ.functor.mapIso eM.symm) ≪≫ (hZQ.some.app M0) ≪≫
        (rZ.mapDerivedCategoryFactors.app M0).symm ≪≫ rZ.mapDerivedCategory.mapIso eM
    have hObjE : ∀ M : DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf (schemeStack T).toSchPseudofunctor)),
        eE.functor.obj M ≅ rE.mapDerivedCategory.obj M := by
      intro M
      let M0 := DerivedCategory.Q.objPreimage M
      let eM : DerivedCategory.Q.obj M0 ≅ M := DerivedCategory.Q.objObjPreimageIso M
      exact (eE.functor.mapIso eM.symm) ≪≫ (hEQ.some.app M0) ≪≫
        (rE.mapDerivedCategoryFactors.app M0).symm ≪≫ rE.mapDerivedCategory.mapIso eM
    let A0 := eZ.inverse.obj A
    have hEA_ge : (eZ.functor.obj A0).IsGE (-1) := by
      have : ((𝟭 _).obj A).IsGE (-1) := by
        change A.IsGE (-1); exact hA_ge
      exact DerivedCategory.TStructure.t.isGE_of_iso (eZ.counitIso.app A).symm (-1)
    have hA0_ge : A0.IsGE (-1) := by
      have : (eZ.functor.obj A0).IsGE (-1) := hEA_ge
      have h1 : (rZ.mapDerivedCategory.obj A0).IsGE (-1) :=
        DerivedCategory.TStructure.t.isGE_of_iso (hObjZ A0) (-1)
      exact (Stacks.AlgebraicGeometry.isGE_mapDerivedCategory_iff eqvZ.functor A0 (-1)).mp h1
    have : PreservesFiniteLimits (etaleZariskiModuleAdjunction T).1 :=
      etaleZariskiExactPullback T
    have : PreservesColimitsOfSize.{0, 0} (etaleZariskiModuleAdjunction T).1 :=
      (etaleZariskiModuleAdjunction T).2.2.leftAdjoint_preservesColimits
    have : PreservesFiniteColimits (etaleZariskiModuleAdjunction T).1 := inferInstance
    have : (etaleZariskiModuleAdjunction T).1.Additive :=
      preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
    have hLA0_ge : ((etaleZariskiDerivedAdjunction T).1.obj A0).IsGE (-1) := by
      rw [etaleZariskiDerivedAdjunction_fst T]
      have : A0.IsGE (-1) := hA0_ge
      exact Stacks.Dualizing.mapDerivedCategory_isGE (etaleZariskiModuleAdjunction T).1 A0 (-1)
    have hLEA1_ge : (eE.functor.obj ((etaleZariskiDerivedAdjunction T).1.obj A0)).IsGE (-1) := by
      let M := (etaleZariskiDerivedAdjunction T).1.obj A0
      have : M.IsGE (-1) := hLA0_ge
      have : (rE.mapDerivedCategory.obj M).IsGE (-1) :=
        Stacks.Dualizing.mapDerivedCategory_isGE rE M (-1)
      exact DerivedCategory.TStructure.t.isGE_of_iso (hObjE M).symm (-1)
    let iso : eE.functor.obj ((etaleZariskiDerivedAdjunction T).1.obj A0) ≅ B :=
      (hComp.app A0) ≪≫ (CategoryTheory.Sheaf.ringedToposTotalLeftPullback Z Ering
        (etaleZariskiRingedToposMorphism T)).mapIso (eZ.counitIso.app A)
    have : (eE.functor.obj ((etaleZariskiDerivedAdjunction T).1.obj A0)).IsGE (-1) := hLEA1_ge
    exact DerivedCategory.TStructure.t.isGE_of_iso iso (-1)
  have hB_le : B.IsLE 0 :=
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures Z Ering
      (etaleZariskiRingedToposMorphism T)).2.1 0 A hA_le
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hIso := (DerivedCategory.homologyFunctor (Mod[schemeStack T]) i).mapIso e
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[schemeStack T]))).prop_of_iso
      hIso.symm (hB_qc i)
  · have : ((J[T]).obj E).IsGE (-1) := hB_ge
    exact DerivedCategory.TStructure.t.isGE_of_iso e.symm (-1)
  · have : ((J[T]).obj E).IsLE 0 := hB_le
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm 0

end HodgeAtoms
