module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport

import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.UnitQuasicoherent
import StacksFrontier.CategoryTheory.Sites.Modules.LocalizationRingedSites.LocalizedPullbackMateUnit

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

universe u

theorem isIso_unit_app_of_comp
    {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    (adjT : F ⊣ G) (adjE : H ⊣ I) (M : C)
    (hE : IsIso (adjE.unit.app (F.obj M)))
    (h : IsIso ((adjT.comp adjE).unit.app M)) : IsIso (adjT.unit.app M) := by
  rw [Adjunction.comp_unit_app] at h
  have hmap : IsIso (G.map (adjE.unit.app (F.obj M))) := Functor.map_isIso _ _
  exact IsIso.of_isIso_comp_right (adjT.unit.app M) (G.map (adjE.unit.app (F.obj M)))

/-- The right-adjoint comparison used to transport the ordinary change-of-topology unit. -/
theorem etaleZariskiModuleAdjunction_unit_aux_right (X : Scheme.{u}) :
    let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    let E := structureSheafCommRing (schemeStack X).toSchPseudofunctor
    let φ := etaleZariskiRingedToposMorphism X
    let eZ : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ≌
        SheafOfModules.{u + 1} (ringCatSheaf Z) :=
      sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
    let eE : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ≌
        SheafOfModules.{u + 1} (ringCatSheaf E) :=
      sheafRestrictEquiv (structureSheafComparison (schemeStack X))
    Nonempty (eE.inverse ⋙ (etaleZariskiModuleAdjunction X).2.1 ≅
      Sheaf.moduleDirectImage φ ⋙ eZ.inverse) := by
  dsimp only
  refine ⟨?_⟩
  rw [etaleZariskiModuleAdjunction_snd_fst]
  apply auxIsoR X
  intro W a
  have h₁ := congrFun (congrArg (fun f => f.app W) (auxRingNat X)) a
  simp only [NatTrans.comp_app] at h₁
  exact (auxHid X W _).symm.trans h₁

/-- The unit of the ringed-topos change-of-topology adjunction, read on the lifted Zariski
coefficient category. -/
theorem etaleZariskiModuleAdjunction_unit_aux_B (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X))
    (hM : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X) M) :
    IsIso (((sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).toAdjunction.comp
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X))).unit.app M) := by
  have hM' : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).functor.obj M) := by
    exact HodgeAtoms.Stack.isQuasicoherent_restrictScalars_of_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).2 hM
  rw [Adjunction.comp_unit_app]
  have h₁ : IsIso ((sheafRestrictEquiv
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).toAdjunction.unit.app M) := by
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  have h₂ : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).unit.app
      ((sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).functor.obj M)) :=
    etaleZariskiQcUnitIsIso X _ hM'
  letI : IsIso ((sheafRestrictEquiv
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).toAdjunction.unit.app M) := h₁
  letI : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).unit.app
      ((sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).functor.obj M)) := h₂
  infer_instance

/-- After changing the right adjoint along the coefficient comparison, the unit of the
ordinary change-of-topology adjunction is invertible at a quasi-coherent module. -/
theorem etaleZariskiModuleAdjunction_unit_auxA (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X))
    (hM : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X) M) :
    let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    let E := structureSheafCommRing (schemeStack X).toSchPseudofunctor
    let φ := etaleZariskiRingedToposMorphism X
    let eZ : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ≌
        SheafOfModules.{u + 1} (ringCatSheaf Z) :=
      sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
    let eE : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ≌
        SheafOfModules.{u + 1} (ringCatSheaf E) :=
      sheafRestrictEquiv (structureSheafComparison (schemeStack X))
    let adjA := (etaleZariskiModuleAdjunction X).2.2.comp eE.toAdjunction
    ∀ isoR' : eE.inverse ⋙ (etaleZariskiModuleAdjunction X).2.1 ≅
        Sheaf.moduleDirectImage φ ⋙ eZ.inverse,
      IsIso ((adjA.ofNatIsoRight isoR').unit.app M) := by
  dsimp only
  intro isoR'
  exact Stacks.CategoryTheory.Adjunction.isIso_unit_app_of_isIso_unit_app
    (((etaleZariskiModuleAdjunction X).2.2.comp
      (sheafRestrictEquiv (structureSheafComparison (schemeStack X))).toAdjunction).ofNatIsoRight
        isoR')
    ((sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).toAdjunction.comp
      (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism X)))
    M (etaleZariskiModuleAdjunction_unit_aux_B X M hM)

/-- The ordinary change-of-topology unit is invertible at a quasi-coherent module. -/
theorem isIso_etaleZariskiModuleAdjunction_unit_app (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X))
    (hM : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X) M) :
    IsIso ((etaleZariskiModuleAdjunction X).2.2.unit.app M) := by
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let E := structureSheafCommRing (schemeStack X).toSchPseudofunctor
  let φ := etaleZariskiRingedToposMorphism X
  let eZ : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ≌
      SheafOfModules.{u + 1} (ringCatSheaf Z) :=
    sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
  let eE : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ≌
      SheafOfModules.{u + 1} (ringCatSheaf E) :=
    sheafRestrictEquiv (structureSheafComparison (schemeStack X))
  let adjT := (etaleZariskiModuleAdjunction X).2.2
  let adjA := adjT.comp eE.toAdjunction
  have isoR' : eE.inverse ⋙ (etaleZariskiModuleAdjunction X).2.1 ≅
      Sheaf.moduleDirectImage φ ⋙ eZ.inverse :=
    Classical.choice (etaleZariskiModuleAdjunction_unit_aux_right X)
  have hunitA' : IsIso ((adjA.ofNatIsoRight isoR').unit.app M) :=
    etaleZariskiModuleAdjunction_unit_auxA X M hM isoR'
  have hunitA : IsIso (adjA.unit.app M) :=
    (Stacks.CategoryTheory.Adjunction.isIso_unit_app_iff_of_iso_right adjA (adjA.ofNatIsoRight isoR') isoR' M).mpr
      hunitA'
  have hEunit : IsIso (eE.toAdjunction.unit.app
      ((etaleZariskiModuleAdjunction X).1.obj M)) := by
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  exact isIso_unit_app_of_comp
    (F := (etaleZariskiModuleAdjunction X).1)
    (G := (etaleZariskiModuleAdjunction X).2.1)
    (H := eE.functor) (I := eE.inverse)
    adjT eE.toAdjunction M hEunit hunitA

end HodgeAtoms.SchemeEtaleZariski
