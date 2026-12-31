module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The sections over an open of the native Zariski lift of a module are its sections over that
open, compatibly with scalars and restriction. -/
theorem exists_nativeZariskiModuleLift_sections (Z : Scheme.{u}) (E : Z.Modules) :
    ∃ σ : ∀ O : Z.Opens,
        Γ(E, O) ≃+ ((nativeZariskiModuleLift Z).obj E).val.obj (op (AsSmall.up.obj O)),
      (∀ (O : Z.Opens) (r : Γ(Z, O)) (x : Γ(E, O)),
        σ O (r • x) =
          @HSMul.hSMul
            ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Z).1).obj.obj
              (op (AsSmall.up.obj O)))
            (((nativeZariskiModuleLift Z).obj E).val.obj (op (AsSmall.up.obj O)))
            (((nativeZariskiModuleLift Z).obj E).val.obj (op (AsSmall.up.obj O))) _
            (ULift.up r) (σ O x)) ∧
      (∀ {O' O : Z.Opens} (h : O' ≤ O) (x : Γ(E, O)),
        σ O' (E.val.map (homOfLE h).op x) =
          ((nativeZariskiModuleLift Z).obj E).val.map (AsSmall.up.map (homOfLE h)).op (σ O x)) := by
  have hsheaf := nativeZariskiPresheafLift_isSheaf Z E
  rw [nativeZariskiModuleLift_obj]
  let P := (nativeZariskiPresheafLift Z).obj E
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Z).1).obj)
  let η := adj.unit.app P
  have hiso : IsIso ((PresheafOfModules.toPresheaf _).map η) := by
    have := CategoryTheory.isIso_toSheafify
      (AsSmall.equiv.{u, u, u + 1}.inverse.inducedTopology (Opens.grothendieckTopology Z)) hsheaf
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact this
  have hbij : ∀ U, Function.Bijective (η.app U) := fun U =>
    ConcreteCategory.bijective_of_isIso (((PresheafOfModules.toPresheaf _).map η).app U)
  let f : ∀ O : Z.Opens, Γ(E, O) →+
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf
        (zariskiLiftedCommRingSheaf.{u, u + 1} Z).1).obj)).obj P).val.obj
          (op (AsSmall.up.obj O)) := fun O =>
    AddMonoidHom.mk' (fun x => η.app (op (AsSmall.up.obj O)) (ULift.up x)) (fun x y =>
      (η.app (op (AsSmall.up.obj O))).hom.map_add (ULift.up x) (ULift.up y))
  have hf : ∀ O, Function.Bijective (f O) := fun O =>
    (hbij (op (AsSmall.up.obj O))).comp
      (show Function.Bijective (ULift.up : Γ(E, O) → ULift.{u + 1} Γ(E, O)) from
        Equiv.ulift.symm.bijective)
  refine ⟨fun O => AddEquiv.ofBijective (f O) (hf O), ?_, ?_⟩
  · intro O r x
    exact (η.app (op (AsSmall.up.obj O))).hom.map_smul (ULift.up r) (ULift.up x)
  · intro O' O h x
    exact PresheafOfModules.naturality_apply η (AsSmall.up.map (homOfLE h)).op (ULift.up x)

end HodgeAtoms.SchemeEtaleZariski
