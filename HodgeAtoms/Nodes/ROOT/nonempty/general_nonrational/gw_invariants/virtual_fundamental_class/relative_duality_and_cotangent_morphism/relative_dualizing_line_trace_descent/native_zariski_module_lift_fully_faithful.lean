module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The native Zariski module lift is full and faithful. -/
@[blueprint "native_zariski_module_lift_fully_faithful"]
theorem nativeZariskiModuleLift_full_and_faithful (X : Scheme.{u}) :
    (nativeZariskiModuleLift X).Full ∧ (nativeZariskiModuleLift X).Faithful := by
  have hfaith : (nativeZariskiSheafLift X).Faithful := by
    refine ⟨fun {M N f g} h => ?_⟩
    apply SheafOfModules.hom_ext
    ext U m
    have h1 := congrArg SheafOfModules.Hom.val h
    have h2 := congrArg (fun k => k.app ((AsSmall.equiv (C := X.Opens)).functor.op.obj U)) h1
    have h3 := congrArg (fun k => k.hom (ULift.up m)) h2
    exact congrArg ULift.down h3
  have hfull : (nativeZariskiSheafLift X).Full := by
    refine ⟨fun {M N} h => ?_⟩
    let e : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
    let app (U : X.Opensᵒᵖ) : M.val.presheaf.obj U ⟶ N.val.presheaf.obj U :=
      AddCommGrpCat.ofHom
        { toFun := fun m => (h.val.app (e.functor.op.obj U) (ULift.up m)).down
          map_zero' := congrArg ULift.down (map_zero (h.val.app (e.functor.op.obj U)).hom)
          map_add' := fun m m' => congrArg ULift.down
            (map_add (h.val.app (e.functor.op.obj U)).hom (ULift.up m) (ULift.up m')) }
    let k : M.val.presheaf ⟶ N.val.presheaf :=
      { app := app
        naturality := fun U V i => by
          ext m
          have h1 := ConcreteCategory.congr_hom (((PresheafOfModules.toPresheaf _).map h.val).naturality
            (e.functor.op.map i)) (ULift.up m)
          exact congrArg ULift.down h1 }
    refine ⟨⟨PresheafOfModules.homMk k fun U r m => ?_⟩, ?_⟩
    · exact congrArg ULift.down
        ((h.val.app (e.functor.op.obj U)).hom.map_smul (ULift.up r) (ULift.up m))
    · apply SheafOfModules.hom_ext
      ext U m
      rfl
  let i : nativeZariskiModuleLift X ≅ nativeZariskiSheafLift X :=
    Functor.isoWhiskerLeft (nativeZariskiSheafLift X)
      (asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj)).counit)
  exact ⟨Functor.Full.of_iso i.symm, Functor.Faithful.of_iso i.symm⟩

end HodgeAtoms.SchemeEtaleZariski
