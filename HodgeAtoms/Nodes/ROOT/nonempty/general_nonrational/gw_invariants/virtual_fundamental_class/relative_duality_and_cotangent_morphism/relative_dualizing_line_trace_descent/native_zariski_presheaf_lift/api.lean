module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The sections of the lifted presheaf are the universe lifts of the sections of the module,
compatibly with the lifted scalars and with restriction. -/
@[blueprint "native_zariski_presheaf_lift_sections"]
theorem nativeZariskiPresheafLift_sections (X : Scheme.{u}) (M : X.Modules) :
    ∃ (ψ : ∀ U : (AsSmall.{u + 1} X.Opens)ᵒᵖ,
        X.ringCatSheaf.obj.obj (Opposite.op (AsSmall.equiv.inverse.obj U.unop)) ≃+*
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj.obj U)
      (φ : ∀ U : (AsSmall.{u + 1} X.Opens)ᵒᵖ,
        ULift.{u + 1} (M.val.obj (Opposite.op (AsSmall.equiv.inverse.obj U.unop))) ≃
          ((nativeZariskiPresheafLift X).obj M).obj U),
      (∀ U r x, φ U (ULift.up (r • x)) = ψ U r • φ U (ULift.up x)) ∧
      (∀ U x y, φ U (ULift.up (x + y)) = φ U (ULift.up x) + φ U (ULift.up y)) ∧
      (∀ {U V : (AsSmall.{u + 1} X.Opens)ᵒᵖ} (f : U ⟶ V) x,
        ((nativeZariskiPresheafLift X).obj M).map f (φ U (ULift.up x)) =
          φ V (ULift.up (M.val.map (AsSmall.equiv.inverse.map f.unop).op x))) ∧
      (∀ {U V : (AsSmall.{u + 1} X.Opens)ᵒᵖ} (f : U ⟶ V) r,
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj.map f (ψ U r) =
          ψ V (X.ringCatSheaf.obj.map (AsSmall.equiv.inverse.map f.unop).op r)) :=
  ⟨fun _ ↦ (ULift.ringEquiv.{u, u + 1}).symm, fun _ ↦ Equiv.refl _, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The lifted presheaf of a sheaf of modules is a sheaf of abelian groups on the lifted site. -/
@[blueprint "native_zariski_presheaf_lift_is_sheaf"]
theorem nativeZariskiPresheafLift_isSheaf (X : Scheme.{u}) (M : X.Modules) :
    Presheaf.IsSheaf (AsSmall.equiv.{u, u, u + 1}.inverse.inducedTopology
      (Opens.grothendieckTopology X)) ((nativeZariskiPresheafLift X).obj M).presheaf := by
  change Presheaf.IsSheaf _ (AsSmall.equiv.inverse.op ⋙ M.val.presheaf ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u})
  exact Functor.op_comp_isSheaf _ _ _
    ⟨M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u},
      Presheaf.isSheaf_comp_of_isSheaf _ _ _ M.isSheaf⟩

end HodgeAtoms.SchemeEtaleZariski
