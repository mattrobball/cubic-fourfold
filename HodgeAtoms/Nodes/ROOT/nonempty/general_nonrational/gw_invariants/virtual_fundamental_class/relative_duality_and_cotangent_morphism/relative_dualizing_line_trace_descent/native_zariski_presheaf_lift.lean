module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Lift the underlying presheaf of a native Zariski module to the site and
coefficient universes used by the Zariski-to-étale comparison. -/
@[blueprint "native_zariski_presheaf_lift"]
noncomputable def nativeZariskiPresheafLift (X : Scheme.{u}) :
    X.Modules ⥤ PresheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj := by
  let e : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
  let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1
  let Q (M : X.Modules) := e.inverse.op ⋙ M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}
  letI (M : X.Modules) (U : (AsSmall.{u+1} X.Opens)ᵒᵖ) :
      Module (R.obj.obj U) ((Q M).obj U) := by
    change Module (ULift.{u+1} (X.ringCatSheaf.obj.obj (e.inverse.op.obj U)))
      (ULift.{u+1} (M.val.obj (e.inverse.op.obj U)))
    exact Module.compHom _ ULift.ringEquiv.toRingHom
  let obj (M : X.Modules) : PresheafOfModules.{u+1} R.obj :=
    PresheafOfModules.ofPresheaf (Q M) (fun {U V} a r m => by
      let r₀ : X.ringCatSheaf.obj.obj (e.inverse.op.obj U) := r.down
      let m₀ : M.val.obj (e.inverse.op.obj U) := m.down
      change ULift.up (M.val.map (e.inverse.op.map a) (r₀ • m₀)) =
        ULift.up (X.ringCatSheaf.obj.map (e.inverse.op.map a) r₀ •
          M.val.map (e.inverse.op.map a) m₀)
      exact congrArg ULift.up ((M.val.map (e.inverse.op.map a)).hom.map_smul r₀ m₀))
  exact
    { obj := obj
      map := fun {M N} h =>
        PresheafOfModules.homMk
          (Functor.whiskerLeft e.inverse.op
            (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map h.val)
              AddCommGrpCat.uliftFunctor.{u+1,u}))
          (fun U r m => by
            let r₀ : X.ringCatSheaf.obj.obj (e.inverse.op.obj U) := r.down
            let m₀ : M.val.obj (e.inverse.op.obj U) := m.down
            change ULift.up (h.val.app (e.inverse.op.obj U) (r₀ • m₀)) =
              ULift.up (r₀ • h.val.app (e.inverse.op.obj U) m₀)
            exact congrArg ULift.up ((h.val.app (e.inverse.op.obj U)).hom.map_smul r₀ m₀))
      map_id := by intros; ext U m; rfl
      map_comp := by intros; ext U m; rfl }

end HodgeAtoms.SchemeEtaleZariski
