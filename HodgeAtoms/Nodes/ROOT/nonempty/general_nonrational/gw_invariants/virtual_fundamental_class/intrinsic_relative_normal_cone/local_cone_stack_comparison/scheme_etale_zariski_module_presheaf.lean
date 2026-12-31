module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The Zariski realization of an étale module on the original category of opens. -/
@[blueprint "scheme_etale_zariski_module_presheaf"]
def schemeEtaleZariskiModulePresheaf (P : Scheme.{u})
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))) :
    PresheafOfModules.{u + 1} P.ringCatSheaf.obj :=
  let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism P
  let Z := ((Sheaf.moduleDirectImage ε).obj M).val
  let e : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  let Q := e.functor.op ⋙ Z.presheaf
  letI (W : P.Opensᵒᵖ) : Module (P.ringCatSheaf.obj.obj W) (Q.obj W) :=
    by
      let ψ : P.ringCatSheaf.obj.obj W →+* _ :=
        (ULift.ringEquiv : ULift.{u + 1} (P.ringCatSheaf.obj.obj W) ≃+* _).symm.toRingHom
      letI : Module (ULift.{u + 1} (P.ringCatSheaf.obj.obj W)) (Q.obj W) := by
        change Module ((ringCatSheaf (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj.obj
          (e.functor.op.obj W)) (Z.obj (e.functor.op.obj W))
        infer_instance
      exact Module.compHom _ ψ
  PresheafOfModules.ofPresheaf Q (fun {V W} f r m => by
    exact (Z.map (e.functor.op.map f)).hom.map_smul (ULift.up r) m)

end HodgeAtoms.Stack
