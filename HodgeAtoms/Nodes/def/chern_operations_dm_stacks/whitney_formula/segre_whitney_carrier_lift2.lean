module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_test_lift
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierLift

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism of carriers on the big site lifting a small étale morphism. -/
def etaleMap_carrierMap
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N) :
    M.carrier ⟶ N.carrier :=
  { val :=
    { app := fun x => etaleMap_carrierMap_app Y hY M N hM hN φ x.unop
      naturality := fun {x y} a => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        let x0 := x.unop
        let y0 := y.unop
        let f : y0 ⟶ x0 := a.unop
        let ψx := etaleMap_schemeMap Y hY M N hM hN φ x0
        let om : Over.mk f ⟶ Over.mk (𝟙 x0) := Over.homMk f (Category.comp_id f)
        let omb := (Over.post (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor) (X := x0)).map om
        have hMnat := PresheafOfModules.naturality_apply (M.pullbackIso x0).hom om.op z
        have hMpush := DFunLike.congr_fun (congrArg ConcreteCategory.hom
          (PresheafOfModules.pushforward₀Obj_map
            (Over.post (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor) (X := x0))
            (AlgebraicGeometry.Scheme.bigRingCatSheaf x0.base).obj
            (M.pullback x0).obj.bigPresheaf om.op))
          ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z)
        have hMinv : (M.pullbackIso x0).inv.app (op (Over.mk f))
            ((M.pullbackIso x0).hom.app (op (Over.mk f)) (M.carrier.val.map a z)) =
            M.carrier.val.map a z :=
          congrArg (fun k => k.app (op (Over.mk f)) (M.carrier.val.map a z))
            (M.pullbackIso x0).hom_inv_id
        have hbig := PresheafOfModules.naturality_apply
          ((Scheme.bigPresheafFunctor x0.base).map ψx) omb.op
          ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z)
        have hNnat := PresheafOfModules.naturality_apply (N.pullbackIso x0).inv om.op
          ((((Scheme.Modules.pullback (𝟙 x0.base)).map ψx).val.app (op ⊤))
            ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z))
        have hNpush := DFunLike.congr_fun (congrArg ConcreteCategory.hom
          (PresheafOfModules.pushforward₀Obj_map
            (Over.post (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor) (X := x0))
            (AlgebraicGeometry.Scheme.bigRingCatSheaf x0.base).obj
            (N.pullback x0).obj.bigPresheaf om.op))
          ((((Scheme.Modules.pullback (𝟙 x0.base)).map ψx).val.app (op ⊤))
            ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z))
        change (etaleMap_carrierMap_app Y hY M N hM hN φ y0) (M.carrier.val.map a z) =
          N.carrier.val.map a ((etaleMap_carrierMap_app Y hY M N hM hN φ x0) z)
        rw [← hMinv, etaleMap_carrierMap_app_pullbackIso Y hY M N hM hN φ f]
        rw [etaleMap_carrierMap_app_eq]
        simp only [CategoryTheory.ConcreteCategory.comp_apply]
        have hMnat' : (M.pullbackIso x0).hom.app (op (Over.mk f)) (M.carrier.val.map a z) =
            (M.pullback x0).obj.bigPresheaf.map omb.op
              ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z) :=
          hMnat.trans hMpush
        rw [hMnat']
        have hbig' : (((Scheme.Modules.pullback f.base).map ψx).val.app (op ⊤))
              ((M.pullback x0).obj.bigPresheaf.map omb.op
                ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z)) =
            (N.pullback x0).obj.bigPresheaf.map omb.op
              ((((Scheme.Modules.pullback (𝟙 x0.base)).map ψx).val.app (op ⊤))
                ((M.pullbackIso x0).hom.app (op (Over.mk (𝟙 x0))) z)) := hbig
        rw [hbig']
        exact (congrArg ((N.pullbackIso x0).inv.app (op (Over.mk f))) hNpush.symm).trans hNnat } }

set_option backward.isDefEq.respectTransparency false in
theorem etaleMap_carrierMap_pullbackIso
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    {y0 x0 : Y.X.toSchPseudofunctor.CoGrothendieck} (f : y0 ⟶ x0)
    (z : ((Scheme.Modules.pullback f.base).obj (M.pullback x0).obj).val.obj (op ⊤)) :
    ((etaleMap_carrierMap Y hY M N hM hN φ).val.app (op y0))
        ((M.pullbackIso x0).inv.app (op (Over.mk f)) z) =
      (N.pullbackIso x0).inv.app (op (Over.mk f))
        ((((Scheme.Modules.pullback f.base).map
          (etaleMap_schemeMap Y hY M N hM hN φ x0)).val.app (op ⊤)) z) :=
  etaleMap_carrierMap_app_pullbackIso Y hY M N hM hN φ f z

end CarrierLift

end HodgeAtoms.Stack
