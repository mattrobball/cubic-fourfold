module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms.Stack
universe u

variable {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
  (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
  (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
  (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
  (p : (sectionPairPresheaf f V hS hX).obj (op Z))

include p in
private theorem chartPair_mu
    (A B : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u+1)))
    (x : (sectionPairFunctor f hS hX).obj V ⟶ A)
    (y : (sectionPairFunctor f hS hX).obj V ⟶ B) :
    let gm := inducedEtaleGeometricMorphism f hS hX
    letI : PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts gm.R := inferInstance
    letI : gm.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts gm.R
    (((Functor.LaxMonoidal.μ gm.R A B).hom.app (op V) (x, y)).hom.app (op Z) p) =
      (x.hom.app (op Z) p, y.hom.app (op Z) p) := by
  intro gm
  have : PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
  have : PreservesFiniteProducts gm.R := inferInstance
  let m := Functor.Monoidal.ofChosenFiniteProducts gm.R
  have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (@Functor.Monoidal.μ_fst _ _ _ _ _ _ gm.R m A B))
      (op V))
    ((x, y) : (gm.R.obj A).obj.obj (op V) × (gm.R.obj B).obj.obj (op V))
  have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (@Functor.Monoidal.μ_snd _ _ _ _ _ _ gm.R m A B))
      (op V))
    ((x, y) : (gm.R.obj A).obj.obj (op V) × (gm.R.obj B).obj.obj (op V))
  exact Prod.ext
    (ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) (op Z)) p)
    (ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) (op Z)) p)

include p in
theorem chartPair_moduleOperations
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    let N := (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M
    let ev := fun x : N.val.obj (op V) =>
      show M.val.obj (op Z) from (show (sectionPairFunctor f hS hX).obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M
        from x).hom.app (op Z) p
    (∀ x y, ev (x + y) = (ev x + ev y : M.val.obj (op Z))) ∧
    (∀ (r : globalFunctions V.V.obj) (x : N.val.obj (op V)),
      ev ((show (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)).obj.obj (op V)
        from (toSheafify (etaleTopology S.toSchPseudofunctor) (structurePresheaf S.toSchPseudofunctor)).app (op V) r) • x) =
        (show (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op Z)
          from (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app (op Z)
            (globalFunctionsMap p.1.hom r)) • (show M.val.obj (op Z) from ev x)) := by
  intro N ev
  let φ := inducedEtaleRingedToposMorphism f hS hX
  let R := structureSheafCommRing X.toSchPseudofunctor
  let B := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M
  let A := (sheafCompose _ (forget CommRingCat.{u+1})).obj R
  have : PreservesLimitsOfSize.{0,0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  have hP : PreservesFiniteProducts φ.geometric.R := inferInstance
  constructor
  · intro x y
    have h := Sheaf.moduleDirectImage_add_app φ M (op V) hP x y
    refine (congrArg ev h).trans ?_
    exact (congrArg ((Sheaf.moduleSheafAdditiveObject R M).toAddMonObj.add.hom.app (op Z))
      (chartPair_mu f hS hX V Z p B B x y)).trans
        (Sheaf.moduleSheafAdditiveObject_add_hom_app_pair R M (op Z) (ev x) (ev y))
  · intro r x
    let r' : (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)).obj.obj (op V) :=
      (toSheafify (etaleTopology S.toSchPseudofunctor) (structurePresheaf S.toSchPseudofunctor)).app (op V) r
    let a := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv
      _ _ φ.structureMap
    have ha : a = structureSheafRingMap f hS hX := Equiv.apply_symm_apply _ _
    have hr : a.hom.app (op V) r' = sectionwiseValue f hS hX V r :=
      (congrArg (fun b => b.hom.app (op V) r') ha).trans
        (structureSheafRingMap_toSheafify_app f hS hX V r)
    refine (congrArg ev (Sheaf.moduleDirectImage_smul_app φ M (op V) r' x)).trans ?_
    refine (congrArg ev (Sheaf.moduleDirectImageOverDirectImageRing_smul_app φ M (op V)
      (a.hom.app (op V) r') x)).trans ?_
    refine (congrArg ((Sheaf.moduleSheafScalarAction R M).hom.app (op Z))
      (chartPair_mu f hS hX V Z p A B (a.hom.app (op V) r') x)).trans ?_
    rw [hr]
    exact (Sheaf.moduleSheafScalarAction_hom_app_pair R M (op Z)
      ((sectionwiseValue f hS hX V r).hom.app (op Z) p) (ev x)).trans
        (congrArg (fun a : (ringCatSheaf R).obj.obj (op Z) => a • ev x)
          (sectionwiseValue_hom_app_apply f hS hX V r (op Z) p))

end HodgeAtoms.Stack
