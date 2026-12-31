module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

universe u

variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
  (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
  (M : SheafOfModules.{u + 1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))

/-- The sections of the module on the chart that a module on the slice gives are the sections of
that module over the corresponding object of the slice; addition, scalars and restriction are those
of the module on the slice. -/
theorem exists_normalChartSliceModules_sections :
    ∃ e : ∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))
        (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor),
        ((normalChartSliceModules hX Z).obj M).val.obj (op Q) ≃+
          M.val.obj (op ((sliceChartFunctor hX Z).obj Q)),
      (∀ {M M' : SheafOfModules.{u + 1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))} (φ : M ⟶ M')
        (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (x : ((normalChartSliceModules hX Z).obj M).val.obj (op Q)),
        e M' Q (((normalChartSliceModules hX Z).map φ).val.app (op Q) x) =
          φ.val.app (op ((sliceChartFunctor hX Z).obj Q)) (e M Q x)) ∧
      (∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))
        {Q Q' : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor} (i : Q' ⟶ Q)
        (x : ((normalChartSliceModules hX Z).obj M).val.obj (op Q)),
        e M Q' (((normalChartSliceModules hX Z).obj M).val.map i.op x) =
          M.val.map ((sliceChartFunctor hX Z).map i).op (e M Q x)) ∧
      ∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))
        (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (r : (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor).obj.obj (op Q))
        (x : ((normalChartSliceModules hX Z).obj M).val.obj (op Q)),
        e M Q ((show (ringCatSheaf
            (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)).obj.obj (op Q) from r) • x) =
          (show (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)).obj.obj
              (op ((sliceChartFunctor hX Z).obj Q)) from
            (normalChartSliceStructureIso hX Z).inv.hom.app (op Q) r) • e M Q x := by
  refine ⟨fun M Q => AddEquiv.refl _, ?_, ?_, ?_⟩
  · intro M M' φ Q x
    rfl
  · intro M Q Q' i x
    rfl
  · intro M Q r x
    rfl

end HodgeAtoms.Stack
