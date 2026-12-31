module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_etale_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
public section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.Concepts

/-- A compatible comparison of the universal section differential with the
cotangent lines on pointed affine charts suffices for any Cartesian realization. -/
theorem verticalCotangentOfMarkedCharts (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    [hDclosed : (degreeStableMapProperty V n β).IsClosedUnderMapObj]
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization V n β)) (i : Fin n)
    (g : (stableMapDMRealization V n β).X.toSchPseudofunctor ⟶ markedCurveStack n)
    (j : (degreeStableMapProperty V n β).fullsubcategory ⟶
      ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).comp
        (stableMapDMRealization V n β).X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty V n β).fullsubcategory j)
    (hg : Nonempty (liftStrongTrans.{1}
        (j ≫ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ)) ≅
        degreeForgetfulMorphism V n β))
    (charts : let p := chosenStableMapMarkedCotangentPresentation V n β hM.1
    ∃ γ : ∀ (R : CommRingCat.{0}) (x : (stableMapDMRealization V n β).X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (P : PointedPrestableFamily (Spec R) n)
      (e : (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ≅
        yoneda.obj P.total),
        e.hom ≫ yoneda.map P.toBase =
          (MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.hom.hom →
        (∀ j, yoneda.map (P.marking j) ≫ e.inv =
          ((MarkedCurveSections.familyOf ((g.app ⟨op (Spec R)⟩).toFunctor.obj x)).marking j).hom) →
        testPointChartIso hM.1 ⟨Spec R, x⟩ (stackSectionCotangentModule hM.1 p.hU p.π (p.σ i)) (gwMarkedSectionCotangentLine P.toBase (P.marking i)),
      testPointMarkedCompatible hM.1 i g γ)

    (L : StackFiniteLocallyFreeModule (stableMapDMRealization V n β).X)
    (eL : stackFiniteLocallyFree_toEtale L ≅ stableMapPsiPowerCotangentModule V n β hM.1
      (chosenStableMapMarkedCotangentPresentation V n β hM.1) i)
    : IsMarkedCotangentRepresentationAlong i g L := by
  let p := chosenStableMapMarkedCotangentPresentation V n β hM.1
  let J := stackSectionCotangentModule hM.1 p.hU p.π (p.σ i)
  have hJ : TauCeti.SheafOfModules.IsInvertible.{1,1,1} J :=
    stableMapMarkedCotangentPresentation_spec V n β hM.1 i
  obtain ⟨γ, hγ⟩ := charts
  obtain ⟨θ, -⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison (stableMapDMRealization V n β).X) J
  refine verticalCotangentOfEtaleComparisons i g L ?_ hM.1
    (stableMapPsiPowerCotangentModule V n β hM.1 p i) J
    ⟨inferInstance, inferInstance⟩ ?_ ?_ γ hγ
  · intro R x
    obtain ⟨P, e, hb, hm, -⟩ := verticalCotangentSchematicAlpha V n β hM i g j hj hg L eL R x
    exact ⟨P, e, hb, hm⟩
  · rw [stableMapPsiPowerCotangentModule_def]
    exact θ.symm
  · intro E e
    obtain ⟨c, -⟩ := exists_carrierIso_of_etaleIso (stableMapDMRealization V n β)
      hM.1 hM.2.2 E L ((SheafOfModules.restrictScalars
        (structureSheafComparison (stableMapDMRealization V n β).X).hom).mapIso (e ≪≫ eL.symm))
    exact ⟨c⟩

end HodgeAtoms
