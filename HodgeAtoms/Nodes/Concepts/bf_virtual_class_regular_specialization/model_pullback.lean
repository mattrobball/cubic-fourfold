module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.top_pullback

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency false in
/-- The inverse model isomorphism reads ordinary global sections from
the large presheaf, respecting the ordinary scalar action. -/
theorem regularSpecialization_ordinaryCoordinates (U : Scheme.{0}) (V : U.Modules)
    (M : DifferentialStackModules (schemeStack U))
    (b : uliftModulePresheaf.{1} U.ringCatSheaf.obj V.val ≅ schemeEtaleZariskiModulePresheaf U M) :
    ∃ q : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤) ≃+ Γ(V, ⊤),
      (∀ x, b.hom.app (op ⊤) (ULift.up (q x)) = x) ∧
      ∀ (r : Γ(U, ⊤)) x, q ((r : U.ringCatSheaf.obj.obj (op ⊤)) • x) = r • q x := by
  let G := PresheafOfModules.evaluation.{1} U.ringCatSheaf.obj (op ⊤)
  let f := (G.mapIso b).toLinearEquiv
  let l : Γ(V, ⊤) ≃+ (uliftModulePresheaf.{1} U.ringCatSheaf.obj V.val).obj (op ⊤) :=
    { toFun := ULift.up
      invFun := fun x => (show ULift.{1} (V.val.obj (op ⊤)) from x).down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let q : Γ(V, ⊤) ≃+ (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤) := l.trans f.toAddEquiv
  refine ⟨q.symm, fun x => q.apply_symm_apply x, fun r x => q.injective ?_⟩
  have hq (y : Γ(V, ⊤)) : q (r • y) = (r : U.ringCatSheaf.obj.obj (op ⊤)) • q y :=
    f.map_smul _ (l y)
  exact (q.apply_symm_apply _).trans ((hq (q.symm x)).trans (congrArg (fun z => (r : U.ringCatSheaf.obj.obj (op ⊤)) • z) (q.apply_symm_apply x))).symm

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates in any ordinary model of the pulled module read the
marked sections by the given model isomorphism. -/
theorem regularSpecialization_modelPullback (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) (Y : DifferentialStackModules X) :
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let η := inducedEtaleRingedToposMorphism c.toSource hX hU
    let M := (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor) η).obj Y
    ∀ pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (TopChart c.U)),
      pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX Z).obj (TopChart c.U)).hom →
      ∀ (V : c.U.Modules)
        (b : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V.val ≅ schemeEtaleZariskiModulePresheaf c.U M),
        ∃ a : Y.val.obj (op Z) ≃+ Γ(V, ⊤),
          (∀ (r : Γ(c.U, ⊤)) y,
            a (chartRingSection X Z ((representedGlobalSectionsEvaluation c.U).symm r) • y) =
              r • a y) ∧
          ∀ y, cast (etaleZariskiDirectImage_obj_eq_top c.U M ⊤)
            (b.hom.app (op ⊤) (ULift.up (a y))) =
            etaleSectionPullbackPub c.toSource hX hU Y Z (TopChart c.U) pt y := by
  intro Z hU η M pt hp V b
  obtain ⟨e, he, hs⟩ := regularSpecialization_topPullback hX c Y pt hp
  obtain ⟨q, hq, hqs⟩ := regularSpecialization_ordinaryCoordinates c.U V M b
  refine ⟨e.trans q, fun r y => ?_, fun y => ?_⟩
  · rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hs, hqs]
  · rw [AddEquiv.trans_apply, hq, he]

end HodgeAtoms.Stack
