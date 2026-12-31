module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.top_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency false in
/-- All chosen Zariski models identify sections with the identity chart
using the same scalar conversion. -/
theorem regularSpecialization_modelSections (U : Scheme.{u})
    (i : (TopChart U) ≅ schemeEtaleObj U (𝟙 U)) :
    let O := ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)
    let Z := schemeEtaleObj U (𝟙 U)
    ∃ k : Γ(U, ⊤) → O.obj.obj (op Z),
      ∀ (M : DifferentialStackModules (schemeStack U)) (V : U.Modules)
        (b : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj V.val ≅ schemeEtaleZariskiModulePresheaf U M),
      ∃ e : Γ(V, ⊤) ≃+ M.val.obj (op Z),
        (∀ x, e x = M.val.map i.inv.op (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)
          (b.hom.app (op ⊤) (ULift.up x)))) ∧
        ∀ (r : Γ(U, ⊤)) x, e (r • x) = k r • e x := by
  intro O Z
  obtain ⟨k, hk⟩ := regularSpecialization_topSections U i
  refine ⟨k, fun M V b => ?_⟩
  obtain ⟨e, he, hs⟩ := hk M
  let G := PresheafOfModules.evaluation.{u+1} U.ringCatSheaf.obj (op ⊤)
  let a := (G.mapIso b).toLinearEquiv
  let l : Γ(V, ⊤) ≃+ (uliftModulePresheaf.{u+1} U.ringCatSheaf.obj V.val).obj (op ⊤) :=
    { toFun := ULift.up
      invFun := fun x => (show ULift.{u+1} (V.val.obj (op ⊤)) from x).down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(l.trans a.toAddEquiv).trans e, fun x => he _, fun r x => ?_⟩
  change e (a (l (r • x))) = k r • e (a (l x))
  exact (congrArg e (a.map_smul (show U.ringCatSheaf.obj.obj (op ⊤) from r) (l x))).trans
    (hs r (a (l x)))

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of a map of models on the top open gives the
corresponding identity between identity chart sections. -/
theorem regularSpecialization_modelNaturality (U : Scheme.{u})
    (i : (TopChart U) ≅ schemeEtaleObj U (𝟙 U))
    {M N : DifferentialStackModules (schemeStack U)} (f : M ⟶ N) :
    let G := Sheaf.moduleDirectImage.{u+1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    ∀ (x : (G.obj M).val.obj V) (y : (G.obj N).val.obj V),
      (G.map f).val.app V x = y →
      f.val.app (op (schemeEtaleObj U (𝟙 U)))
        (M.val.map i.inv.op (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤) x)) =
      N.val.map i.inv.op (cast (etaleZariskiDirectImage_obj_eq_top U N ⊤) y) := by
  intro G V x y h
  let a := Equiv.cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)
  let b := Equiv.cast (etaleZariskiDirectImage_obj_eq_top U N ⊤)
  refine (PresheafOfModules.naturality_apply f.val i.inv.op (a x)).trans
    (congrArg (N.val.map i.inv.op) ?_)
  apply b.symm_apply_eq.mp
  refine (etaleZariskiDirectImage_map_app_cast_open U f ⊤ (a x)).symm.trans ?_
  exact (congrArg ((G.map f).val.app V) (a.symm_apply_apply x)).trans h

end HodgeAtoms.Stack
