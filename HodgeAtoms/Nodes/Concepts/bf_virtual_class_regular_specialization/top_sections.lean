module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.assembly.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor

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

/-- The Zariski top chart is isomorphic to the identity étale object. -/
theorem regularSpecialization_topIso (U : Scheme.{u}) :
    Nonempty ((TopChart U) ≅ schemeEtaleObj U (𝟙 U)) := by
  let f : (TopChart U) ⟶ schemeEtaleObj U (𝟙 U) :=
    ⟨AlgSpace.ofScheme.map (⊤ : U.Opens).ι, Iso.refl _⟩
  have : IsIso (⊤ : U.Opens).ι := by rw [← U.topIso_hom]; infer_instance
  have : IsIso (EtaleSiteHom.φ f) := by
    change IsIso (AlgSpace.ofScheme.map (⊤ : U.Opens).ι)
    infer_instance
  have := etaleSiteHom_isIso_of_underlying_isIso f
  exact ⟨asIso f⟩

set_option backward.isDefEq.respectTransparency false in
/-- The sections of the Zariski realization agree with the sections on
the identity étale object, with the same scalar conversion for every module. -/
theorem regularSpecialization_topSections (U : Scheme.{u})
    (i : (TopChart U) ≅ schemeEtaleObj U (𝟙 U)) :
    let O := ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)
    let Z := schemeEtaleObj U (𝟙 U)
    ∃ k : Γ(U, ⊤) → O.obj.obj (op Z), ∀ M : DifferentialStackModules (schemeStack U),
      ∃ e : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤) ≃+ M.val.obj (op Z),
        (∀ x, e x = M.val.map i.inv.op (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤) x)) ∧
        ∀ (r : U.ringCatSheaf.obj.obj (op ⊤)) x, e (r • x) = k r • e x := by
  intro O Z
  let k := fun r : Γ(U, ⊤) =>
    (toSheafify (etaleTopology (schemeStack U).toSchPseudofunctor)
      (structurePresheaf (schemeStack U).toSchPseudofunctor)).app (op (TopChart U))
      ((representedGlobalSectionsEvaluation (⊤ : U.Opens).toScheme).symm
        (U.restrictFunctorΓ.inv.app (op ⊤) r))
  refine ⟨fun r => O.obj.map i.inv.op (k r), fun M => ?_⟩
  let e : M.val.obj (op (TopChart U)) ≃+ (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤) :=
    { toEquiv := (Equiv.cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)).symm
      map_add' := etaleZariskiDirectImage_add_top U M }
  let f : M.val.obj (op (TopChart U)) ≃+ M.val.obj (op Z) :=
    { toFun := M.val.map i.inv.op
      invFun := M.val.map i.hom.op
      left_inv := fun x => by rw [← PresheafOfModules.map_comp_apply, ← op_comp, Iso.hom_inv_id,
        op_id, Stacks.PresheafOfModules.map_id_apply]
      right_inv := fun x => by rw [← PresheafOfModules.map_comp_apply, ← op_comp, Iso.inv_hom_id,
        op_id, Stacks.PresheafOfModules.map_id_apply]
      map_add' := fun x y => map_add _ x y }
  refine ⟨e.symm.trans f, fun x => rfl, fun r x => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  have hs : e.symm (r • e y) = k r • y := etaleZariskiDirectImage_smul_top U M r y
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hs, AddEquiv.symm_apply_apply]
  exact PresheafOfModules.map_smul M.val i.inv.op (k r) y

end HodgeAtoms.Stack
