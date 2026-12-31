module
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack

/-- Restriction along a map of objects preserves a splitting of a sheaf of
modules on a slice and restricts all the coefficients of its pairing. -/
theorem coneSpecialization_frameRestrictSplit {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1}) (M : SheafOfModules.{1} R)
    {U V : C} (f : V ⟶ U) {n : ℕ}
    (ι : Fin n → (SheafOfModules.unit (R.over U) ⟶ (SheafOfModules.overFunctor R U).obj M))
    (π : Fin n → ((SheafOfModules.overFunctor R U).obj M ⟶ SheafOfModules.unit (R.over U)))
    (hs : ∑ k, π k ≫ ι k = 𝟙 _) :
    ∃ (ι' : Fin n → (SheafOfModules.unit (R.over V) ⟶ (SheafOfModules.overFunctor R V).obj M))
      (π' : Fin n → ((SheafOfModules.overFunctor R V).obj M ⟶ SheafOfModules.unit (R.over V))),
      ∑ k, π' k ≫ ι' k = 𝟙 _ ∧
      (∀ k, (ι' k).val.app (op (Over.mk (𝟙 V))) (1 : R.obj.obj (op V)) =
        M.val.map f.op ((ι k).val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U)))) ∧
      ∀ i (x : M.val.obj (op U)),
        (π' i).val.app (op (Over.mk (𝟙 V))) (M.val.map f.op x) =
          R.obj.map f.op ((π i).val.app (op (Over.mk (𝟙 U))) x) := by
  let F := SheafOfModules.overMap.{1} R f
  let e : F.obj ((SheafOfModules.overFunctor R U).obj M) ≅ (SheafOfModules.overFunctor R V).obj M := (SheafOfModules.overFunctorMap.{1} R f).app M
  let a : Over.mk (𝟙 V ≫ f) ⟶ Over.mk (𝟙 U) := Over.homMk f (by simp)
  refine ⟨fun k => F.map (ι k) ≫ e.hom, fun k => e.inv ≫ F.map (π k), ?_, ?_, ?_⟩
  · have eq := congrArg (fun v => e.inv ≫ F.map v ≫ e.hom) hs
    rw [F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, F.map_id, Category.id_comp,
      Iso.inv_hom_id] at eq
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro k _
    rw [F.map_comp, Category.assoc (F.map _)]
    exact Category.assoc e.inv (F.map (π k)) (F.map (ι k) ≫ e.hom)
  · intro k
    have h := PresheafOfModules.naturality_apply (ι k).val a.op (1 : R.obj.obj (op U))
    change (ι k).val.app (op (Over.mk (𝟙 V ≫ f))) (R.obj.map f.op 1) = _ at h
    rw [map_one] at h
    exact h
  · intro i x
    exact PresheafOfModules.naturality_apply (π i).val a.op x

end HodgeAtoms.Stack
