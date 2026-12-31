module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import Mathlib.Order.SuccPred.Fin
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `t : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V)` be compatible sections of a Cartesian module `F`
over an object `V` of the small étale site whose values at every scheme point of `V` form a
basis of the module of `F` there. Then every compatible section over `V` is uniquely a linear
combination of the `t k` with coefficients in the global functions of `V`. -/
@[blueprint "def.locally_free_section_zero_substack.etale_global_sections_pointwise_frame"]
theorem etaleGlobalSections_combination_bijective {Y : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Y) (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {ρ : ℕ} (t : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (ht : ∀ j : V.V.obj.Elements,
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
              (op (etaleElemToCoGroth V j)))
          (F.carrier.val.obj (op (etaleElemToCoGroth V j))),
        ∀ k, b k = (t k).1 j) :
    Function.Bijective (fun a : Fin ρ → globalFunctions V.V.obj => ∑ k, a k • t k) := by
  classical
  choose b hb using ht
  let ev : ∀ j : V.V.obj.Elements,
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V) →+
        F.carrier.val.obj (op (etaleElemToCoGroth V j)) := fun j =>
    { toFun := fun s => s.1 j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have key : ∀ (a : Fin ρ → globalFunctions V.V.obj) (j : V.V.obj.Elements),
      (∑ k, a k • t k).1 j = (b j).equivFun.symm (fun k => etaleGlobalEval V j (a k)) := by
    intro a j
    rw [Module.Basis.equivFun_symm_apply]
    change ev j (∑ k, a k • t k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (a k • t k).1 j = _
    rw [hb]
    rfl
  refine ⟨fun a a' h => ?_, fun u => ?_⟩
  · funext k
    apply Subtype.ext
    funext j
    have h1 := congrArg (fun s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V) => s.1 j) h
    dsimp only at h1
    rw [key, key] at h1
    exact congrFun ((b j).equivFun.symm.injective h1) k
  · let c : ∀ j : V.V.obj.Elements, Fin ρ → _ := fun j => (b j).equivFun (u.1 j)
    have hc : ∀ k, (fun j => c j k) ∈ globalFunctions V.V.obj := by
      intro k j j' g
      let m := F.carrier.val.map (etaleElemHomToCoGroth V g).op
      have hu : u.1 j' = m.hom (u.1 j) := (u.2 g).symm
      have htk : ∀ k, b j' k = m.hom (b j k) := by
        intro k
        rw [hb, hb]
        exact ((t k).2 g).symm
      have hsum : u.1 j' = (b j').equivFun.symm
          (fun k => (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.map
              (etaleElemHomToCoGroth V g).op (c j k)) := by
        rw [hu, Module.Basis.equivFun_symm_apply]
        conv_lhs => rw [← (b j).sum_equivFun (u.1 j)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [htk]
        exact PresheafOfModules.map_smul _ _ _ _
      have := congrFun (congrArg (b j').equivFun hsum) k
      rw [LinearEquiv.apply_symm_apply] at this
      exact this.symm
    refine ⟨fun k => ⟨fun j => c j k, hc k⟩, ?_⟩
    apply Subtype.ext
    funext j
    rw [key]
    exact (b j).equivFun.symm_apply_apply (u.1 j)

end HodgeAtoms.Stack
