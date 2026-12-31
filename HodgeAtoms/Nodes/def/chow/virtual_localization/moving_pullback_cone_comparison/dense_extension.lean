module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import StacksFrontier.CategoryTheory.ShrinkSubfunctor
import StacksFrontier.CategoryTheory.Sites.Modules.IdealSubsheafLocal
import HodgeAtoms.Nodes.«def».stack_layer.stack_dense_subsite_module_extension

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v u' v' w

/-- A sheaf of small modules extends from a dense subsite admitting singleton
covers. Restriction to one covering object bounds the size of the extension. -/
theorem exists_moduleExtension_of_singleton_covers
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (Φ : C ⥤ D) [Φ.IsDenseSubsite J K]
    (cover : ∀ d : D, ∃ (c : C) (m : Φ.obj c ⟶ d), Sieve.generate (Presieve.singleton m) ∈ K d)
    (R : Sheaf K RingCat.{w})
    (N : SheafOfModules.{w} ((Φ.sheafPushforwardContinuous RingCat.{w} J K).obj R)) :
    ∃ M : SheafOfModules.{w} R,
      Nonempty ((SheafOfModules.pushforward (F := Φ)
        (𝟙 ((Φ.sheafPushforwardContinuous RingCat.{w} J K).obj R))).obj M ≅ N) := by
  let A := N.val.presheaf ⋙ forget AddCommGrpCat.{w}
  let U := uliftFunctor.{max u v u' v' w, w}
  let B : Sheaf J (Type (max u v u' v' w)) :=
    ⟨A ⋙ U, (isSheaf_iff_isSheaf_of_type J _).mpr
      (Presieve.isSheaf_comp_uliftFunctor J (Stacks.SheafOfModules.isSheaf_forget N))⟩
  let res := Φ.sheafPushforwardContinuous (Type (max u v u' v' w)) J K
  let F := (res.objPreimage B).obj
  have hF : Presieve.IsSheaf K F :=
    (isSheaf_iff_isSheaf_of_type K F).mp (res.objPreimage B).property
  let e : Φ.op ⋙ F ≅ A ⋙ U := (sheafToPresheaf J _).mapIso (res.objObjPreimageIso B)
  have hs : ∀ d, Small.{w} (F.obj d) := by
    rintro ⟨d⟩
    obtain ⟨c, m, hm⟩ := cover d
    let i : F.obj (op (Φ.obj c)) ≃ A.obj (op c) := (e.app (op c)).toEquiv.trans Equiv.ulift
    refine small_of_injective (f := fun x => i (F.map m.op x)) ?_
    intro x y h
    have hxy := i.injective h
    refine (hF _ hm).isSeparatedFor.ext ?_
    rintro Y f ⟨Z, a, m', ⟨⟩, rfl⟩
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hxy]
  let G := FunctorToTypes.shrink.{w} F
  have hG : Presheaf.IsSheaf K G := (isSheaf_iff_isSheaf_of_type K G).mpr
    (Stacks.CategoryTheory.FunctorToTypes.isSheaf_shrink F hF)
  let i : F ≅ G ⋙ U := NatIso.ofComponents
    (fun d => ((equivShrink.{w} (F.obj d)).trans Equiv.ulift.symm).toIso)
    (fun {d d'} k => by
      ext x
      apply ULift.ext
      change equivShrink.{w} _ (F.map k x) =
        equivShrink.{w} _ (F.map k ((equivShrink.{w} (F.obj d)).symm (equivShrink.{w} _ x)))
      rw [Equiv.symm_apply_apply])
  let j : Φ.op ⋙ G ≅ A :=
    ((Functor.whiskeringRight Cᵒᵖ _ _).obj U).preimageIso
      (Functor.isoWhiskerLeft Φ.op i.symm ≪≫ e)
  obtain ⟨M, _, hM⟩ := exists_moduleExtension_of_denseSubsite J K Φ R G hG N j
  exact ⟨M, hM⟩

end HodgeAtoms.Stack
