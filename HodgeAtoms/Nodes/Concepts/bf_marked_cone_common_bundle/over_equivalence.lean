module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.CoverLifting
public section
open CategoryTheory
namespace HodgeAtoms.Stack
variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The slice functor obtained by posting along a cocontinuous functor `F` and then
mapping along an isomorphism out of `F.obj x` is an equivalence, a dense subsite
functor, and cocontinuous, when posting along `F` is an equivalence and a dense
subsite functor. -/
theorem markedOverEquivalence (F : D ⥤ C) [F.IsCocontinuous K J] {x : D} {z : C}
    [(Over.post (X := x) F).IsEquivalence]
    [(Over.post (X := x) F).IsDenseSubsite (K.over x) (J.over (F.obj x))]
    (j : F.obj x ≅ z) :
    let T := Over.post (X := x) F ⋙ Over.map j.hom
    T.IsEquivalence ∧ T.IsDenseSubsite (K.over x) (J.over z) ∧
      T.IsCocontinuous (K.over x) (J.over z) := by
  have hmapEq : (Over.map j.hom).IsEquivalence := by
    rw [← Over.mapIso_functor j]
    infer_instance
  have hQdense : (Over.map j.hom).IsDenseSubsite (J.over (F.obj x)) (J.over z) := by
    have : (Over.mapIso j).functor.IsCocontinuous (J.over (F.obj x)) (J.over z) := by
      rw [Over.mapIso_functor]
      infer_instance
    have : (Over.mapIso j).inverse.IsCocontinuous (J.over z) (J.over (F.obj x)) := by
      rw [Over.mapIso_inverse]
      infer_instance
    exact Equivalence.isDenseSubsite_functor_of_isCocontinuous _ _ (Over.mapIso j)
  have hPcoco : (Over.post (X := x) F).IsCocontinuous (K.over x) (J.over (F.obj x)) := by
    infer_instance
  have hQcoco : (Over.map j.hom).IsCocontinuous (J.over (F.obj x)) (J.over z) := by
    infer_instance
  have hTcoco : (Over.post (X := x) F ⋙ Over.map j.hom).IsCocontinuous
      (K.over x) (J.over z) := by
    have := hPcoco
    have := hQcoco
    exact isCocontinuous_comp (Over.post (X := x) F) (Over.map j.hom)
      (K.over x) (J.over (F.obj x))
  have hTeq : (Over.post (X := x) F ⋙ Over.map j.hom).IsEquivalence := by
    have := hmapEq
    infer_instance
  have hTdense : (Over.post (X := x) F ⋙ Over.map j.hom).IsDenseSubsite
      (K.over x) (J.over z) := by
    have := hmapEq
    have := hQdense
    have := hTeq
    refine { functorPushforward_mem_iff := ?_ }
    intro X S
    rw [Sieve.functorPushforward_comp]
    change (S.functorPushforward (Over.post (X := x) F)).functorPushforward
        (Over.map j.hom) ∈ (J.over z)
        ((Over.map j.hom).obj ((Over.post (X := x) F).obj X)) ↔ S ∈ (K.over x) X
    rw [(Over.map j.hom).functorPushforward_mem_iff (J.over (F.obj x)) (J.over z),
      (Over.post (X := x) F).functorPushforward_mem_iff (K.over x) (J.over (F.obj x))]
  show (Over.post (X := x) F ⋙ Over.map j.hom).IsEquivalence ∧
    (Over.post (X := x) F ⋙ Over.map j.hom).IsDenseSubsite (K.over x) (J.over z) ∧
    (Over.post (X := x) F ⋙ Over.map j.hom).IsCocontinuous (K.over x) (J.over z)
  exact ⟨hTeq, hTdense, hTcoco⟩

end HodgeAtoms.Stack
