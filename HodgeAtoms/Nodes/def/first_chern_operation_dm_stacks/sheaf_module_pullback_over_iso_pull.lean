module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

/-- Pullback of sheaves of modules along a ring map, on the base site and on a
slice site, is left adjoint to the pushforward along the same map. -/
@[blueprint "sheaf_module_pullback_over_iso_pull"]
theorem sheafModulePullbackOverIsoPull
    {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D}
    (R' S : Sheaf K RingCat.{w})
    (α : R' ⟶ S)
    [(SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]
    (X : D)
    (β : R'.over X ⟶
      ((𝟭 (Over X)).sheafPushforwardContinuous RingCat.{w} (K.over X) (K.over X)).obj
        (S.over X))
    [hβ : (SheafOfModules.pushforward.{w} (F := 𝟭 (Over X)) (J := K.over X)
      (K := K.over X) β).IsRightAdjoint] :
    Nonempty
        (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α ⊣
          SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α) ∧
      Nonempty
        (SheafOfModules.pullback.{w} (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X) β ⊣
          SheafOfModules.pushforward.{w} (F := 𝟭 (Over X)) (J := K.over X)
            (K := K.over X) β) := by
  refine ⟨
    ⟨SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) (J := K) (K := K) α⟩,
    ⟨SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 (Over X))
      (J := K.over X) (K := K.over X) β⟩⟩

end HodgeAtoms.Stack
