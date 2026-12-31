module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Linear maps of sheaves over a slice

A map from the restriction of the abelian sheaf of a sheaf of modules to the abelian sheaf of a
sheaf of modules over the slice is the map underlying a map of sheaves of modules when it is linear
on sections. The same holds for maps of arrows.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {O : Sheaf J RingCat.{w}}
  {U : C}

/-- A linear map of abelian sheaves over a slice underlies a map of sheaves of modules. -/
private theorem exists_overFunctor_hom {M : SheafOfModules.{w} O}
    {N : SheafOfModules.{w} (O.over U)}
    (f : (SheafOfModules.toSheaf (O.over U)).obj ((SheafOfModules.overFunctor O U).obj M) ⟶
      (SheafOfModules.toSheaf (O.over U)).obj N)
    (hf : ∀ (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj M).val.obj V),
      f.hom.app V (s • m) = s • (show N.val.obj V from f.hom.app V m)) :
    ∃ t : (SheafOfModules.overFunctor O U).obj M ⟶ N,
      (SheafOfModules.toSheaf (O.over U)).map t = f :=
  ⟨⟨PresheafOfModules.homMk f.hom hf⟩, rfl⟩

/-- A map of arrows of abelian sheaves over a slice, linear on sections, underlies a map of arrows
of sheaves of modules. -/
@[blueprint "slice_linear_arrow_map"]
theorem exists_overFunctor_arrow_hom {d : Arrow (SheafOfModules.{w} O)}
    {e : Arrow (SheafOfModules.{w} (O.over U))}
    (f : (SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d) ⟶
      (SheafOfModules.toSheaf (O.over U)).mapArrow.obj e)
    (h₀ : ∀ (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj d.left).val.obj V),
      f.left.hom.app V (s • m) = s • (show e.left.val.obj V from f.left.hom.app V m))
    (h₁ : ∀ (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj d.right).val.obj V),
      f.right.hom.app V (s • m) = s • (show e.right.val.obj V from f.right.hom.app V m)) :
    ∃ t : (SheafOfModules.overFunctor O U).mapArrow.obj d ⟶ e,
      (SheafOfModules.toSheaf (O.over U)).mapArrow.map t = f := by
  obtain ⟨t₀, ht₀⟩ := exists_overFunctor_hom f.left h₀
  obtain ⟨t₁, ht₁⟩ := exists_overFunctor_hom f.right h₁
  have hc : t₀ ≫ e.hom = (SheafOfModules.overFunctor O U).map d.hom ≫ t₁ := by
    apply (SheafOfModules.toSheaf (O.over U)).map_injective
    rw [Functor.map_comp, Functor.map_comp, ht₀, ht₁]
    exact f.w
  exact ⟨Arrow.homMk t₀ t₁ hc, Arrow.hom_ext _ _ ht₀ ht₁⟩

end HodgeAtoms.Stack
