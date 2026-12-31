module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti (ComoduleCat)

namespace HodgeAtoms

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    {C : Type*} [Category C] {J : Type*} {E : J → Type*} [∀ j, Category (E j)]
    (F : ComoduleCat.{0,0,0} K H ⥤ C) (P : ∀ j, C ⥤ E j)
    (hP : JointlyReflectIsomorphisms P)
    (G : ∀ j, ModuleCat.{0} K ⥤ E j)
    (e : ∀ j, F ⋙ P j ≅ forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K) ⋙ G j)

include hP e

set_option backward.isDefEq.respectTransparency false in
/-- If a comodule functor locally factors through vector spaces along jointly conservative exact monoidal restrictions, it sends injective morphisms to monomorphisms after tensoring with any object. -/
theorem pureComoduleInclusion
    [MonoidalCategory C] [∀ j, MonoidalCategory (E j)]
    [∀ j, (P j).Monoidal] [HasPullbacks C] [∀ j, PreservesFiniteLimits (P j)]
    {V W : ComoduleCat.{0,0,0} K H} (f : V ⟶ W) (hf : Function.Injective f)
    (Z : C) : Mono (F.map f ▷ Z) := by
  let U := forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K)
  obtain ⟨r,hr⟩ := (U.map f).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  have hr' : U.map f ≫ (ModuleCat.homEquiv.symm r : U.obj W ⟶ U.obj V) = 𝟙 _ := by
    exact ModuleCat.hom_ext hr
  have loc (j : J) : IsSplitMono ((P j).map (F.map f)) := by
    apply IsSplitMono.mk'
    refine ⟨(e j).hom.app W ≫ (G j).map ((ModuleCat.homEquiv.symm r : U.obj W ⟶ U.obj V)) ≫ (e j).inv.app V, ?_⟩
    rw [← Category.assoc, ← Functor.comp_map, (e j).hom.naturality, Category.assoc]
    change _ ≫ (G j).map (U.map f) ≫ _ = _
    rw [← Category.assoc ((G j).map _), ← Functor.map_comp, hr', (G j).map_id,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl
  have localMono (j : J) : Mono ((P j).map (F.map f ▷ Z)) := by
    have := loc j
    have h := Functor.OplaxMonoidal.δ_natural_left (P j) (F.map f) Z
    have : Mono ((P j).map (F.map f) ▷ (P j).obj Z) :=
      inferInstanceAs (Mono ((tensorRight ((P j).obj Z)).map ((P j).map (F.map f))))
    exact mono_of_mono_fac h.symm
  exact hP.mono _

end HodgeAtoms
