module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSection

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)






/-- The section carried by a test-scheme object of `P_Y(F)` is natural: along an arrow
`f : y' ⟶ y`, the section at `y'` is the restriction of the section at `y` along the image
`(T' → Y) ⟶ (T → Y)` of `f` under the projection. -/
theorem stackProjectiveBundleSection_map {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {y' y : (stackProjectiveBundleStack Y hY F hF).X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    stackProjectiveBundleSection Y hY F hF y' =
      (stackProjectiveBundleSections hY F hF).map
        ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F hF).left).map f).op
        (stackProjectiveBundleSection Y hY F hF y) := by
  let Sec := stackProjectiveBundleSections hY F hF
  let X := Y.X.toSchPseudofunctor
  let p := (stackProjectiveBundleProj Y hY F hF).left
  let a := (Pseudofunctor.CoGrothendieck.map p).map f
  let g_ι : (Pseudofunctor.CoGrothendieck.map p).obj y' ⟶
      ⟨y'.base, (X.map f.base.op.toLoc).toFunctor.obj y.fiber.base⟩ :=
    (Pseudofunctor.CoGrothendieck.ι X y'.base).map f.fiber.base
  let h_cart : ⟨y'.base, (X.map f.base.op.toLoc).toFunctor.obj y.fiber.base⟩ ⟶
      (Pseudofunctor.CoGrothendieck.map p).obj y :=
    Pseudofunctor.CoGrothendieck.cartesianLift (F := X) y.fiber.base f.base
  have ha_eq : g_ι ≫ h_cart = a := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp f.base) ?_
    have hid := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp h_cart)
    have hunit := congrArg (f.fiber.base ≫ ·) hid
    refine (Category.assoc f.fiber.base _ _).trans ?_
    refine hunit.trans ?_
    change f.fiber.base ≫ 𝟙 _ ≫ eqToHom _ = (f.fiber.base ≫ 𝟙 _) ≫ eqToHom _
    simp only [Category.comp_id]
    exact congrArg (f.fiber.base ≫ ·) (Category.id_comp _)
  have h1 : stackProjectiveBundleSection Y hY F hF y' =
      Sec.map g_ι.op (Sec.map h_cart.op (stackProjectiveBundleSection Y hY F hF y)) :=
    Discrete.eq_of_hom f.fiber.fiber
  rw [h1]
  change _ = Sec.map a.op (stackProjectiveBundleSection Y hY F hF y)
  rw [← ha_eq, op_comp]
  exact (Functor.map_comp_apply Sec h_cart.op g_ι.op _).symm


@[simp]
theorem stackProjectiveBundle_fst {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    (stackProjectiveBundle Y hY F hF).1 = stackProjectiveBundleStack Y hY F hF :=
  rfl

@[simp]
theorem stackProjectiveBundle_snd {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    (stackProjectiveBundle Y hY F hF).2 = stackProjectiveBundleProj Y hY F hF :=
  rfl

end HodgeAtoms.Stack
