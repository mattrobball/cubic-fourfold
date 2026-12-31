module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda

public section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The induced map on base-changed objects: a morphism over an open subscheme `V` of `S`
induces a morphism between the objects viewed in `Over S`. -/
noncomputable abbrev restrictHom {S : Scheme.{u}} (V : S.Opens) {T T' : Over V.toScheme}
    (f : T ⟶ T') : Over.mk (T.hom ≫ V.ι) ⟶ Over.mk (T'.hom ≫ V.ι) :=
  Over.homMk (U := Over.mk (T.hom ≫ V.ι)) (V := Over.mk (T'.hom ≫ V.ι)) f.left (by
    show f.left ≫ T'.hom ≫ V.ι = T.hom ≫ V.ι
    rw [← Category.assoc, Over.w f])

/-- The left leg of the induced map is the given morphism. -/
theorem restrictHom_left {S : Scheme.{u}} (V : S.Opens) {T T' : Over V.toScheme}
    (f : T ⟶ T') : (restrictHom V f).left = f.left := by rfl

/-- The restriction of a functor on schemes over `S` to schemes over an open subscheme `V` of
`S`: an object over `V` is viewed, as an object of `Over S`, as its base change to `S`. -/
noncomputable abbrev openRestrictionFunctor {S : Scheme.{u}} (V : S.Opens)
    (F : (Over S)ᵒᵖ ⥤ Type u) : (Over V.toScheme)ᵒᵖ ⥤ Type u where
  obj T := F.obj (Opposite.op (Over.mk (T.unop.hom ≫ V.ι)))
  map {T T'} f := F.map (restrictHom V f.unop).op
  map_id T := by
    have h : restrictHom V (𝟙 T).unop = 𝟙 (Over.mk (T.unop.hom ≫ V.ι)) := by
      apply Over.OverMorphism.ext
      simp [restrictHom, Over.id_left]
    show F.map (restrictHom V (𝟙 T).unop).op =
      𝟙 (F.obj (Opposite.op (Over.mk (T.unop.hom ≫ V.ι))))
    rw [h]
    exact F.map_id _
  map_comp {T T' T''} f g := by
    have hcomp : restrictHom V (g.unop ≫ f.unop) =
        restrictHom V g.unop ≫ restrictHom V f.unop := by
      apply Over.OverMorphism.ext
      simp [restrictHom, Over.comp_left]
    show F.map (restrictHom V (f ≫ g).unop).op =
      F.map (restrictHom V f.unop).op ≫ F.map (restrictHom V g.unop).op
    rw [show (f ≫ g).unop = g.unop ≫ f.unop from rfl, hcomp]
    simp only [CategoryTheory.op_comp, Functor.map_comp]

/-- Evaluation of the restriction functor on objects. -/
@[simp]
theorem openRestrictionFunctor_obj {S : Scheme.{u}} (V : S.Opens)
    (F : (Over S)ᵒᵖ ⥤ Type u) (T : (Over V.toScheme)ᵒᵖ) :
    (openRestrictionFunctor V F).obj T = F.obj (Opposite.op (Over.mk (T.unop.hom ≫ V.ι))) := by rfl

/-- Evaluation of the restriction functor on morphisms. -/
@[simp]
theorem openRestrictionFunctor_map {S : Scheme.{u}} (V : S.Opens)
    (F : (Over S)ᵒᵖ ⥤ Type u) {T T' : (Over V.toScheme)ᵒᵖ} (f : T ⟶ T') :
    (openRestrictionFunctor V F).map f = F.map (restrictHom V f.unop).op := by rfl

private theorem hom_fst_comm {S : Scheme.{u}} {V : S.Opens} (R : Over S)
    {T : Over V.toScheme} (l : T ⟶ Over.mk (pullback.snd R.hom V.ι)) :
    (l.left ≫ pullback.fst R.hom V.ι) ≫ R.hom = T.hom ≫ V.ι := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ V.ι) (Over.w l)

/-- A representing object for a functor on schemes over `S` base-changed to an open subscheme
`V ⊆ S` represents the restriction of the functor to schemes over `V`: maps `T ⟶ R ×_S V` over
`V` are the same as maps `T ⟶ R` over `S`. -/
noncomputable def RepresentableBy.openRestriction {S : Scheme.{u}} (V : S.Opens)
    (F : (Over S)ᵒᵖ ⥤ Type u) {R : Over S} (e : F.RepresentableBy R) :
    (openRestrictionFunctor V F).RepresentableBy
      (Over.mk (pullback.snd R.hom V.ι)) where
  homEquiv {T} :=
    { toFun := fun l ↦ e.homEquiv (Over.homMk (U := Over.mk (T.hom ≫ V.ι)) (V := R)
        (l.left ≫ pullback.fst R.hom V.ι) (hom_fst_comm R l))
      invFun := fun x ↦ Over.homMk (U := T) (V := Over.mk (pullback.snd R.hom V.ι))
        (pullback.lift (e.homEquiv.symm x).left T.hom (Over.w (e.homEquiv.symm x)))
        (pullback.lift_snd _ _ _)
      left_inv := fun l ↦ by
        apply Over.OverMorphism.ext
        dsimp only
        simp only [Over.homMk_left]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, e.homEquiv.symm_apply_apply]
          simp only [Over.homMk_left]
        · rw [pullback.lift_snd]
          exact (Over.w l).symm
      right_inv := fun x ↦ by
        dsimp only
        simp only [Over.homMk_left, pullback.lift_fst, Over.homMk_eta]
        exact Equiv.apply_symm_apply e.homEquiv x }
  homEquiv_comp {T T'} f g := by
    have hf' : f.left ≫ T'.hom ≫ V.ι = T.hom ≫ V.ι := by
      rw [← Category.assoc, Over.w f]
    have hA : Over.homMk (U := Over.mk (T.hom ≫ V.ι)) (V := R)
          ((f ≫ g).left ≫ pullback.fst R.hom V.ι) (hom_fst_comm R (f ≫ g)) =
        Over.homMk (U := Over.mk (T.hom ≫ V.ι)) (V := Over.mk (T'.hom ≫ V.ι)) f.left hf' ≫
          Over.homMk (U := Over.mk (T'.hom ≫ V.ι)) (V := R)
            (g.left ≫ pullback.fst R.hom V.ι) (hom_fst_comm R g) := by
      apply Over.OverMorphism.ext
      simp [Over.comp_left, Over.homMk_left, Category.assoc]
    have hf : restrictHom V f =
        Over.homMk (U := Over.mk (T.hom ≫ V.ι)) (V := Over.mk (T'.hom ≫ V.ι)) f.left
          hf' := rfl
    show e.homEquiv (Over.homMk (U := Over.mk (T.hom ≫ V.ι)) (V := R)
        ((f ≫ g).left ≫ pullback.fst R.hom V.ι) (hom_fst_comm R (f ≫ g))) =
      (openRestrictionFunctor V F).map f.op
        (e.homEquiv (Over.homMk (U := Over.mk (T'.hom ≫ V.ι)) (V := R)
          (g.left ≫ pullback.fst R.hom V.ι) (hom_fst_comm R g)))
    rw [hA, e.homEquiv_comp, ← hf]
    rfl

end HodgeAtoms.BihomogeneousHilbert
