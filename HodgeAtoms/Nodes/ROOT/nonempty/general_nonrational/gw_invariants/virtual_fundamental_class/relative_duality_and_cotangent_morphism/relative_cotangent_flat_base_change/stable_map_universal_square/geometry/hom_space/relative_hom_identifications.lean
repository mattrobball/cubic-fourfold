module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Yoneda

public section

open CategoryTheory Limits Opposite CategoryTheory.OverPresheafAux

namespace HodgeAtoms.Stack

universe v u

variable {C : Type u} [Category.{v} C] {T : C}

/-- The sections over `V` of a presheaf over `T` are the morphisms over `T` from the representable
presheaf of `V`, naturally in `V`. -/
theorem nonempty_overYoneda_iso_hom (H : Over (yoneda.obj T)) :
    Nonempty ((TauCeti.overYonedaEquivPresheafOver T).functor.obj H ⋙ uliftFunctor.{max u v} ≅
      (Over.post (X := T) yoneda).op ⋙ yoneda.obj H) := by
  have hval : ∀ (V : Over T) (ζ : OverArrows H.hom (yoneda.map V.hom)),
      yonedaEquiv.symm ζ.val ≫ H.hom = yoneda.map V.hom := by
    intro V ζ
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ζ.app_val
  let e : ∀ V : (Over T)ᵒᵖ, ULift.{max u v} (OverArrows H.hom (yoneda.map V.unop.hom)) ≃
      ((Over.post (X := T) yoneda).obj V.unop ⟶ H) := fun V =>
    { toFun := fun ζ => Over.homMk (yonedaEquiv.symm ζ.down.val) (hval V.unop ζ.down)
      invFun := fun m => ⟨⟨yonedaEquiv m.left, ⟨by
        rw [← yonedaEquiv_comp]
        exact congrArg yonedaEquiv (Over.w m)⟩⟩⟩
      left_inv := fun ζ => by
        apply ULift.ext
        apply OverArrows.ext
        exact Equiv.apply_symm_apply _ _
      right_inv := fun m => by
        apply Over.OverMorphism.ext
        exact Equiv.symm_apply_apply _ _ }
  refine ⟨NatIso.ofComponents (fun V => (e V).toIso) ?_⟩
  intro V V' f
  ext ζ
  apply Over.OverMorphism.ext
  exact (yonedaEquiv_symm_naturality_left f.unop.left H.left ζ.down.val).symm

/-- Let `g : T ⟶ S`, let `Y` lie over `S` and let `Z` be a presheaf over `T`. The morphisms
`V ×_T Z ⟶ T ×_S Y` over `T` are the morphisms `V ×_T Z ⟶ Y` over `S`, naturally in `V`. -/
theorem nonempty_relativeHom_pullback_iso {S Y : C} (g : T ⟶ S) (s : Y ⟶ S) [HasPullback g s]
    {Z : Cᵒᵖ ⥤ Type v} (d : Z ⟶ yoneda.obj T) :
    Nonempty ((Over.post (X := T) yoneda ⋙ Over.pullback d ⋙ Over.map d).op ⋙
        yoneda.obj (Over.mk (yoneda.map (pullback.fst g s))) ≅
      (Over.post (X := T) yoneda ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)).op ⋙
        yoneda.obj (Over.mk (yoneda.map s))) := by
  have sq : IsPullback (yoneda.map (pullback.fst g s)) (yoneda.map (pullback.snd g s))
      (yoneda.map g) (yoneda.map s) := (IsPullback.of_hasPullback g s).map yoneda
  have hw : ∀ {A : Over (yoneda.obj T)} (φ : (Over.map d).obj ((Over.pullback d).obj A) ⟶
      Over.mk (yoneda.map (pullback.fst g s))),
      φ.left ≫ yoneda.map (pullback.fst g s) = pullback.snd A.hom d ≫ d := fun φ => Over.w φ
  have hw' : ∀ {A : Over (yoneda.obj T)} (ψ : (Over.map (d ≫ yoneda.map g)).obj
      ((Over.pullback d).obj A) ⟶ Over.mk (yoneda.map s)),
      ψ.left ≫ yoneda.map s = pullback.snd A.hom d ≫ d ≫ yoneda.map g := fun ψ => Over.w ψ
  let e : ∀ A : Over (yoneda.obj T),
      ((Over.map d).obj ((Over.pullback d).obj A) ⟶ Over.mk (yoneda.map (pullback.fst g s))) ≃
        ((Over.map (d ≫ yoneda.map g)).obj ((Over.pullback d).obj A) ⟶ Over.mk (yoneda.map s)) :=
    fun A =>
    { toFun := fun φ => Over.homMk (φ.left ≫ yoneda.map (pullback.snd g s)) (by
        change (φ.left ≫ yoneda.map (pullback.snd g s)) ≫ yoneda.map s =
          pullback.snd A.hom d ≫ d ≫ yoneda.map g
        rw [Category.assoc, ← sq.w, ← Category.assoc, hw φ, Category.assoc])
      invFun := fun ψ => Over.homMk (sq.lift (pullback.snd A.hom d ≫ d) ψ.left (by
        rw [hw' ψ, Category.assoc])) (sq.lift_fst _ _ _)
      left_inv := fun φ => by
        apply Over.OverMorphism.ext
        apply sq.hom_ext
        · exact (sq.lift_fst _ _ _).trans (hw φ).symm
        · exact sq.lift_snd _ _ _
      right_inv := fun ψ => by
        apply Over.OverMorphism.ext
        exact sq.lift_snd _ _ _ }
  refine ⟨NatIso.ofComponents (fun V => (e ((Over.post yoneda).obj V.unop)).toIso) ?_⟩
  intro V V' f
  ext φ
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

end HodgeAtoms.Stack
