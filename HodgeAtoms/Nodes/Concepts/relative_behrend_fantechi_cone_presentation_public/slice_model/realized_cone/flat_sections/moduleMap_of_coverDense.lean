module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Maps of presheaves of modules from their values on a dense family of objects

Let `p : B ⥤ C` be a full and faithful functor whose objects cover every object of a site. A map
from a presheaf of modules to a presheaf of modules whose underlying presheaf is a sheaf is
determined by its values on the objects `p b`, and every natural linear family of maps on these
objects comes from a map of presheaves of modules.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe r v v' u u'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{r}}
  {B : Type u'} [Category.{v'} B] (p : B ⥤ C) [p.IsCoverDense J] [p.Full] [p.Faithful]

/-- A natural additive and linear family of maps on the objects of a dense family extends to a map
of presheaves of modules. -/
theorem exists_moduleMap_of_coverDense (M N : PresheafOfModules.{max u v} R)
    (hN : Presheaf.IsSheaf J N.presheaf)
    (φ : ∀ b : B, M.obj (op (p.obj b)) →+ N.obj (op (p.obj b)))
    (hnat : ∀ {b b' : B} (g : b' ⟶ b) (m : M.obj (op (p.obj b))),
      φ b' (M.map (p.map g).op m) = N.map (p.map g).op (φ b m))
    (hsmul : ∀ (b : B) (a : R.obj (op (p.obj b))) (m : M.obj (op (p.obj b))),
      φ b (a • m) = a • φ b m) :
    ∃ f : M ⟶ N, ∀ (b : B) (m : M.obj (op (p.obj b))), f.app (op (p.obj b)) m = φ b m := by
  let α : p.op ⋙ M.presheaf ⟶ p.op ⋙ N.presheaf :=
    { app := fun b => AddCommGrpCat.ofHom (φ b.unop)
      naturality := fun b b' g => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => hnat g.unop m) }
  let g : M.presheaf ⟶ N.presheaf :=
    Functor.IsCoverDense.restrictHomEquivHom (G := p) (K := J) (ℱ' := ⟨N.presheaf, hN⟩) α
  have hg0 : Functor.whiskerLeft p.op g = α :=
    (Functor.IsCoverDense.restrictHomEquivHom (G := p) (K := J) (ℱ := M.presheaf)
      (ℱ' := ⟨N.presheaf, hN⟩)).symm_apply_apply α
  have hg : ∀ (b : B) (m : M.obj (op (p.obj b))), g.app (op (p.obj b)) m = φ b m := fun b m =>
    congrArg (fun t : p.op ⋙ M.presheaf ⟶ p.op ⋙ N.presheaf => t.app (op b) m) hg0
  have hlin : ∀ (X : Cᵒᵖ) (a : R.obj X) (m : M.obj X), g.app X (a • m) = a • g.app X m := by
    intro X a m
    refine Functor.IsCoverDense.ext p (K := J)
      ⟨N.presheaf ⋙ forget _, (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget _)).1 hN⟩
      X.unop fun b k => ?_
    have h1 : g.app (op (p.obj b)) (M.map k.op (a • m)) = N.map k.op (g.app X (a • m)) :=
      congrArg (fun t => t (a • m)) (g.naturality k.op)
    have h2 : g.app (op (p.obj b)) (M.map k.op m) = N.map k.op (g.app X m) :=
      congrArg (fun t => t m) (g.naturality k.op)
    refine h1.symm.trans ?_
    refine (congrArg (g.app (op (p.obj b))) (PresheafOfModules.map_smul M k.op a m)).trans ?_
    refine (hg b _).trans ((hsmul b _ _).trans ?_)
    refine (congrArg (R.map k.op a • ·) ((hg b _).symm.trans h2)).trans ?_
    exact (PresheafOfModules.map_smul N k.op a (g.app X m)).symm
  exact ⟨PresheafOfModules.homMk g hlin, hg⟩

/-- Two maps of presheaves of modules into a sheaf which agree on the objects of a dense family are
equal. -/
theorem moduleMap_ext_of_coverDense {M N : PresheafOfModules.{max u v} R}
    (hN : Presheaf.IsSheaf J N.presheaf) (f f' : M ⟶ N)
    (h : ∀ (b : B) (m : M.obj (op (p.obj b))),
      f.app (op (p.obj b)) m = f'.app (op (p.obj b)) m) : f = f' := by
  refine PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine Functor.IsCoverDense.ext p (K := J)
    ⟨N.presheaf ⋙ forget _, (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget _)).1 hN⟩
    X.unop fun b k => ?_
  exact (PresheafOfModules.naturality_apply f k.op m).symm.trans
    ((h b _).trans (PresheafOfModules.naturality_apply f' k.op m))

end HodgeAtoms.Stack
