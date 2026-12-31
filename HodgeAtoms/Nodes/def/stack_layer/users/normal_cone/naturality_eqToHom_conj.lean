module

public import Mathlib.CategoryTheory.Category.Cat

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The square of a modification, moved across equalities `T = P` of `Cat` 1-morphisms: if the
comparisons `α`, `α'` commute with `θ_U`, `θ_V` as natural transformations, the conjugated
components commute with the conjugated comparisons. -/
theorem naturality_eqToHom_conj {XU XV YU YV : Cat.{v', u'}} (r : XU ⥤ XV) (r' : YU ⥤ YV)
    {TU TU' : XU ⟶ YU} {TV TV' : XV ⟶ YV} {PU PU' : XU ⥤ YU} {PV PV' : XV ⥤ YV}
    (hU : TU = PU.toCatHom) (hU' : TU' = PU'.toCatHom)
    (hV : TV = PV.toCatHom) (hV' : TV' = PV'.toCatHom)
    (α : r ⋙ PV ≅ PU ⋙ r') (α' : r ⋙ PV' ≅ PU' ⋙ r') (θU : PU ⟶ PU') (θV : PV ⟶ PV')
    (h : α.hom ≫ Functor.whiskerRight θU r' = Functor.whiskerLeft r θV ≫ α'.hom) :
    Bicategory.whiskerLeft r.toCatHom (eqToHom hV ≫ θV.toCatHom₂ ≫ eqToHom hV'.symm) ≫
        (eqToIso (congrArg (fun F => r.toCatHom ≫ F) hV') ≪≫ Cat.Hom.isoMk α' ≪≫
          eqToIso (congrArg (fun F => F ≫ r'.toCatHom) hU'.symm)).hom =
      (eqToIso (congrArg (fun F => r.toCatHom ≫ F) hV) ≪≫ Cat.Hom.isoMk α ≪≫
          eqToIso (congrArg (fun F => F ≫ r'.toCatHom) hU.symm)).hom ≫
        Bicategory.whiskerRight (eqToHom hU ≫ θU.toCatHom₂ ≫ eqToHom hU'.symm) r'.toCatHom := by
  subst hU hU' hV hV'
  ext x
  simpa using congrArg (fun τ => τ.app x) h.symm

end HodgeAtoms.Stack
