module

public import Mathlib.CategoryTheory.Category.Cat

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- In Cat, the pasted naturality isomorphism for two strong transformations whose
components have been identified with functors is obtained by transporting the pasting
of the original functor isomorphisms along the composite identifications. -/
theorem vcomp_naturality_conj
    {XU XV YU YV ZU ZV : Cat.{v', u'}}
    (r : XU ⥤ XV) (s : YU ⥤ YV) (t : ZU ⥤ ZV)
    {TU : XU ⟶ YU} {TV : XV ⟶ YV} {SU : YU ⟶ ZU} {SV : YV ⟶ ZV}
    {PU : XU ⥤ YU} {PV : XV ⥤ YV} {QU : YU ⥤ ZU} {QV : YV ⥤ ZV}
    (hU : TU = PU.toCatHom) (hV : TV = PV.toCatHom)
    (kU : SU = QU.toCatHom) (kV : SV = QV.toCatHom)
    (α : r ⋙ PV ≅ PU ⋙ s) (β : s ⋙ QV ≅ QU ⋙ t) :
    (Bicategory.associator r.toCatHom TV SV).inv ≫
      Bicategory.whiskerRight
        (eqToIso (congrArg (fun F => r.toCatHom ≫ F) hV) ≪≫ Cat.Hom.isoMk α ≪≫
          eqToIso (congrArg (fun F => F ≫ s.toCatHom) hU.symm)).hom SV ≫
      (Bicategory.associator TU s.toCatHom SV).hom ≫
      Bicategory.whiskerLeft TU
        (eqToIso (congrArg (fun F => s.toCatHom ≫ F) kV) ≪≫ Cat.Hom.isoMk β ≪≫
          eqToIso (congrArg (fun F => F ≫ t.toCatHom) kU.symm)).hom ≫
      (Bicategory.associator TU SU t.toCatHom).inv =
    (eqToIso (congrArg (fun F => r.toCatHom ≫ F) (congrArg₂ (· ≫ ·) hV kV)) ≪≫
      Cat.Hom.isoMk ((Functor.associator r PV QV).symm ≪≫ Functor.isoWhiskerRight α QV ≪≫
        Functor.associator PU s QV ≪≫ Functor.isoWhiskerLeft PU β ≪≫
        (Functor.associator PU QU t).symm) ≪≫
      eqToIso (congrArg (fun F => F ≫ t.toCatHom) (congrArg₂ (· ≫ ·) hU kU).symm)).hom := by
  subst hU hV kU kV
  ext x
  simp

end HodgeAtoms.Stack
