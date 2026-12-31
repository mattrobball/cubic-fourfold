module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import all TauCeti.AlgebraicGeometry.LineBundle.Pullback
public section

open CategoryTheory _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pullback comparison for the trivial invertible sheaf is the module pullback unit
comparison, conjugated by the canonical identifications of the trivial sheaf with the module unit. -/
@[blueprint "pullbackTrivialObjIso_eq_unitIso"]
theorem pullbackTrivialObjIso_eq_unitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    InvertibleSheaf.pullbackTrivialObjIso f =
      (Scheme.Modules.pullback f).mapIso (InvertibleSheaf.trivialObjIsoUnit Y) ≪≫
        Scheme.Modules.pullbackObjUnitIso f ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm := by
  rfl

/-- The trivial-sheaf pullback comparisons are coherent with composition of scheme morphisms. -/
@[blueprint "pullbackTrivialObjIso_comp"]
theorem pullbackTrivialObjIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app (InvertibleSheaf.trivial Z).obj ≫
        (Scheme.Modules.pullback f).map (InvertibleSheaf.pullbackTrivialObjIso g).hom ≫
        (InvertibleSheaf.pullbackTrivialObjIso f).hom =
      (InvertibleSheaf.pullbackTrivialObjIso (f ≫ g)).hom := by
  simp only [InvertibleSheaf.pullbackTrivialObjIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.map_comp]
  rw [← Scheme.Modules.pullbackObjUnitIso_comp f g]
  have hNat := (Scheme.Modules.pullbackComp f g).inv.naturality
    (InvertibleSheaf.trivialObjIsoUnit Z).hom
  have hNat' :
      (Scheme.Modules.pullback (f ≫ g)).map (InvertibleSheaf.trivialObjIsoUnit Z).hom ≫
          (Scheme.Modules.pullbackComp f g).inv.app (MonoidalCategoryStruct.tensorUnit Z.Modules) =
        (Scheme.Modules.pullbackComp f g).inv.app (InvertibleSheaf.trivial Z).obj ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullback g).map (InvertibleSheaf.trivialObjIsoUnit Z).hom) := by
    simpa only [Functor.comp_map] using hNat
  simp only [← Category.assoc]
  rw [← hNat']
  have hcancel :
      (Scheme.Modules.pullback f).map (InvertibleSheaf.trivialObjIsoUnit Y).inv ≫
          (Scheme.Modules.pullback f).map (InvertibleSheaf.trivialObjIsoUnit Y).hom = 𝟙 _ := by
    simpa only [Functor.mapIso_inv, Functor.mapIso_hom] using
      (Iso.inv_hom_id ((Scheme.Modules.pullback f).mapIso
        (InvertibleSheaf.trivialObjIsoUnit Y)))
  simp only [Category.assoc, hcancel, Category.id_comp]

end HodgeAtoms.Stack
