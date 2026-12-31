module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.idealPullbackSheafHom_comp"]
theorem idealPullbackSheafHom_comp {B A D : Scheme.{u}} (J : D.IdealSheafData)
    (g : A ⟶ D) (r : B ⟶ A) :
    (Scheme.Modules.pullbackComp r g).inv.app J.sheaf ≫
        (Scheme.Modules.pullback r).map (J.pullbackSheafHom g) ≫
          (J.comap g).pullbackSheafHom r =
      J.pullbackSheafHom (r ≫ g) ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf (J.comap_comp r g)) := by
  have hι : ∀ {Y : Scheme.{u}} {I I' : Y.IdealSheafData} (h : I = I'),
      eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ I'.sheafι = I.sheafι := by
    intro Y I I' h
    cases h
    exact Category.id_comp _
  apply (cancel_mono (((J.comap g).comap r).sheafι)).mp
  calc (((Scheme.Modules.pullbackComp r g).inv.app J.sheaf ≫
          (Scheme.Modules.pullback r).map (J.pullbackSheafHom g) ≫
            (J.comap g).pullbackSheafHom r) ≫ ((J.comap g).comap r).sheafι)
      = (Scheme.Modules.pullbackComp r g).inv.app J.sheaf ≫
          (Scheme.Modules.pullback r).map
            (J.pullbackSheafHom g ≫ (J.comap g).sheafι) ≫
            (Scheme.Modules.pullbackObjUnitIso r).hom := by
        simp only [Category.assoc, Scheme.IdealSheafData.pullbackSheafHom_sheafι,
          ← Functor.map_comp_assoc]
    _ = (Scheme.Modules.pullback (r ≫ g)).map J.sheafι ≫
          (Scheme.Modules.pullbackComp r g).inv.app _ ≫
            (Scheme.Modules.pullback r).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
            (Scheme.Modules.pullbackObjUnitIso r).hom := by
        rw [Scheme.IdealSheafData.pullbackSheafHom_sheafι, Functor.map_comp]
        have hnat := (Scheme.Modules.pullbackComp r g).inv.naturality J.sheafι
        simp only [Functor.comp_map] at hnat
        simp only [← Category.assoc]
        rw [← hnat]
    _ = (Scheme.Modules.pullback (r ≫ g)).map J.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso (r ≫ g)).hom := by
        exact congrArg (fun t => (Scheme.Modules.pullback (r ≫ g)).map J.sheafι ≫ t)
          (Scheme.Modules.pullbackObjUnitIso_comp r g)
    _ = (J.pullbackSheafHom (r ≫ g) ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf (J.comap_comp r g))) ≫
          ((J.comap g).comap r).sheafι := by
        rw [Category.assoc, hι (J.comap_comp r g),
          Scheme.IdealSheafData.pullbackSheafHom_sheafι]

end HodgeAtoms
