module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace HodgeAtoms

/-- Transport a unit equation across a comparison square by identifying
the four endomorphisms of schemes with identity maps. -/
theorem pullbackUnitSquare {X Y : Scheme} (j : Y ⟶ X) (E : X.Modules)
    (a b : X ⟶ X) (c d : Y ⟶ Y)
    (ha : a = 𝟙 X) (hb : b = 𝟙 X) (hc : c = 𝟙 Y) (hd : d = 𝟙 Y)
    (sa : CommSq c j j a) (sb : CommSq d j j b)
    (M : (pullback a).obj E ⟶ (pullback b).obj E)
    (N : (pullback c).obj ((pullback j).obj E) ⟶ (pullback d).obj ((pullback j).obj E))
    (hs : N ≫ (pullbackCompIsoOfCommSq sb).hom.app E =
      (pullbackCompIsoOfCommSq sa).hom.app E ≫ (pullback j).map M)
    (hu : (pullbackId X).inv.app E ≫ (pullbackCongr ha.symm).hom.app E ≫
      M ≫ (pullbackCongr hb).hom.app E ≫ (pullbackId X).hom.app E = 𝟙 E) :
    (pullbackId Y).inv.app ((pullback j).obj E) ≫
      (pullbackCongr hc.symm).hom.app ((pullback j).obj E) ≫ N ≫
      (pullbackCongr hd).hom.app ((pullback j).obj E) ≫
      (pullbackId Y).hom.app ((pullback j).obj E) = 𝟙 ((pullback j).obj E) := by
  subst a b c d
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp] at hu ⊢
  have hM : M = 𝟙 _ := by
    rw [← cancel_epi ((pullbackId X).inv.app E), ← cancel_mono ((pullbackId X).hom.app E),
      Category.assoc, hu, Category.comp_id]
    exact (Iso.inv_hom_id_app (pullbackId X) E).symm
  have hN : N = 𝟙 _ := by
    rw [← cancel_mono ((pullbackCompIsoOfCommSq sb).hom.app E), hs, hM,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id ((pullbackCompIsoOfCommSq sa).hom.app E)).trans
      (Category.id_comp ((pullbackCompIsoOfCommSq sb).hom.app E)).symm
  rw [hN, Category.id_comp]
  exact Iso.inv_hom_id_app (pullbackId Y) ((pullback j).obj E)

end HodgeAtoms
