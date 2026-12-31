module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace HodgeAtoms

/-- Paste the three comparison squares for a cocycle. The six maps on
each side are independent parameters so the vertex equalities can be
eliminated before doing any categorical calculation. -/
theorem pullbackCocycleSquares {X Y V W : Scheme} (j : Y ⟶ X) (k : W ⟶ V)
    (E : X.Modules)
    (a b c d e f : V ⟶ X) (a' b' c' d' e' f' : W ⟶ Y)
    (ha : a = c) (hd : d = e) (hb : b = f)
    (ha' : a' = c') (hd' : d' = e') (hb' : b' = f')
    (sa : CommSq a' k j a) (sb : CommSq b' k j b)
    (sc : CommSq c' k j c) (sd : CommSq d' k j d)
    (se : CommSq e' k j e) (sf : CommSq f' k j f)
    (M : (pullback a).obj E ⟶ (pullback b).obj E)
    (B : (pullback c).obj E ⟶ (pullback d).obj E)
    (R : (pullback e).obj E ⟶ (pullback f).obj E)
    (M' : (pullback a').obj ((pullback j).obj E) ⟶ (pullback b').obj ((pullback j).obj E))
    (B' : (pullback c').obj ((pullback j).obj E) ⟶ (pullback d').obj ((pullback j).obj E))
    (R' : (pullback e').obj ((pullback j).obj E) ⟶ (pullback f').obj ((pullback j).obj E))
    (hm : M' ≫ (pullbackCompIsoOfCommSq sb).hom.app E =
      (pullbackCompIsoOfCommSq sa).hom.app E ≫ (pullback k).map M)
    (hB : B' ≫ (pullbackCompIsoOfCommSq sd).hom.app E =
      (pullbackCompIsoOfCommSq sc).hom.app E ≫ (pullback k).map B)
    (hr : R' ≫ (pullbackCompIsoOfCommSq sf).hom.app E =
      (pullbackCompIsoOfCommSq se).hom.app E ≫ (pullback k).map R)
    (hc : M ≫ (pullbackCongr hb).hom.app E =
      (pullbackCongr ha).hom.app E ≫ B ≫ (pullbackCongr hd).hom.app E ≫ R) :
    M' ≫ (pullbackCongr hb').hom.app ((pullback j).obj E) =
      (pullbackCongr ha').hom.app ((pullback j).obj E) ≫ B' ≫
      (pullbackCongr hd').hom.app ((pullback j).obj E) ≫ R' := by
  subst c e f c' e' f'
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.id_comp] at hc ⊢
  rw [← cancel_mono ((pullbackCompIsoOfCommSq sb).hom.app E), hm,
    hc, Functor.map_comp, Category.assoc, hr, reassoc_of% hB]

end HodgeAtoms
