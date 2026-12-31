module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.fixed_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cancel
public section

open CategoryTheory Opposite Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w w' v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace HodgeAtoms.Stack
open AlgebraicGeometry
variable {F P H Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- A strictly commuting model with a vertically marked base gives the
prescribed neutral square and identifies its projected components. -/
theorem mixedSquareStrictModel {S : Scheme.{0}}
    (hP : IsGroupoidValued P) (hH : IsGroupoidValued H) (hY : IsGroupoidValued Y)
    (q : P ⟶ H) (p : F ⟶ Y)
    (k : F ⟶ P) (t : Y ⟶ H)
    {TF : Type u₅} {TP : Type u₆} {TH : Type u₇}
    [Category.{v₅} TF] [Category.{v₆} TP] [Category.{v₇} TH]
    {K' : TF ⥤ TP} {Q' : TP ⥤ TH} {p' : TF ⥤ Over S} {t' : Over S ⥤ TH}
    (cF : F.CoGrothendieck ⥤ TF) (cP : P.CoGrothendieck ⥤ TP)
    (cH : H.CoGrothendieck ⥤ TH) (cY : Y.CoGrothendieck ⥤ Over S)
    [cF.IsEquivalence] [cP.IsEquivalence] [cH.IsEquivalence] [cY.IsEquivalence]
    (eQ : CoGrothendieck.map q ⋙ cH ≅ cP ⋙ Q')
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ p')
    (eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K')
    (et : CoGrothendieck.map t ⋙ cH ≅ cY ⋙ t')
    (ε : K' ⋙ Q' = p' ⋙ t')
    (hep : ∀ x, ∃ h, (Over.forget S).map (ep.hom.app x) = eqToHom h)
    (full : ∀ {x y : TF} (n : K'.obj x ⟶ K'.obj y) (g : p'.obj x ⟶ p'.obj y),
      Q'.map n ≫ eqToHom (Functor.congr_obj ε y) = eqToHom (Functor.congr_obj ε x) ≫ t'.map g →
        ∃! h : x ⟶ y, p'.map h = g ∧ K'.map h = n)
    (ess : ∀ (y : TP) (c : Over S) (ζ : Q'.obj y ≅ t'.obj c),
      ∃ (z : TF) (hz : p'.obj z = c) (i : y ≅ K'.obj z),
        Q'.map i.hom ≫ eqToHom (Functor.congr_obj ε z) ≫ t'.map (eqToHom hz) = ζ.hom) :
    ∃ sq : TwoCartesianSquareAt q t k p, ∀ x : F.CoGrothendieck,
      ∃ h : p'.obj (cF.obj x) = cY.obj ((CoGrothendieck.map p).obj x),
        eQ.inv.app ((CoGrothendieck.map k).obj x) ≫
          cH.map (totalModificationComponent sq.comm x).hom ≫ et.hom.app ((CoGrothendieck.map p).obj x) =
        Q'.map (eK.hom.app x) ≫ eqToHom (Functor.congr_obj ε (cF.obj x)) ≫ t'.map (eqToHom h) := by
  refine (exists_twoCartesianSquareAt_fixed hP hH hY q p k t cF cP cH cY eQ ep eK et (eqToIso ε)
    ?_ ?_).elim fun sq hs => ⟨sq, fun x => ?_⟩
  · intro x y n g h
    simp only [eqToIso.hom, eqToHom_app] at h
    obtain ⟨l,hl,hu⟩ := full n g h
    exact ⟨l,hl.symm,fun m hm => hu m hm.symm⟩
  · intro y c ζ
    obtain ⟨z,hz,i,hi⟩ := ess y c ζ
    subst c
    refine ⟨z,i,Iso.refl _,?_⟩
    simp only [eqToIso.hom, eqToHom_app, Iso.refl_hom, eqToHom_refl, t'.map_id, Category.comp_id] at hi ⊢
    exact (congrArg (Q'.map i.hom ≫ ·) (Category.comp_id (eqToHom (Functor.congr_obj ε z))).symm).trans hi
  · obtain ⟨h,hh⟩ := mixedOverInvTransport (ep.app x) (hep x)
    exact ⟨h,mixedSquareCancel (eQ.app _) t' p' ε (cF.obj x) (et.app _)
      (Q'.map (eK.hom.app x)) (ep.inv.app x) h hh _ (hs x)⟩
end HodgeAtoms.Stack
