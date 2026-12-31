module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The sections of the conormal module attached to an ordered ideal generators restrict along
an affine base change. -/
theorem conormalSection_pullback
    {C P X X' Y Y' : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    (j : X' ⟶ X) (a : X ⟶ P) [IsOpenImmersion a]
    (q : Y ⟶ X) (q' : Y' ⟶ X') (g : Y' ⟶ Y) (k : Y ⟶ C)
    (hcomm : g ≫ q = q' ≫ j)
    (sq : IsPullback k q i a)
    (sq' : IsPullback (g ≫ k) q' i (j ≫ a))
    (mk : 𝟙_ X.Modules ⟶ (pullback a).obj i.ker.sheaf)
    (mk' : 𝟙_ X'.Modules ⟶ (pullback (j ≫ a)).obj i.ker.sheaf)
    (hmk : mk' = (pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
      (pullbackComp j a).hom.app i.ker.sheaf) :
    let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅
        (pullback k).obj i.conormal.obj :=
      (pullbackComp q a).app i.ker.sheaf ≪≫
        (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫
        ((pullbackComp k i).app i.ker.sheaf).symm ≪≫
        (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
    let v' : (pullback q').obj ((pullback (j ≫ a)).obj i.ker.sheaf) ≅
        (pullback (g ≫ k)).obj i.conormal.obj :=
      (pullbackComp q' (j ≫ a)).app i.ker.sheaf ≪≫
        (pullbackCongr sq'.w.symm).app i.ker.sheaf ≪≫
        ((pullbackComp (g ≫ k) i).app i.ker.sheaf).symm ≪≫
        (pullback (g ≫ k)).mapIso i.conormalObjIsoPullbackKer.symm
    let m : 𝟙_ Y.Modules ⟶ (pullback k).obj i.conormal.obj :=
      (pullbackObjUnitIso q).inv ≫ (pullback q).map mk ≫ v.hom
    let m' : 𝟙_ Y'.Modules ⟶ (pullback (g ≫ k)).obj i.conormal.obj :=
      (pullbackObjUnitIso q').inv ≫ (pullback q').map mk' ≫ v'.hom
    m' = (pullbackObjUnitIso g).inv ≫ (pullback g).map m ≫
      (pullbackComp g k).hom.app i.conormal.obj := by
  have key (M : P.Modules)
      (mk₀ : 𝟙_ X.Modules ⟶ (pullback a).obj M)
      (mk₀' : 𝟙_ X'.Modules ⟶ (pullback (j ≫ a)).obj M)
      (hmk₀ : mk₀' = (pullbackObjUnitIso j).inv ≫ (pullback j).map mk₀ ≫
        (pullbackComp j a).hom.app M) :
      let v₀ : (pullback q).obj ((pullback a).obj M) ≅
          (pullback k).obj ((pullback i).obj M) :=
        (pullbackComp q a).app M ≪≫
          (pullbackCongr sq.w.symm).app M ≪≫
          ((pullbackComp k i).app M).symm
      let v₀' : (pullback q').obj ((pullback (j ≫ a)).obj M) ≅
          (pullback (g ≫ k)).obj ((pullback i).obj M) :=
        (pullbackComp q' (j ≫ a)).app M ≪≫
          (pullbackCongr sq'.w.symm).app M ≪≫
          ((pullbackComp (g ≫ k) i).app M).symm
      let m₀ : 𝟙_ Y.Modules ⟶ (pullback k).obj ((pullback i).obj M) :=
        (pullbackObjUnitIso q).inv ≫ (pullback q).map mk₀ ≫ v₀.hom
      let m₀' : 𝟙_ Y'.Modules ⟶ (pullback (g ≫ k)).obj ((pullback i).obj M) :=
        (pullbackObjUnitIso q').inv ≫ (pullback q').map mk₀' ≫ v₀'.hom
      m₀' = (pullbackObjUnitIso g).inv ≫ (pullback g).map m₀ ≫
        (pullbackComp g k).hom.app ((pullback i).obj M) := by
    dsimp only
    rw [hmk₀]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.map_comp,
      Category.assoc]
    have hcongr {A B Z : Scheme.{u}} (f : A ⟶ B) {r s : B ⟶ Z}
        (p : r = s) (N : Z.Modules) :
        (pullback f).map ((pullbackCongr p).hom.app N) ≫
            (pullbackComp f s).hom.app N =
          (pullbackComp f r).hom.app N ≫ eqToHom (by rw [p]) := by
      subst s
      simp [pullbackCongr]
    have h₁ := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
      g k i (k := g ≫ k) rfl M
    have hgi : (pullback g).map ((pullbackComp k i).inv.app M) ≫
          (pullbackComp g k).hom.app ((pullback i).obj M) =
        (pullbackComp g (k ≫ i)).hom.app M ≫
          (pullbackCongr (Category.assoc g k i).symm).hom.app M ≫
            (pullbackComp (g ≫ k) i).inv.app M := by
      rw [h₁]
      simp [pullbackCongr]
    rw [hgi]
    slice_rhs 5 6 => rw [hcongr g sq.w.symm M]
    slice_rhs 4 5 => rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app g q a M]
    slice_rhs 3 4 => rw [← Functor.comp_map, (pullbackComp g q).hom.naturality mk₀]
    slice_rhs 1 3 => rw [Scheme.Modules.pullbackObjUnitIso_inv_comp g q]
    slice_lhs 4 5 => rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app q' j a M]
    slice_lhs 3 4 => rw [← Functor.comp_map, (pullbackComp q' j).hom.naturality mk₀]
    slice_lhs 1 3 => rw [Scheme.Modules.pullbackObjUnitIso_inv_comp q' j]
    have hu2 : (pullbackObjUnitIso (q' ≫ j)).inv =
        (pullbackObjUnitIso (g ≫ q)).inv ≫
          (pullbackCongr hcomm).hom.app (𝟙_ X.Modules) := by
      have hc := Scheme.Modules.pullbackObjUnitIso_congr hcomm
      have hc' : (pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
          (pullbackObjUnitIso (g ≫ q)).hom =
          (pullbackObjUnitIso (q' ≫ j)).hom := by
        rw [← hc]
        calc (pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
              ((pullbackCongr hcomm).hom.app (𝟙_ X.Modules) ≫
                (pullbackObjUnitIso (q' ≫ j)).hom)
            = ((pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
                (pullbackCongr hcomm).hom.app (𝟙_ X.Modules)) ≫
                (pullbackObjUnitIso (q' ≫ j)).hom :=
                (Category.assoc _ _ _).symm
          _ = (pullbackObjUnitIso (q' ≫ j)).hom := by
                rw [Iso.inv_hom_id_app, Category.id_comp]
      have hcancel : (pullbackObjUnitIso (q' ≫ j)).hom ≫
          ((pullbackObjUnitIso (g ≫ q)).inv ≫
            (pullbackCongr hcomm).hom.app (𝟙_ X.Modules)) = 𝟙 _ := by
        rw [← hc']
        calc ((pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
              (pullbackObjUnitIso (g ≫ q)).hom) ≫
              ((pullbackObjUnitIso (g ≫ q)).inv ≫
                (pullbackCongr hcomm).hom.app (𝟙_ X.Modules))
            = (pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
                ((pullbackObjUnitIso (g ≫ q)).hom ≫
                  ((pullbackObjUnitIso (g ≫ q)).inv ≫
                    (pullbackCongr hcomm).hom.app (𝟙_ X.Modules))) :=
                Category.assoc _ _ _
          _ = (pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
                (((pullbackObjUnitIso (g ≫ q)).hom ≫
                  (pullbackObjUnitIso (g ≫ q)).inv) ≫
                  (pullbackCongr hcomm).hom.app (𝟙_ X.Modules)) := by
                  rw [Category.assoc]
          _ = (pullbackCongr hcomm).inv.app (𝟙_ X.Modules) ≫
                (pullbackCongr hcomm).hom.app (𝟙_ X.Modules) := by
                  rw [Iso.hom_inv_id, Category.id_comp]
          _ = 𝟙 _ := by
                  rw [Iso.inv_hom_id_app]
      symm
      calc ((pullbackObjUnitIso (g ≫ q)).inv ≫
            (pullbackCongr hcomm).hom.app (𝟙_ X.Modules))
          = (pullbackObjUnitIso (q' ≫ j)).inv ≫
              ((pullbackObjUnitIso (q' ≫ j)).hom ≫
                ((pullbackObjUnitIso (g ≫ q)).inv ≫
                  (pullbackCongr hcomm).hom.app (𝟙_ X.Modules))) := by
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = (pullbackObjUnitIso (q' ≫ j)).inv := by
              rw [hcancel, Category.comp_id]
    slice_lhs 1 1 => rw [hu2]
    slice_lhs 2 3 => rw [← (pullbackCongr hcomm).hom.naturality mk₀]
    slice_lhs 3 4 => rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hcomm a M]
    simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
    simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc]
  dsimp only
  have h := key i.ker.sheaf mk mk' hmk
  dsimp only at h
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp] at h ⊢
  have hι1 : ((pullback (g ≫ k)).mapIso
      (Scheme.Hom.conormalObjIsoPullbackKer i).symm).hom =
      (pullback (g ≫ k)).map i.conormalObjIsoPullbackKer.inv := rfl
  have hι2 : ((pullback k).mapIso
      (Scheme.Hom.conormalObjIsoPullbackKer i).symm).hom =
      (pullback k).map i.conormalObjIsoPullbackKer.inv := rfl
  rw [hι1, hι2]
  slice_rhs 7 8 => rw [← Functor.comp_map (pullback k) (pullback g)
      i.conormalObjIsoPullbackKer.inv,
    (pullbackComp g k).hom.naturality i.conormalObjIsoPullbackKer.inv]
  simp only [Category.assoc] at h ⊢
  slice_rhs 1 7 => rw [← h]
  simp only [Category.assoc]

end HodgeAtoms
