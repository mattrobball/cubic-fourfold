module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import all TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import all TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Slice pullback is the composite of the two equivalences with pullback along the
restricted morphism. -/
theorem pullbackOver_eq {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} :
    Scheme.Modules.pullbackOver f U =
      (Scheme.Modules.overEquiv U).functor ⋙ Scheme.Modules.pullback (f ∣_ U) ⋙ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).inverse := by rfl
/-- Conjugation by the equivalence counit identifies the functor map of an inverse map. -/
theorem counitConjInvMap {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} :
     ∀ {P Q : (f ⁻¹ᵁ U).toScheme.Modules} (θ : P ⟶ Q),
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
          ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).inverse.map θ) =
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app _ ≫ θ ≫
          (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app _ := by
    intro P Q θ
    have hnat : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
          ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).inverse.map θ) ≫
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app Q =
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app P ≫ θ :=
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.naturality θ
    rw [← cancel_mono ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app Q), hnat]
    simp [Category.assoc]
/-- The inverse coordinate isomorphism of the pulled-back trivialization. -/
theorem pullbackTrivializationCoordinateIso_inv_eq {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
     (Scheme.Modules.trivializationCoordinateIso
        ((Scheme.Modules.pullback f).obj N) (    (TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
      ((Scheme.Modules.pullbackOverUnitIso f U).trans
        (((Scheme.Modules.pullbackOver f U).mapIso
          (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
          (((Scheme.Modules.pullbackOver f U).mapIso t).trans
            (Scheme.Modules.pullbackOverObjIso f U N)))))).inv =
      (Scheme.Modules.pullbackOverUnitIso f U).hom ≫
        (Scheme.Modules.pullbackOver f U).map
          (Scheme.Modules.trivializationCoordinateIso N t).inv ≫
        (Scheme.Modules.pullbackOverObjIso f U N).hom := by
  set t' : SheafOfModules.free (R := Y.ringCatSheaf.over (f ⁻¹ᵁ U)) PUnit ≅
      ((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U) :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
      ((Scheme.Modules.pullbackOverUnitIso f U).trans
        (((Scheme.Modules.pullbackOver f U).mapIso
          (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
          (((Scheme.Modules.pullbackOver f U).mapIso t).trans
            (Scheme.Modules.pullbackOverObjIso f U N)))) with ht'
  have hcoord : ∀ {Z : Scheme.{u}} (M : Z.Modules) {W : Z.Opens}
      (e : SheafOfModules.free (R := Z.ringCatSheaf.over W) PUnit ≅ M.over W),
      Scheme.Modules.trivializationCoordinateIso M e =
        e.symm ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit _ := by
    intro Z M W e
    rfl
  have e1 : (Scheme.Modules.trivializationCoordinateIso
        ((Scheme.Modules.pullback f).obj N) t').inv =
      (TauCeti.SheafOfModules.freePUnitIsoUnit
        (Y.ringCatSheaf.over (f ⁻¹ᵁ U))).inv ≫ t'.hom := by
    rw [hcoord]
    simp only [Iso.trans_inv, Iso.symm_inv]
  have e2 : t'.hom =
      (TauCeti.SheafOfModules.freePUnitIsoUnit
          (Y.ringCatSheaf.over (f ⁻¹ᵁ U))).hom ≫
        (Scheme.Modules.pullbackOverUnitIso f U).hom ≫
        (Scheme.Modules.pullbackOver f U).map
          (TauCeti.SheafOfModules.freePUnitIsoUnit
            (X.ringCatSheaf.over U)).inv ≫
        (Scheme.Modules.pullbackOver f U).map t.hom ≫
        (Scheme.Modules.pullbackOverObjIso f U N).hom := by
    rw [ht']
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom]
  have e3 : (Scheme.Modules.trivializationCoordinateIso N t).inv =
      (TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U)).inv ≫ t.hom := by
    rw [hcoord]
    simp only [Iso.trans_inv, Iso.symm_inv]
  rw [e1, e2, e3, Functor.map_comp]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
/-- The functor map of the unit comparison for slice pullback. -/
theorem pullbackOverUnitIso_map_eq {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} :
    (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.pullbackOverUnitIso f U).hom =
    eqToHom (congrArg (fun G => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U))) ⟶
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (G.obj (SheafOfModules.unit (X.ringCatSheaf.over U)))) (pullbackOver_eq f).symm)
      ((Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app _) := by
  have hψhom : (Scheme.Modules.pullbackOverUnitIso f U).hom =
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.hom.app
          (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U))) ≫
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).inverse.map
          (Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv := rfl
  have htri : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
        ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.hom.app
          (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U)))) ≫
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app
        (𝟙_ (f ⁻¹ᵁ U).toScheme.Modules) = 𝟙 _ := by
    have h : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
          ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.hom.app
            (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U)))) ≫
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app
          ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj
            (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U)))) = 𝟙 _ := by
      simp
    exact h
  exact (congrArg (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map hψhom).trans
    ((Functor.map_comp _ _ _).trans
      ((congrArg _ (counitConjInvMap f _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun φ : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj
                (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U))) ⟶
              𝟙_ (f ⁻¹ᵁ U).toScheme.Modules => φ ≫
            ((Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫
              (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app
                ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules)))) htri).trans
            (Category.id_comp _)))))
/-- The functor map of the object comparison for slice pullback. -/
theorem pullbackOverObjIso_map_eq {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules} :
    (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.pullbackOverObjIso f U N).hom =
    eqToHom (congrArg (fun G => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (G.obj (N.over U)) ⟶
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U)))
      (pullbackOver_eq f).symm)
      ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app _ ≫ (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm)).inv) := by
  set B : (((SheafOfModules.overFunctor Y.ringCatSheaf (f ⁻¹ᵁ U) ⋙ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor).obj ((Scheme.Modules.pullback f).obj N)) ≅ ((Scheme.Modules.pullback (f ∣_ U)).obj (((SheafOfModules.overFunctor X.ringCatSheaf U) ⋙ (Scheme.Modules.overEquiv U).functor).obj N))) := ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm) with hBdef
  have hobjhom : (Scheme.Modules.pullbackOverObjIso f U N).hom =
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).inverse.map
          (B.inv) ≫
        ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.app
          (((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U))).inv := rfl
  have htri2 : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app
        (((SheafOfModules.overFunctor Y.ringCatSheaf (f ⁻¹ᵁ U)) ⋙
          (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor).obj
          ((Scheme.Modules.pullback f).obj N)) ≫
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
        ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.inv.app
          (((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U))) = 𝟙 _ := by
    have h : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app
          ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj
            (((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U))) ≫
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
          ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.inv.app
            (((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U))) = 𝟙 _ := by
      simp
    exact h
  exact (congrArg (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map hobjhom).trans
    ((Functor.map_comp _ _ _).trans
      ((congrArg (fun φ => φ ≫
          (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
            (((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).unitIso.app (((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U))).inv))
          (counitConjInvMap f B.inv)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun φ => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app
                ((Scheme.Modules.pullback (f ∣_ U)).obj
                  (((SheafOfModules.overFunctor X.ringCatSheaf U) ⋙
                    (Scheme.Modules.overEquiv U).functor).obj N)) ≫ φ)
              (Category.assoc _ _ _)).trans
            ((congrArg (fun φ => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app
                  ((Scheme.Modules.pullback (f ∣_ U)).obj
                    (((SheafOfModules.overFunctor X.ringCatSheaf U) ⋙
                      (Scheme.Modules.overEquiv U).functor).obj N)) ≫ B.inv ≫ φ)
                htri2).trans
              (congrArg (fun φ => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app
                    ((Scheme.Modules.pullback (f ∣_ U)).obj
                      (((SheafOfModules.overFunctor X.ringCatSheaf U) ⋙
                        (Scheme.Modules.overEquiv U).functor).obj N)) ≫ φ)
                (Category.comp_id _)))))))
/-- Precomposing with the counit inverse and counit at an object is the identity, for a
general equivalence. -/
theorem counitInvHomCompGen {C D : Type*} [Category C] [Category D] (E : C ≌ D) {P Q : D}
    (φ : P ⟶ Q) :
    E.counitIso.inv.app P ≫ E.counitIso.hom.app P ≫ φ = φ := by
  rw [← Category.assoc, Iso.inv_hom_id_app E.counitIso P]
  exact Category.id_comp φ

/-- Two successive counit inverse and counit pairs around a composite cancel. -/
theorem counitCancel {C D : Type*} [Category C] [Category D] (E : C ≌ D) {P Q R S : D}
    (θ : P ⟶ Q) (φ : Q ⟶ R) (ψ : R ⟶ S) :
    θ ≫ E.counitIso.inv.app Q ≫ E.counitIso.hom.app Q ≫ φ ≫
        E.counitIso.inv.app R ≫ E.counitIso.hom.app R ≫ ψ =
      θ ≫ φ ≫ ψ :=
  (congrArg (fun φ' => θ ≫ φ') (counitInvHomCompGen E (φ ≫ E.counitIso.inv.app R ≫
    E.counitIso.hom.app R ≫ ψ))).trans
    (congrArg (fun ψ' => θ ≫ φ ≫ ψ') (counitInvHomCompGen E ψ))

/-- Counit cancellation inside a composite starting with an identity morphism. -/
theorem counitCancelComp {C D : Type*} [Category C] [Category D] (E : C ≌ D) {P Q R S T : D}
    (θ : P ⟶ Q) (φ : Q ⟶ R) (ψ : R ⟶ S) (χ : S ⟶ T) :
    (𝟙 P ≫ ((θ ≫ E.counitIso.inv.app Q) ≫ ((E.counitIso.hom.app Q ≫ φ ≫
        E.counitIso.inv.app R) ≫ (E.counitIso.hom.app R ≫ ψ)))) ≫ χ =
      θ ≫ φ ≫ ψ ≫ χ :=
  by
    simp only [Category.assoc]
    rw [counitCancel E θ φ (ψ ≫ χ), Category.id_comp]

/-- The functor map of a slice pullback map, through the counit, transported along the
slice pullback functor equality. -/
theorem pullbackOver_map_coordInv_eq2 {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
        ((Scheme.Modules.pullbackOver f U).map
          (Scheme.Modules.trivializationCoordinateIso N t).inv) =
    eqToHom (congrArg (fun G => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj
          (G.obj (SheafOfModules.unit (X.ringCatSheaf.over U))) ⟶
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (G.obj (N.over U)))
      (pullbackOver_eq f).symm)
      ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app
          ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules)) ≫
        (Scheme.Modules.pullback (f ∣_ U)).map
          ((Scheme.Modules.overEquiv U).functor.map
            (Scheme.Modules.trivializationCoordinateIso N t).inv) ≫
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app _) := by
  have hFmap0 : (Scheme.Modules.pullbackOver f U).map
        (Scheme.Modules.trivializationCoordinateIso N t).inv =
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).inverse.map
        ((Scheme.Modules.pullback (f ∣_ U)).map
          ((Scheme.Modules.overEquiv U).functor.map
            (Scheme.Modules.trivializationCoordinateIso N t).inv)) := by
    rfl
  exact (congrArg (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map hFmap0).trans
    (counitConjInvMap f _)
/-- The transported pulled-back coordinate inverse, after counit cancellation. -/
theorem pullbackOverMapMuPrimeInv_eq {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
     ((eqToHom (rfl : (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf :
          (f ⁻¹ᵁ U).toScheme.Modules) =
        (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj
          (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U)))) ≫
      (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
        (Scheme.Modules.trivializationCoordinateIso
          ((Scheme.Modules.pullback f).obj N) (    (TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
      ((Scheme.Modules.pullbackOverUnitIso f U).trans
        (((Scheme.Modules.pullbackOver f U).mapIso
          (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
          (((Scheme.Modules.pullbackOver f U).mapIso t).trans
            (Scheme.Modules.pullbackOverObjIso f U N)))))).inv) ≫
    ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
      ((Scheme.Modules.pullback f).obj N)).hom) =
    (Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫
      (Scheme.Modules.pullback (f ∣_ U)).map
        ((Scheme.Modules.overEquiv U).functor.map
          (Scheme.Modules.trivializationCoordinateIso N t).inv) ≫
      (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm)).inv ≫
      ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
        ((Scheme.Modules.pullback f).obj N)).hom := by
  set B : (((SheafOfModules.overFunctor Y.ringCatSheaf (f ⁻¹ᵁ U)) ⋙ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor).obj ((Scheme.Modules.pullback f).obj N) ≅ ((Scheme.Modules.pullback (f ∣_ U)).obj (((SheafOfModules.overFunctor X.ringCatSheaf U) ⋙ (Scheme.Modules.overEquiv U).functor).obj N))) := ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm) with hBdef
  have hInner : (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.trivializationCoordinateIso ((Scheme.Modules.pullback f).obj N) (    (TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
      ((Scheme.Modules.pullbackOverUnitIso f U).trans
        (((Scheme.Modules.pullbackOver f U).mapIso
          (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
          (((Scheme.Modules.pullbackOver f U).mapIso t).trans
            (Scheme.Modules.pullbackOverObjIso f U N)))))).inv =
        ((Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules))) ≫ (((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules)) ≫ (Scheme.Modules.pullback (f ∣_ U)).map ((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv) ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app ((Scheme.Modules.pullback (f ∣_ U)).obj ((Scheme.Modules.overEquiv U).functor.obj (N.over U)))) ≫ ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app ((Scheme.Modules.pullback (f ∣_ U)).obj ((Scheme.Modules.overEquiv U).functor.obj (N.over U))) ≫ (B).inv)) :=
(congrArg (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (pullbackTrivializationCoordinateIso_inv_eq f t)).trans
    ((Functor.map_comp _ _ _).trans
      ((congrArg (fun φ => (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.pullbackOverUnitIso f U).hom ≫ φ) (Functor.map_comp _ _ _)).trans
        ((congrArg (fun φ => φ ≫ ((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map ((Scheme.Modules.pullbackOver f U).map (Scheme.Modules.trivializationCoordinateIso N t).inv) ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.pullbackOverObjIso f U N).hom)) (pullbackOverUnitIso_map_eq f)).trans
          ((congrArg (fun φ => ((Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules))) ≫ (φ ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.pullbackOverObjIso f U N).hom)) (pullbackOver_map_coordInv_eq2 f t)).trans
            (congrArg (fun φ => ((Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules))) ≫ (((Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.hom.app ((Scheme.Modules.pullback (f ∣_ U)).obj (𝟙_ U.toScheme.Modules)) ≫ (Scheme.Modules.pullback (f ∣_ U)).map ((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv) ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).counitIso.inv.app ((Scheme.Modules.pullback (f ∣_ U)).obj ((Scheme.Modules.overEquiv U).functor.obj (N.over U)))) ≫ φ)) (pullbackOverObjIso_map_eq f))))))
  exact (congrArg (fun φ => (φ ≫ (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map (Scheme.Modules.trivializationCoordinateIso ((Scheme.Modules.pullback f).obj N) (    (TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
      ((Scheme.Modules.pullbackOverUnitIso f U).trans
        (((Scheme.Modules.pullbackOver f U).mapIso
          (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
          (((Scheme.Modules.pullbackOver f U).mapIso t).trans
            (Scheme.Modules.pullbackOverObjIso f U N)))))).inv) ≫ ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).hom) (eqToHom_refl _ rfl)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun φ => 𝟙 _ ≫ (φ ≫ ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).hom)) hInner).trans
        ((Category.assoc _ _ _).symm.trans
          (counitCancelComp (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)) (Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ((Scheme.Modules.pullback (f ∣_ U)).map ((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv)) B.inv ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).hom))))

/-- The inverse of the slice pullback comparison isomorphism, expanded. -/
theorem pullbackOverBigIso_inv_eq {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules} :
    ((((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm)).inv) =
    (Scheme.Modules.pullback (f ∣_ U)).map ((Scheme.Modules.overFunctorEquiv U).app N).hom ≫
      (Scheme.Modules.pullback (f ∣_ U)).map (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).hom) ≫
      ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).inv.app N ≫
      (((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).inv ≫
      (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N))).inv := by
  have hcomp : ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).app N =
      (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
        (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
        ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm := by
    rfl
  have hmid : ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) =
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N)) ≪≫
        ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).app N ≪≫
        (Scheme.Modules.pullback (f ∣_ U)).mapIso ((((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N)).symm) := by
    rw [hcomp]
    simp only [Iso.trans_assoc]
  rw [hmid]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Iso.app_inv, Category.assoc]

/-- The restriction comparison sends a restricted section to its pullback by sections. -/
theorem restrictTopIsoHomApp {Z : Scheme.{u}} (W : Z.Opens) (M : Z.Modules) (s : Γ(M, W)) :
    (((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app M).app ⊤)
        ((M.restrictAppTopIso W).inv s) =
      W.ι.pullbackSectionsLE M W ⊤ (by simp) s := by
  rw [Scheme.Modules.restrictAppTopIso_inv]
  simp only [ConcreteCategory.comp_apply]
  rw [Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv]
  exact Scheme.Hom.pullbackSectionsLE_map W.ι M W ⊤ (by simp) (eqToHom W.ι_image_top) (by simp) s

/-- The inverse unit comparison followed by a pulled-back morphism sends 1 to the pulled-back section. -/
theorem pullbackObjUnitIso_inv_map_app {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    (((Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv ≫
        (Scheme.Modules.pullback (f ∣_ U)).map ((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv)).app ⊤)
        (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤)) =
      (f ∣_ U).pullbackSections ((Scheme.Modules.overEquiv U).functor.obj (N.over U)) ⊤ (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤))) := by
  have hcomp := congrArg (fun φ => φ (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤)))
    (Scheme.Modules.Hom.comp_app (Scheme.Modules.pullbackObjUnitIso (f ∣_ U)).inv
      ((Scheme.Modules.pullback (f ∣_ U)).map
        ((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv)))
  exact (ConcreteCategory.comp_apply _ _ _).trans
    ((congrArg _ (Scheme.Hom.pullbackObjUnitIso_inv_app_one _)).trans
      (Scheme.Hom.pullbackSections_naturality _ _ _ _ _))

/-- The restriction comparison applied to the mapped coordinate inverse section. -/
theorem overFunctorEquiv_hom_app_mapCoordInv {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    (((Scheme.Modules.overFunctorEquiv U).app N).hom.app ⊤) (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤))) =
      (N.restrictAppTopIso U).inv (Scheme.Modules.trivializationGenerator N t) := by
  have evalU : ∀ {Z : Scheme.{u}} (W : Z.Opens) (M : Z.Modules)
      (hUnit : (SheafOfModules.unit (W.toScheme.ringCatSheaf) : W.toScheme.Modules) =
        (Scheme.Modules.overEquiv W).functor.obj
          (SheafOfModules.unit (Z.ringCatSheaf.over W)))
      (α : SheafOfModules.unit (Z.ringCatSheaf.over W) ⟶ M.over W),
      (M.restrictAppTopIso W).hom
        ((((eqToHom hUnit ≫ (Scheme.Modules.overEquiv W).functor.map α) ≫
            ((Scheme.Modules.overFunctorEquiv W).app M).hom).val.app (op ⊤))
          (1 : Γ(W.toScheme, ⊤))) =
      (α.val.app (op (Over.mk (𝟙 W)))) (1 : Γ(Z, W)) := by
    intro Z W M hUnit α
    rw [Scheme.Modules.restrictAppTopIso_hom]
    let topOver : Over W := (TopologicalSpace.Opens.overEquivalence W).symm.functor.obj ⊤
    let fOver : Over.mk (𝟙 W) ⟶ topOver :=
      Over.homMk (eqToHom W.ι_image_top.symm) (Subsingleton.elim _ _)
    have hnat := (ConcreteCategory.congr_hom (α.val.naturality fOver.op)
      (1 : Γ(Z, W.ι ''ᵁ ⊤))).symm
    change M.presheaf.map (eqToHom W.ι_image_top.symm).op
        ((α.val.app (op topOver)) (1 : Γ(Z, W.ι ''ᵁ ⊤))) =
      (α.val.app (op (Over.mk (𝟙 W))))
        (Z.presheaf.map (eqToHom W.ι_image_top.symm).op 1) at hnat
    rw [map_one] at hnat
    exact hnat

  have hgen : ∀ {Z : Scheme.{u}} (M : Z.Modules) {W : Z.Opens}
      (e : SheafOfModules.free (R := Z.ringCatSheaf.over W) PUnit ≅ M.over W),
      Scheme.Modules.trivializationGenerator M e =
        ((Scheme.Modules.trivializationCoordinateIso M e).inv).val.app
          (op (Over.mk (𝟙 W))) (1 : Γ(Z, W)) := by
    intro Z M W e
    rfl
  have hseq : (Scheme.Modules.Hom.app (((eqToHom (rfl : (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) =
        (Scheme.Modules.overEquiv U).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U))) ≫
      (Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv) ≫ ((Scheme.Modules.overFunctorEquiv U).app N).hom)) ⊤) (1 : Γ(U.toScheme, ⊤)) =
      (((Scheme.Modules.overFunctorEquiv U).app N).hom.app ⊤) (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤))) := by
    have heq1 : (Scheme.Modules.Hom.app (eqToHom (rfl : (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) =
        (Scheme.Modules.overEquiv U).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U)))) ⊤)
        (1 : Γ(U.toScheme, ⊤)) = (1 : Γ(U.toScheme, ⊤)) := rfl
    have hsplitGen : ∀ {Z : Scheme.{u}} {A B C : Z.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Γ(A, ⊤)),
        (φ ≫ ψ).app ⊤ x = ψ.app ⊤ (φ.app ⊤ x) :=
      fun φ ψ x => (congrArg (fun θ => θ x) (Scheme.Modules.Hom.comp_app φ ψ)).trans
        (ConcreteCategory.comp_apply _ _ _)
    have hcong : ∀ {Z : Scheme.{u}} {B C : Z.Modules} (ψ : B ⟶ C) {x y : Γ(B, ⊤)}, x = y → ψ.app ⊤ x = ψ.app ⊤ y :=
      by intro Z B C ψ x y h; exact congrArg _ h
    refine (hsplitGen _ _ _).trans ?_
    refine (hcong _ (hsplitGen _ _ _)).trans ?_
    exact hcong _ (hcong _ heq1)
  apply (ConcreteCategory.bijective_of_isIso (N.restrictAppTopIso U).hom).injective
  rw [Iso.inv_hom_id_apply]
  exact (congrArg (N.restrictAppTopIso U).hom hseq).symm.trans
    ((evalU U N (rfl : (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) = (Scheme.Modules.overEquiv U).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U))) (Scheme.Modules.trivializationCoordinateIso N t).inv).trans (hgen N t).symm)

/-- The slice pullback of a restricted section is the pullback of its restriction. -/
theorem pullbackOverMap_restrictHomApp_pullbackSections {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    (((Scheme.Modules.pullback (f ∣_ U)).map (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).hom)).app ⊤)
        ((f ∣_ U).pullbackSections (N.restrict U.ι) ⊤ ((N.restrictAppTopIso U).inv (Scheme.Modules.trivializationGenerator N t))) =
      (f ∣_ U).pullbackSections ((Scheme.Modules.pullback U.ι).obj N) ⊤
        (U.ι.pullbackSectionsLE N U ⊤ (by simp) (Scheme.Modules.trivializationGenerator N t)) := by
  have hnat := Scheme.Hom.pullbackSections_naturality (f ∣_ U) (N.restrict U.ι) ⊤
    (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N)) ((N.restrictAppTopIso U).inv (Scheme.Modules.trivializationGenerator N t))
  rw [restrictTopIsoHomApp] at hnat
  exact hnat

/-- The composition comparison around the restricted square sends iterated pullbacks to the direct pullback. -/
theorem pullbackCompIsoOfCommSq_inv_app_pullbackSections {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    ((((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).inv.app N).app ⊤)
        ((f ∣_ U).pullbackSections ((Scheme.Modules.pullback U.ι).obj N) ⊤
          (U.ι.pullbackSectionsLE N U ⊤ (by simp) (Scheme.Modules.trivializationGenerator N t))) =
      (f ⁻¹ᵁ U).ι.pullbackSectionsLE ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) ⊤ (by simp)
        (f.pullbackSections N U (Scheme.Modules.trivializationGenerator N t)) := by
  have hLE := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
    ⟨(morphismRestrict_ι f U).symm⟩ N U (f ⁻¹ᵁ U) le_rfl ⊤ (by simp) ⊤ (by simp) (by simp) (Scheme.Modules.trivializationGenerator N t)
  rw [Scheme.Hom.pullbackSectionsLE_self] at hLE
  have htop : (f ∣_ U).pullbackSectionsLE ((Scheme.Modules.pullback U.ι).obj N) ⊤ ⊤ (by simp)
        (U.ι.pullbackSectionsLE N U ⊤ (by simp) (Scheme.Modules.trivializationGenerator N t)) =
      (f ∣_ U).pullbackSections ((Scheme.Modules.pullback U.ι).obj N) ⊤
        (U.ι.pullbackSectionsLE N U ⊤ (by simp) (Scheme.Modules.trivializationGenerator N t)) :=
    Scheme.Hom.pullbackSectionsLE_top _ _ _
  have hLE2 := hLE.trans htop
  have happ : ∀ x : Γ(((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback f).obj N)), ⊤),
      (((((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).inv.app N).app ⊤) (((((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).hom.app N).app ⊤) x) = x) := by
    intro x
    simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply]
  exact (congrArg ((((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).inv.app N).app ⊤) hLE2).symm.trans (happ _)

/-- The inverse restriction comparison sends the pullback by sections along the inclusion to the restricted section. -/
theorem restrictFunctorIsoPullback_inv_app_pullbackSectionsLE {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    (Scheme.Modules.Hom.app ((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).inv) ⊤)
        ((f ⁻¹ᵁ U).ι.pullbackSectionsLE ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) ⊤ (by simp)
          (f.pullbackSections N U (Scheme.Modules.trivializationGenerator N t))) =
      (((Scheme.Modules.pullback f).obj N).restrictAppTopIso (f ⁻¹ᵁ U)).inv
        (f.pullbackSections N U (Scheme.Modules.trivializationGenerator N t)) := by
  have happ1 : ∀ x : Γ(((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback f).obj N)), ⊤),
      ((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).hom.app ⊤) ((Scheme.Modules.Hom.app ((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).inv) ⊤) x) = x := by
    intro x
    simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply]
  have hinnerV := restrictTopIsoHomApp (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj N)
    (f.pullbackSections N U (Scheme.Modules.trivializationGenerator N t))
  exact (ConcreteCategory.bijective_of_isIso ((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).hom.app ⊤)).injective
    ((happ1 _).trans hinnerV.symm)

/-- The inverse slice comparison sends the restricted pullback section to the restricted direct pullback section. -/
theorem pullbackOverBigIso_inv_app_pullbackSections {Y X : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    ((Scheme.Modules.Hom.app ((((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm)).inv) ⊤)) ((f ∣_ U).pullbackSections ((Scheme.Modules.overEquiv U).functor.obj (N.over U)) ⊤ (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))) =
      ((Scheme.Modules.Hom.app ((((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N))).inv) ⊤)) ((((Scheme.Modules.pullback f).obj N).restrictAppTopIso (f ⁻¹ᵁ U)).inv
        (f.pullbackSections N U (Scheme.Modules.trivializationGenerator N t))) := by
  have hx1 : ((Scheme.Modules.Hom.app ((Scheme.Modules.pullback (f ∣_ U)).map (((Scheme.Modules.overFunctorEquiv U).app N).hom)) ⊤)) ((f ∣_ U).pullbackSections ((Scheme.Modules.overEquiv U).functor.obj (N.over U)) ⊤ (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))) =
      (f ∣_ U).pullbackSections (N.restrict U.ι) ⊤ ((((Scheme.Modules.overFunctorEquiv U).app N).hom.app ⊤) (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))) :=
    Scheme.Hom.pullbackSections_naturality (f ∣_ U) ((Scheme.Modules.overEquiv U).functor.obj (N.over U)) ⊤ (((Scheme.Modules.overFunctorEquiv U).app N).hom) (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))
  rw [pullbackOverBigIso_inv_eq]
  have hsplit : ((Scheme.Modules.Hom.app ((Scheme.Modules.pullback (f ∣_ U)).map (((Scheme.Modules.overFunctorEquiv U).app N).hom) ≫ (Scheme.Modules.pullback (f ∣_ U)).map ((((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N)).hom) ≫ ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).inv.app N ≫ (((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).inv ≫ (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N))).inv) ⊤)) ((f ∣_ U).pullbackSections ((Scheme.Modules.overEquiv U).functor.obj (N.over U)) ⊤ (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))) = ((Scheme.Modules.Hom.app ((((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N))).inv) ⊤)) (((Scheme.Modules.Hom.app ((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback f).obj N))).inv) ⊤)) (((Scheme.Modules.Hom.app (((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(morphismRestrict_ι f U).symm⟩)).inv.app N) ⊤)) (((Scheme.Modules.Hom.app ((Scheme.Modules.pullback (f ∣_ U)).map ((((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N)).hom)) ⊤)) (((Scheme.Modules.Hom.app ((Scheme.Modules.pullback (f ∣_ U)).map (((Scheme.Modules.overFunctorEquiv U).app N).hom)) ⊤)) ((f ∣_ U).pullbackSections ((Scheme.Modules.overEquiv U).functor.obj (N.over U)) ⊤ (((Scheme.Modules.overEquiv U).functor.map (Scheme.Modules.trivializationCoordinateIso N t).inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))))))) :=
    by
      have hsplitGen : ∀ {Z : Scheme.{u}} {A B C : Z.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Γ(A, ⊤)),
          (φ ≫ ψ).app ⊤ x = ψ.app ⊤ (φ.app ⊤ x) :=
        fun φ ψ x => (congrArg (fun θ => θ x) (Scheme.Modules.Hom.comp_app φ ψ)).trans
          (ConcreteCategory.comp_apply _ _ _)
      have hcong : ∀ {Z : Scheme.{u}} {B C : Z.Modules} (ψ : B ⟶ C) {x y : Γ(B, ⊤)}, x = y → ψ.app ⊤ x = ψ.app ⊤ y :=
        by intro Z B C ψ x y h; exact congrArg _ h
      simp only [← Category.assoc]
      refine (hsplitGen _ _ _).trans ?_
      refine (hcong _ (hsplitGen _ _ _)).trans ?_
      refine (hcong _ (hcong _ (hsplitGen _ _ _))).trans ?_
      exact hcong _ (hcong _ (hcong _ (hsplitGen _ _ _)))
  rw [hsplit, hx1, overFunctorEquiv_hom_app_mapCoordInv f t,
    pullbackOverMap_restrictHomApp_pullbackSections,
    pullbackCompIsoOfCommSq_inv_app_pullbackSections,
    restrictFunctorIsoPullback_inv_app_pullbackSectionsLE]

end HodgeAtoms
