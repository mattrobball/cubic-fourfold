module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.CategoryTheory.Abelian.RightDerived
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.of_vanishing.single
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedStructureSheafUnit_apply
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
import StacksFrontier.Algebra.Homology.QuasiIsoSingleLeftExact
import StacksFrontier.AlgebraicGeometry.Modules.ZariskiRingedToposHomModules
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

public section

open CategoryTheory AlgebraicGeometry Limits

namespace AlgebraicGeometry.Scheme.Modules

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

/-- If the unit from the structure sheaf of `Y` to the direct image of the structure sheaf of `X`
is an isomorphism and the higher direct images of the structure sheaf vanish, then the derived
structure-sheaf unit is an isomorphism. The morphism need not be flat. -/
theorem isIso_derivedStructureSheafUnit_of_ordinary {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hord : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom))
    (hvan : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (SheafOfModules.unit X.ringCatSheaf))) :
    IsIso (derivedStructureSheafUnit f) := by
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let MX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let KY : CochainComplex Y.Modules ℤ :=
    (HomologicalComplex.single Y.Modules (ComplexShape.up ℤ) 0).obj OY
  let KX : CochainComplex X.Modules ℤ :=
    (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj MX
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let adjC := Adjunction.mapHomologicalComplex adj (ComplexShape.up ℤ)
  let QY : CochainComplex Y.Modules ℤ ⥤ DerivedCategory Y.Modules :=
    DerivedCategory.Q (C := Y.Modules)
  let QX : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules :=
    DerivedCategory.Q (C := X.Modules)
  let F := Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ)
  let G := Functor.mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
  let R := Stacks.Duality.derivedPushforward f
  let β := Scheme.Modules.rightDerivedPushforwardUnit f
  have hunit : IsIso (adj.unit.app OY) := by
    have h := hord
    change IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) at h
    rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f,
      Adjunction.homEquiv_unit] at h
    change IsIso (adj.unit.app OY ≫ (Scheme.Modules.pushforward f).map
      (Scheme.Modules.pullbackObjUnitIso f).hom) at h
    have := h
    have : IsIso ((Scheme.Modules.pushforward f).map
        (Scheme.Modules.pullbackObjUnitIso f).hom) := inferInstance
    exact IsIso.of_isIso_comp_right (adj.unit.app OY)
      ((Scheme.Modules.pushforward f).map (Scheme.Modules.pullbackObjUnitIso f).hom)
  have hTerm : IsIso (adjC.unit.app KY) := by
    have hcomp : ∀ q : ℤ, IsIso
        ((Adjunction.mapHomologicalComplex adj (ComplexShape.up ℤ)).unit.app KY |>.f q) := by
      intro q
      by_cases hq : q = 0
      · subst hq
        simp only [Adjunction.mapHomologicalComplex_unit_app_f]
        have e0 : KY.X 0 ≅ OY := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 OY
        have hnat := adj.unit.naturality e0.hom
        simp only [Functor.id_map] at hnat
        let := hunit
        have hcomp : IsIso (e0.hom ≫ adj.unit.app OY) := inferInstance
        rw [hnat] at hcomp
        have := hcomp
        have : IsIso ((Scheme.Modules.pullback f ⋙
            Scheme.Modules.pushforward f).map e0.hom) := inferInstance
        exact IsIso.of_isIso_comp_right (adj.unit.app (KY.X 0))
          ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).map e0.hom)
      · have hZs : Limits.IsZero (KY.X q) :=
          HomologicalComplex.isZero_single_obj_X (c := ComplexShape.up ℤ) 0 OY q hq
        have hZp : Limits.IsZero ((F.obj KY).X q) := by
          change Limits.IsZero ((Scheme.Modules.pullback f).obj (KY.X q))
          exact (Scheme.Modules.pullback f).map_isZero hZs
        have hZt : Limits.IsZero ((G.obj (F.obj KY)).X q) := by
          change Limits.IsZero ((Scheme.Modules.pushforward f).obj
            ((Scheme.Modules.pullback f).obj (KY.X q)))
          exact (Scheme.Modules.pushforward f).map_isZero hZp
        exact ⟨⟨0, hZs.eq_of_src _ _, hZt.eq_of_src _ _⟩⟩
    have hf : ∀ q₁ q₂, (ComplexShape.up ℤ).Rel q₁ q₂ →
        (asIso ((adjC.unit.app KY).f q₁)).hom ≫
          (G.obj (F.obj KY)).d q₁ q₂ =
        KY.d q₁ q₂ ≫ (asIso ((adjC.unit.app KY).f q₂)).hom := by
      intro q₁ q₂ _
      exact (adjC.unit.app KY).comm q₁ q₂
    have hw : (HomologicalComplex.Hom.isoOfComponents
        (fun q => asIso ((adjC.unit.app KY).f q)) hf).hom = adjC.unit.app KY := by
      ext q
      rfl
    rw [← hw]
    exact inferInstance
  have hβ : IsIso (β.app KX) := isIso_rightDerivedPushforwardUnit_app_single f MX hvan
  let hsingle := HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pullback f) (ComplexShape.up ℤ) 0
  let h : F.obj KY ≅ KX := hsingle.app OY ≪≫
    (CochainComplex.singleFunctor X.Modules 0).mapIso (Scheme.Modules.pullbackObjUnitIso f)
  have := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let α0 := Functor.totalLeftDerivedCounit
    (F ⋙ QX) QY (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  have : ((F ⋙ QX).totalLeftDerived QY (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ⋙
      R).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α0 R)
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose_spec.1 R
  have hnat : β.app (F.obj KY) ≫ R.map (QX.map h.hom) =
      QY.map (G.map h.hom) ≫ β.app KX := by
    have hnat0 := β.naturality h.hom
    rw [Functor.comp_map, Functor.comp_map] at hnat0
    exact hnat0.symm
  have hfac : (Scheme.Modules.derivedAdjunction f).unit.app
      (Scheme.Modules.derivedStructureSheaf Y) ≫
      R.map (α0.app KY) = QY.map (adjC.unit.app KY) ≫ β.app (F.obj KY) :=
    Adjunction.derivedη_fac_app adjC (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) α0 β KY
  have hDH : (Scheme.Modules.derivedPullbackStructureSheafIso f).hom =
      α0.app KY ≫ QX.map h.hom := derivedPullbackStructureSheafIso_hom f
  have hmain : AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit f =
      QY.map (adjC.unit.app KY ≫ G.map h.hom) ≫ β.app KX := by
    rw [derivedStructureSheafUnit_apply, hDH, Functor.map_comp, ← Category.assoc, hfac,
      Category.assoc, hnat, ← Category.assoc, ← Functor.map_comp]
  rw [hmain]
  have := hTerm
  have := hβ
  infer_instance

end AlgebraicGeometry.Scheme.Modules
