module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u

section RingedSquareHelper

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

theorem simplicialStructureSheafMap_comp
    {X' X S : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (p : X' ⟶ X) (d : X ⟶ S) :
    letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
    letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
    letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1
    simplicialStructureSheafMap d ≫
      ((SimplicialSpaceEtaleSite.pullbackFunctor d).sheafPushforwardContinuous
        CommRingCat.{u + 1} (SimplicialSpaceEtaleSite.topology S)
        (SimplicialSpaceEtaleSite.topology X)).map (simplicialStructureSheafMap p) ≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) CommRingCat.{u + 1} _
        (SimplicialSpaceEtaleSite.topology S)
        (SimplicialSpaceEtaleSite.topology X)
        (SimplicialSpaceEtaleSite.topology X')
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1).hom.app
        (SimplicialSpaceEtaleSite.structureSheaf X') =
      simplicialStructureSheafMap (p ≫ d) := by
  let := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
  let := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
  let := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1
  let adjS := sheafificationAdjunction (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}
  apply (adjS.homEquiv _ _).injective
  have hdef : ∀ {A B : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
      (m : A ⟶ B),
      (sheafificationAdjunction (SimplicialSpaceEtaleSite.topology B) CommRingCat.{u + 1}).homEquiv
          _ _ (simplicialStructureSheafMap m) =
        Functor.whiskerRight (SimplicialSpaceEtaleSite.structurePresheafMap m)
            HodgeAtoms.commRingUniverseLift.{0, u + 1} ≫
          Functor.whiskerLeft (SimplicialSpaceEtaleSite.pullbackFunctor m).op
            (toSheafify (SimplicialSpaceEtaleSite.topology A)
              (SimplicialSpaceEtaleSite.structurePresheaf A ⋙
                HodgeAtoms.commRingUniverseLift.{0, u + 1})) := by
    intro A B m
    rw [simplicialStructureSheafMap_def]
    dsimp only [SimplicialSpaceEtaleSite.ringedToposMorphism]
    erw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Equiv.apply_symm_apply]
    rfl
  have hL :
      adjS.unit.app (SimplicialSpaceEtaleSite.structurePresheaf S ⋙ HodgeAtoms.commRingUniverseLift.{0, u + 1}) ≫
        (sheafToPresheaf (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}).map
          (simplicialStructureSheafMap d) =
      Functor.whiskerRight (SimplicialSpaceEtaleSite.structurePresheafMap d)
          HodgeAtoms.commRingUniverseLift.{0, u + 1} ≫
        Functor.whiskerLeft (SimplicialSpaceEtaleSite.pullbackFunctor d).op
          (toSheafify (SimplicialSpaceEtaleSite.topology X)
            (SimplicialSpaceEtaleSite.structurePresheaf X ⋙
              HodgeAtoms.commRingUniverseLift.{0, u + 1})) := by
    exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (hdef d)
  have hR :
      adjS.unit.app (SimplicialSpaceEtaleSite.structurePresheaf S ⋙ HodgeAtoms.commRingUniverseLift.{0, u + 1}) ≫
        (sheafToPresheaf (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}).map
          (simplicialStructureSheafMap (p ≫ d)) =
      Functor.whiskerRight (SimplicialSpaceEtaleSite.structurePresheafMap (p ≫ d))
          HodgeAtoms.commRingUniverseLift.{0, u + 1} ≫
        Functor.whiskerLeft (SimplicialSpaceEtaleSite.pullbackFunctor (p ≫ d)).op
          (toSheafify (SimplicialSpaceEtaleSite.topology X')
            (SimplicialSpaceEtaleSite.structurePresheaf X' ⋙
              HodgeAtoms.commRingUniverseLift.{0, u + 1})) := by
    exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (hdef (p ≫ d))
  change adjS.unit.app _ ≫
      (sheafToPresheaf (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}).map
        (simplicialStructureSheafMap d ≫
          ((SimplicialSpaceEtaleSite.pullbackFunctor d).sheafPushforwardContinuous
            CommRingCat.{u + 1} (SimplicialSpaceEtaleSite.topology S)
            (SimplicialSpaceEtaleSite.topology X)).map (simplicialStructureSheafMap p) ≫
          (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
            (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) CommRingCat.{u + 1} _
            (SimplicialSpaceEtaleSite.topology S)
            (SimplicialSpaceEtaleSite.topology X)
            (SimplicialSpaceEtaleSite.topology X')
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1).hom.app
            (SimplicialSpaceEtaleSite.structureSheaf X')) =
    adjS.unit.app _ ≫
      (sheafToPresheaf (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}).map
        (simplicialStructureSheafMap (p ≫ d))
  erw [(sheafToPresheaf (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}).map_comp,
    (sheafToPresheaf (SimplicialSpaceEtaleSite.topology S) CommRingCat.{u + 1}).map_comp,
    ← Category.assoc, ← Category.assoc, hL, hR]
  apply NatTrans.ext
  funext U
  let adjX := sheafificationAdjunction (SimplicialSpaceEtaleSite.topology X) CommRingCat.{u + 1}
  have hp :
      adjX.unit.app (SimplicialSpaceEtaleSite.structurePresheaf X ⋙ HodgeAtoms.commRingUniverseLift.{0, u + 1}) ≫
        (sheafToPresheaf (SimplicialSpaceEtaleSite.topology X) CommRingCat.{u + 1}).map
          (simplicialStructureSheafMap p) =
      Functor.whiskerRight (SimplicialSpaceEtaleSite.structurePresheafMap p)
          HodgeAtoms.commRingUniverseLift.{0, u + 1} ≫
        Functor.whiskerLeft (SimplicialSpaceEtaleSite.pullbackFunctor p).op
          (toSheafify (SimplicialSpaceEtaleSite.topology X')
            (SimplicialSpaceEtaleSite.structurePresheaf X' ⋙
              HodgeAtoms.commRingUniverseLift.{0, u + 1})) := by
    exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (hdef p)
  have hpU := NatTrans.congr_app hp (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj, Functor.op_obj, adjX, sheafificationAdjunction_unit_app] at hpU
  change (HodgeAtoms.commRingUniverseLift.{0, u + 1}.map
        ((SimplicialSpaceEtaleSite.structurePresheafMap d).app U) ≫
      (toSheafify (SimplicialSpaceEtaleSite.topology X)
        (SimplicialSpaceEtaleSite.structurePresheaf X ⋙
          HodgeAtoms.commRingUniverseLift.{0, u + 1})).app
        (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop))) ≫
      (simplicialStructureSheafMap p).hom.app (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)) ≫
      (SimplicialSpaceEtaleSite.structureSheaf X').obj.map
        ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p).inv.app U.unop).op =
    HodgeAtoms.commRingUniverseLift.{0, u + 1}.map
        ((SimplicialSpaceEtaleSite.structurePresheafMap (p ≫ d)).app U) ≫
      (toSheafify (SimplicialSpaceEtaleSite.topology X')
        (SimplicialSpaceEtaleSite.structurePresheaf X' ⋙
          HodgeAtoms.commRingUniverseLift.{0, u + 1})).app
        (op (SimplicialSpaceEtaleSite.pullbackObj (p ≫ d) U.unop))
  rw [SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app]
  let lift := HodgeAtoms.commRingUniverseLift.{0, u + 1}
  let gD : (SimplicialSpaceEtaleSite.structurePresheaf S).obj U ⟶
      (SimplicialSpaceEtaleSite.structurePresheaf X).obj
        (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)) :=
    (SimplicialSpaceEtaleSite.structurePresheafMap d).app U
  let gP : (SimplicialSpaceEtaleSite.structurePresheaf X).obj
        (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)) ⟶
      (SimplicialSpaceEtaleSite.structurePresheaf X').obj
        (op (SimplicialSpaceEtaleSite.pullbackObj p (SimplicialSpaceEtaleSite.pullbackObj d U.unop))) :=
    (SimplicialSpaceEtaleSite.structurePresheafMap p).app
      (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop))
  let gInv : (SimplicialSpaceEtaleSite.structurePresheaf X').obj
        (op (SimplicialSpaceEtaleSite.pullbackObj p (SimplicialSpaceEtaleSite.pullbackObj d U.unop))) ⟶
      (SimplicialSpaceEtaleSite.structurePresheaf X').obj
        (op (SimplicialSpaceEtaleSite.pullbackObj (p ≫ d) U.unop)) :=
    (SimplicialSpaceEtaleSite.structurePresheaf X').map
      (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op
  let gPD : (SimplicialSpaceEtaleSite.structurePresheaf S).obj U ⟶
      (SimplicialSpaceEtaleSite.structurePresheaf X').obj
        (op (SimplicialSpaceEtaleSite.pullbackObj (p ≫ d) U.unop)) :=
    (SimplicialSpaceEtaleSite.structurePresheafMap (p ≫ d)).app U
  let fD := lift.map gD
  let fP := lift.map gP
  let fInv := lift.map gInv
  let fPD := lift.map gPD
  let ηX : lift.obj ((SimplicialSpaceEtaleSite.structurePresheaf X).obj
        (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop))) ⟶
      (SimplicialSpaceEtaleSite.structureSheaf X).obj.obj
        (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)) :=
    (toSheafify (SimplicialSpaceEtaleSite.topology X)
      (SimplicialSpaceEtaleSite.structurePresheaf X ⋙ lift)).app
      (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop))
  let ηX'₁ : lift.obj ((SimplicialSpaceEtaleSite.structurePresheaf X').obj
        (op (SimplicialSpaceEtaleSite.pullbackObj p (SimplicialSpaceEtaleSite.pullbackObj d U.unop)))) ⟶
      (SimplicialSpaceEtaleSite.structureSheaf X').obj.obj
        (op (SimplicialSpaceEtaleSite.pullbackObj p (SimplicialSpaceEtaleSite.pullbackObj d U.unop))) :=
    (toSheafify (SimplicialSpaceEtaleSite.topology X')
      (SimplicialSpaceEtaleSite.structurePresheaf X' ⋙ lift)).app
      (op (SimplicialSpaceEtaleSite.pullbackObj p (SimplicialSpaceEtaleSite.pullbackObj d U.unop)))
  let ηX'₂ : lift.obj ((SimplicialSpaceEtaleSite.structurePresheaf X').obj
        (op (SimplicialSpaceEtaleSite.pullbackObj (p ≫ d) U.unop))) ⟶
      (SimplicialSpaceEtaleSite.structureSheaf X').obj.obj
        (op (SimplicialSpaceEtaleSite.pullbackObj (p ≫ d) U.unop)) :=
    (toSheafify (SimplicialSpaceEtaleSite.topology X')
      (SimplicialSpaceEtaleSite.structurePresheaf X' ⋙ lift)).app
      (op (SimplicialSpaceEtaleSite.pullbackObj (p ≫ d) U.unop))
  have hpU' : ηX ≫ (simplicialStructureSheafMap p).hom.app
      (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)) = fP ≫ ηX'₁ := hpU
  have hnat : fInv ≫ ηX'₂ = ηX'₁ ≫ (SimplicialSpaceEtaleSite.structureSheaf X').obj.map
      (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op :=
    (toSheafify (SimplicialSpaceEtaleSite.topology X')
      (SimplicialSpaceEtaleSite.structurePresheaf X' ⋙ lift)).naturality
      (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op
  have hpre : fD ≫ fP ≫ fInv = fPD := by
    dsimp only [fD, fP, fInv, fPD]
    rw [← lift.map_comp, ← lift.map_comp]
    apply congrArg lift.map
    have hproj :
        (SimplicialSpaceEtaleSite.source.map
          (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).hom).hom ≫
          pullback.snd ((p ≫ d).app U.unop.obj.right).hom U.unop.obj.hom.hom =
        pullback.snd (p.app (SimplicialSpaceEtaleSite.pullbackObj d U.unop).obj.right).hom
            (SimplicialSpaceEtaleSite.pullbackObj d U.unop).obj.hom.hom ≫
          pullback.snd (d.app U.unop.obj.right).hom U.unop.obj.hom.hom :=
      pullbackRightPullbackFstIso_hom_snd (d.app U.unop.obj.right).hom U.unop.obj.hom.hom
        (p.app U.unop.obj.right).hom
    have hcomp :
        (SimplicialSpaceEtaleSite.source.map
          (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv).hom ≫
        (pullback.snd (p.app (SimplicialSpaceEtaleSite.pullbackObj d U.unop).obj.right).hom
          (SimplicialSpaceEtaleSite.pullbackObj d U.unop).obj.hom.hom) ≫
        (pullback.snd (d.app U.unop.obj.right).hom U.unop.obj.hom.hom) =
        pullback.snd ((p ≫ d).app U.unop.obj.right).hom U.unop.obj.hom.hom := by
      erw [← hproj, ← Category.assoc]
      have hinv :
          (SimplicialSpaceEtaleSite.source.map
            (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv).hom ≫
          (SimplicialSpaceEtaleSite.source.map
            (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).hom).hom = 𝟙 _ := by
        simp
      erw [hinv, Category.id_comp]
    dsimp only [gD, gP, gInv, gPD]
    rw [SimplicialSpaceEtaleSite.structurePresheafMap_app,
      SimplicialSpaceEtaleSite.structurePresheafMap_app,
      SimplicialSpaceEtaleSite.structurePresheafMap_app]
    apply CommRingCat.hom_ext
    exact (congrArg (fun k => (globalFunctionsMap _).comp k) (globalFunctionsMap_comp _ _)).trans
      ((globalFunctionsMap_comp _ _).trans (congrArg globalFunctionsMap hcomp))
  calc
    (fD ≫ ηX) ≫ (simplicialStructureSheafMap p).hom.app
        (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop)) ≫
        (SimplicialSpaceEtaleSite.structureSheaf X').obj.map
          (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op
      = fD ≫ (ηX ≫ (simplicialStructureSheafMap p).hom.app
          (op (SimplicialSpaceEtaleSite.pullbackObj d U.unop))) ≫
          (SimplicialSpaceEtaleSite.structureSheaf X').obj.map
            (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op := by
        rw [Category.assoc]
        exact congrArg (fD ≫ ·) (Category.assoc _ _ _).symm
    _ = fD ≫ (fP ≫ ηX'₁) ≫
          (SimplicialSpaceEtaleSite.structureSheaf X').obj.map
            (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op := by
        exact congrArg (fD ≫ ·) (congrArg (· ≫ _) hpU')
    _ = fD ≫ fP ≫ (ηX'₁ ≫ (SimplicialSpaceEtaleSite.structureSheaf X').obj.map
          (SimplicialSpaceEtaleSite.pullbackCompIsoApp d p U.unop).inv.op) := by
        exact congrArg (fD ≫ ·) (Category.assoc _ _ _)
    _ = fD ≫ fP ≫ (fInv ≫ ηX'₂) := by
        exact congrArg (fD ≫ ·) (congrArg (fP ≫ ·) hnat.symm)
    _ = (fD ≫ fP ≫ fInv) ≫ ηX'₂ := by
        rw [Category.assoc, Category.assoc]
    _ = fPD ≫ ηX'₂ := by
        exact congrArg (· ≫ ηX'₂) hpre

end RingedSquareHelper

end HodgeAtoms.Stack
