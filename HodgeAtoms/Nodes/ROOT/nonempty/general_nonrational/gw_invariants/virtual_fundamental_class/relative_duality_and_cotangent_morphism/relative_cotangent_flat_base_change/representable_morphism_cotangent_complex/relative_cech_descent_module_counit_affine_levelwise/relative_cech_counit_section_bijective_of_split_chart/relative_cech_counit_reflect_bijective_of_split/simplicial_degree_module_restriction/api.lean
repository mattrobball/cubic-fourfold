module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuousAux

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace SimplicialSpaceEtaleSite

/-- The section map of the degree-`n` restriction of a morphism of total-site modules at an
étale `V` over `D_n` is bijective exactly when its section map at the degree-`n` chart `V`
is: the two maps have the same underlying function. -/
theorem degreeModuleRestriction_map_val_app_bijective_iff
    {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D))} (φ : M ⟶ N)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :
    Function.Bijective (((degreeModuleRestriction D n).map φ).val.app (op V)) ↔
      Function.Bijective (φ.val.app (op ((degreeInclusion D n).obj V))) := by
  rw [degreeModuleRestriction]
  exact Iff.rfl

/-- Degree restriction is pushforward with the canonical identification of scalars. -/
theorem degreeModuleRestriction_eq (D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) :
    degreeModuleRestriction D n =
      letI : (degreeInclusion D n).IsContinuous
          (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D) :=
        ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D n H)⟩
      let Sdeg : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          CommRingCat.{u + 1} :=
        structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
      let Sp : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          CommRingCat.{u + 1} :=
        ((degreeInclusion D n).sheafPushforwardContinuous CommRingCat.{u + 1}
          (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D)).obj
          (structureSheaf D)
      let φ : ringCatSheaf Sdeg ⟶
          ((degreeInclusion D n).sheafPushforwardContinuous RingCat.{u + 1}
            (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D)).obj
            (ringCatSheaf (structureSheaf D)) :=
        (sheafCompose (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (⟨(simplicialDegreeStructureSheafIso n).hom⟩ : Sdeg ⟶ Sp)
      SheafOfModules.pushforward.{u + 1} φ := by
  rfl

/-- The degree-`i` homology section of a total-site derived object at a
degree-`n` chart is isomorphic to the restriction of scalars of the
degree-`i` homology section of its degree-restricted image, naturally in
derived morphisms. -/
theorem degreeModuleRestriction_sectionHomologyIsoNatural
    {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (i : ℤ)
    [hAbT : CategoryTheory.Abelian (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheaf D)))]
    [hAbS : CategoryTheory.Abelian (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheaf D)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)))]
    (hLim : CategoryTheory.Limits.PreservesFiniteLimits (degreeModuleRestriction D n))
    (hColim : CategoryTheory.Limits.PreservesFiniteColimits
      (degreeModuleRestriction D n))
    (hAdd : @CategoryTheory.Functor.Additive _ _ _ _
      (@CategoryTheory.Abelian.toPreadditive _ _ hAbT)
      (@CategoryTheory.Abelian.toPreadditive _ _ hAbS) (degreeModuleRestriction D n)) :
    let Rtot := structureSheaf D
    let Sdeg := structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
    let chart := (degreeInclusion D n).obj W
    let eRcan := CategoryTheory.asIso
      ((simplicialDegreeStructureSheafIso (X := D) n).hom.app (op W))
    let Htot := DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D))) i
    let Hdeg := DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))) i
    let restr := degreeModuleRestriction D n
    let restrDeriv := @CategoryTheory.Functor.mapDerivedCategory _ _ _ _ _ _ _ _
      restr hAdd hLim hColim
    ∃ (eSec : ∀ K : DerivedCategory
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D))),
        ((Htot.obj K).val.obj (op chart) ≅
          (ModuleCat.restrictScalars eRcan.inv.hom).obj
            ((Hdeg.obj (restrDeriv.obj K)).val.obj (op W)))),
      ∀ {K L : DerivedCategory
          (SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D)))}
        (f : K ⟶ L),
        (eSec K).hom ≫ (ModuleCat.restrictScalars eRcan.inv.hom).map
            ((Hdeg.map (restrDeriv.map f)).val.app (op W)) =
          ((Htot.map f).val.app (op chart)) ≫ (eSec L).hom := by
  intro Rtot Sdeg chart eRcan Htot Hdeg restr restrDeriv
  obtain ⟨eH, -⟩ := @homology_mapDerivedCategory _ _ _ _ _ _ _ _ restr hAdd hLim
    hColim i
  let e := eRcan.commRingCatIsoToRingEquiv
  have hInv : e.symm.toRingHom = (eRcan.inv.hom : _ →+* _) := by
    simp [e, Iso.commRingCatIsoToRingEquiv, RingEquiv.ofRingHom_symm,
      RingEquiv.toRingHom_ofRingHom]
  let hAppFun : ∀ K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Rtot)),
      ((Hdeg.obj (restrDeriv.obj K)).val.obj (op W) ≅
        (ModuleCat.restrictScalars e.toRingHom).obj ((Htot.obj K).val.obj (op chart))) :=
    fun K => { hom := (eH.hom.app K).val.app (op W)
               inv := (eH.inv.app K).val.app (op W)
               hom_inv_id := congrArg
                 (fun g : (Hdeg.obj (restrDeriv.obj K)) ⟶ (Hdeg.obj (restrDeriv.obj K)) =>
                   g.val.app (op W)) (eH.app K).hom_inv_id
               inv_hom_id := congrArg
                 (fun g : (restr.obj (Htot.obj K)) ⟶ (restr.obj (Htot.obj K)) =>
                   g.val.app (op W)) (eH.app K).inv_hom_id }
  let eSecFun : ∀ K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Rtot)),
      ((Htot.obj K).val.obj (op chart) ≅
        (ModuleCat.restrictScalars eRcan.inv.hom).obj
          ((Hdeg.obj (restrDeriv.obj K)).val.obj (op W))) :=
    fun K => ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.app
        ((Htot.obj K).val.obj (op chart))).trans
      (((ModuleCat.restrictScalars e.symm.toRingHom).mapIso (hAppFun K).symm).trans
        ((ModuleCat.restrictScalarsCongr hInv).app _))
  refine ⟨eSecFun, ?_⟩
  intro K L f
  have hn : ((Hdeg.map (restrDeriv.map f)).val.app (op W)) ≫ (hAppFun L).hom =
      (hAppFun K).hom ≫ (ModuleCat.restrictScalars e.toRingHom).map
        ((Htot.map f).val.app (op chart)) := by
    have h := eH.hom.naturality f
    exact congrArg (fun g : (Hdeg.obj (restrDeriv.obj K)) ⟶
        (restr.obj (Htot.obj L)) => g.val.app (op W)) h
  have key : (hAppFun K).inv ≫ ((Hdeg.map (restrDeriv.map f)).val.app (op W)) =
      (ModuleCat.restrictScalars e.toRingHom).map ((Htot.map f).val.app (op chart)) ≫
        (hAppFun L).inv := by
    calc (hAppFun K).inv ≫ ((Hdeg.map (restrDeriv.map f)).val.app (op W))
        = (hAppFun K).inv ≫ (((Hdeg.map (restrDeriv.map f)).val.app (op W)) ≫
            (hAppFun L).hom) ≫ (hAppFun L).inv := by
          rw [CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
      _ = (hAppFun K).inv ≫ ((hAppFun K).hom ≫
            (ModuleCat.restrictScalars e.toRingHom).map
              ((Htot.map f).val.app (op chart))) ≫ (hAppFun L).inv := by
          rw [hn]
      _ = (ModuleCat.restrictScalars e.toRingHom).map
            ((Htot.map f).val.app (op chart)) ≫ (hAppFun L).inv := by
          rw [CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
            Iso.inv_hom_id, CategoryTheory.Category.id_comp]
  have h1 := (ModuleCat.restrictScalarsCongr hInv).hom.naturality
    ((Hdeg.map (restrDeriv.map f)).val.app (op W))
  have h2 : ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
        ((Htot.obj K).val.obj (op chart))) ≫
      (ModuleCat.restrictScalars e.symm.toRingHom).map
        ((ModuleCat.restrictScalars e.toRingHom).map ((Htot.map f).val.app (op chart))) =
      ((Htot.map f).val.app (op chart)) ≫
        ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
          ((Htot.obj L).val.obj (op chart))) :=
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.naturality
      ((Htot.map f).val.app (op chart))).symm
  have hK : (eSecFun K).hom =
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
          ((Htot.obj K).val.obj (op chart))) ≫
        (ModuleCat.restrictScalars e.symm.toRingHom).map (hAppFun K).inv ≫
        ((ModuleCat.restrictScalarsCongr hInv).hom.app
          ((Hdeg.obj (restrDeriv.obj K)).val.obj (op W))) := rfl
  have hL : (eSecFun L).hom =
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
          ((Htot.obj L).val.obj (op chart))) ≫
        (ModuleCat.restrictScalars e.symm.toRingHom).map (hAppFun L).inv ≫
        ((ModuleCat.restrictScalarsCongr hInv).hom.app
          ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))) := rfl
  calc (eSecFun K).hom ≫ (ModuleCat.restrictScalars eRcan.inv.hom).map
        ((Hdeg.map (restrDeriv.map f)).val.app (op W))
      = ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
            ((Htot.obj K).val.obj (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map (hAppFun K).inv ≫
          ((ModuleCat.restrictScalarsCongr hInv).hom.app
            ((Hdeg.obj (restrDeriv.obj K)).val.obj (op W))) ≫
          (ModuleCat.restrictScalars eRcan.inv.hom).map
            ((Hdeg.map (restrDeriv.map f)).val.app (op W)) := by
        exact (congrArg (· ≫ (ModuleCat.restrictScalars eRcan.inv.hom).map
              ((Hdeg.map (restrDeriv.map f)).val.app (op W))) hK).trans
            ((CategoryTheory.Category.assoc _ _ _).trans
              (congrArg (((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
                  e).unitIso.hom.app ((Htot.obj K).val.obj (op chart))) ≫ ·)
                (CategoryTheory.Category.assoc _ _ _)))
    _ = ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
            ((Htot.obj K).val.obj (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map (hAppFun K).inv ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map
            ((Hdeg.map (restrDeriv.map f)).val.app (op W)) ≫
          ((ModuleCat.restrictScalarsCongr hInv).hom.app
            ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))) := by
        rw [← h1]
    _ = ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
            ((Htot.obj K).val.obj (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map
            ((hAppFun K).inv ≫ ((Hdeg.map (restrDeriv.map f)).val.app (op W))) ≫
          ((ModuleCat.restrictScalarsCongr hInv).hom.app
            ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))) := by
        exact congrArg (fun t => ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
              e).unitIso.hom.app ((Htot.obj K).val.obj (op chart))) ≫ t)
          ((CategoryTheory.Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((ModuleCat.restrictScalarsCongr hInv).hom.app
              ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))))
              (Functor.map_comp ..).symm))
    _ = ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
            ((Htot.obj K).val.obj (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map
            ((ModuleCat.restrictScalars e.toRingHom).map
              ((Htot.map f).val.app (op chart)) ≫ (hAppFun L).inv) ≫
          ((ModuleCat.restrictScalarsCongr hInv).hom.app
            ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))) := by
        exact congrArg (fun t => ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
              e).unitIso.hom.app ((Htot.obj K).val.obj (op chart))) ≫
            (ModuleCat.restrictScalars e.symm.toRingHom).map t ≫
            ((ModuleCat.restrictScalarsCongr hInv).hom.app
              ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W)))) key
    _ = ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
            ((Htot.obj K).val.obj (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map
            ((ModuleCat.restrictScalars e.toRingHom).map
              ((Htot.map f).val.app (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map (hAppFun L).inv ≫
          ((ModuleCat.restrictScalarsCongr hInv).hom.app
            ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))) := by
        exact congrArg (fun t => ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
              e).unitIso.hom.app ((Htot.obj K).val.obj (op chart))) ≫ t)
          ((congrArg (· ≫ ((ModuleCat.restrictScalarsCongr hInv).hom.app
              ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))))
            (Functor.map_comp ..)).trans (CategoryTheory.Category.assoc _ _ _))
    _ = ((Htot.map f).val.app (op chart)) ≫
          ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.hom.app
            ((Htot.obj L).val.obj (op chart))) ≫
          (ModuleCat.restrictScalars e.symm.toRingHom).map (hAppFun L).inv ≫
          ((ModuleCat.restrictScalarsCongr hInv).hom.app
            ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))) := by
        exact ((CategoryTheory.Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (((ModuleCat.restrictScalars e.symm.toRingHom).map
              (hAppFun L).inv) ≫ ((ModuleCat.restrictScalarsCongr hInv).hom.app
              ((Hdeg.obj (restrDeriv.obj L)).val.obj (op W))))) h2)).trans
          (CategoryTheory.Category.assoc _ _ _)
    _ = ((Htot.map f).val.app (op chart)) ≫ (eSecFun L).hom := by
        rw [hL]

/-- Degree restriction of total étale modules is exact: it is the pushforward
along the degree inclusion, which is continuous and cocontinuous. -/
theorem degreeModuleRestriction_exactFunctor
    (D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ) :
    CategoryTheory.exactFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D)))
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)))
      (degreeModuleRestriction D n) := by
  letI : (degreeInclusion D n).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D n H)⟩
  letI : (degreeInclusion D n).IsCocontinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D) :=
    simplicial_degreeInclusion_isCocontinuous_aux D n
  exact Stacks.SheafOfModules.exactFunctor_pushforward_of_isCocontinuous _ _

/-- Degree restriction of modules preserves addition of morphisms. -/
instance degreeModuleRestriction_additive
    (D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ) :
    (degreeModuleRestriction D n).Additive := by
  letI : CategoryTheory.Limits.PreservesFiniteLimits (degreeModuleRestriction D n) :=
    CategoryTheory.exactFunctor.preservesFiniteLimits
      (degreeModuleRestriction_exactFunctor D n)
  letI : (degreeModuleRestriction D n).PreservesZeroMorphisms :=
    ⟨fun X Y => by rw [degreeModuleRestriction_eq] <;> rfl⟩
  exact CategoryTheory.Functor.additive_of_preserves_binary_products _

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
