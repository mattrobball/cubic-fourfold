module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_identity_section_pair_laws.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The representable comparison for a stack morphism: inverse image of the
sheafified representable is the section-pair sheaf. -/
def degreeDeltaBetaRepIso {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj W)) ≅
      (sectionPairFunctor g hX hX').obj W := by
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor g hX hX') :=
    sectionPairFunctor_preservesPullbacks g hX hX'
  letI : HasWeakSheafify (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)) :=
    (instHasSheafifyType (J := etaleTopology X'.toSchPseudofunctor)).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  exact inverse_image_sheafified_representable
    (etaleTopology X.toSchPseudofunctor) (etaleTopology X'.toSchPseudofunctor)
    (sectionPairFunctor g hX hX')
    (by
      intro c S hS
      have hcov := sectionPair_coveringSieve_epi g hX hX' c S hS
      let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
        Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hX hX').obj j.1)
          ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
      apply epi_of_epi_fac (f := reindex) (h := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hX hX').map i.1.2))
      apply Sigma.hom_ext
      intro i
      simp [reindex])
    W

/-- The sheafified section-pair pullback identification for a degreewise map:
the section-pair sheaf at a chart is the sheafified representable of the
degreewise pullback chart. -/
def degreeDeltaBetaSheafIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    (sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).obj W ≅
      (presheafToSheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) := by
  letI : IsIso (toSheafify (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))) :=
    isIso_toSheafify _ (etale_yoneda_isSheaf (algebraicSpace_isDeligneMumford (X.obj n))
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))
  let ePres : ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))).obj W).obj ≅
      ((presheafToSheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))).obj :=
    (sectionPairPresheafIsoPullbackYoneda a n W) ≪≫
      (asIso (toSheafify (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))))
  exact ObjectProperty.isoMk _ ePres

/-- The combined comparison from inverse image of a sheafified representable to
the sheafified representable of the degreewise pullback chart. -/
def degreeDeltaBetaIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    (inducedEtaleRingedToposMorphism (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).geometric.L.obj
        ((presheafToSheaf (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj W)) ≅
      (presheafToSheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))).obj
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) :=
  degreeDeltaBetaRepIso (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n))
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n)) W ≪≫
    degreeDeltaBetaSheafIso a n W

/-- The inverse representable comparison is the section-pair inverse-image map. -/
theorem degreeDeltaBetaRepIso_inv_eq {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (degreeDeltaBetaRepIso g hX hX' W).inv =
      sectionPairsToEtaleInverseImage hX hX' g W := by
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor g hX hX') :=
    sectionPairFunctor_preservesPullbacks g hX hX'
  show (inverse_image_sheafified_representable
      (etaleTopology X.toSchPseudofunctor) (etaleTopology X'.toSchPseudofunctor)
      (sectionPairFunctor g hX hX') _ W).inv = _
  rw [inverse_image_sheafified_representable_inv, sectionPairsToEtaleInverseImage_eq]
  simp [Functor.mapIso_hom]

/-- The inverse combined comparison is the sheafified pullback identification
inverse followed by the inverse representable comparison. -/
theorem degreeDeltaBetaIso_inv
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    (degreeDeltaBetaIso a n W).inv =
      (degreeDeltaBetaSheafIso a n W).inv ≫
        (degreeDeltaBetaRepIso (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
          (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n)) W).inv := by
  simp [degreeDeltaBetaIso, Iso.trans_inv]

/-- Unit followed by the inverse sheafified pullback identification is the
presheaf pullback identification inverse. -/
theorem degreeDeltaBetaSheafIso_inv_unit
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    (sheafificationAdjunction (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (Type (u + 1))).unit.app
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) ≫
      (degreeDeltaBetaSheafIso a n W).inv.hom =
      (sectionPairPresheafIsoPullbackYoneda a n W).inv := by
  letI : IsIso (toSheafify (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))) :=
    isIso_toSheafify _ (etale_yoneda_isSheaf (algebraicSpace_isDeligneMumford (X.obj n))
      ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))
  show toSheafify (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) ≫
      ((sectionPairPresheafIsoPullbackYoneda a n W) ≪≫
        asIso (toSheafify (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
          (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)))).inv = _
  simp [Iso.trans_inv, Category.assoc]

/-- The map classified by a section over a chart, from the sheafified
representable of that chart. -/
def degreeDeltaBetaClassify {C : Type (u + 1)} [Category.{u + 1} C]
    (J : GrothendieckTopology C) (T : C) (F : Sheaf J (Type (u + 1)))
    (s : F.obj.obj (op T)) :
    (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj T) ⟶ F :=
  ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T) F).symm
    (yonedaEquiv.symm s)

/-- The classified map evaluated on a section composes correctly. -/
theorem degreeDeltaBetaClassify_comp {C : Type (u + 1)} [Category.{u + 1} C]
    (J : GrothendieckTopology C) {F G : Sheaf J (Type (u + 1))} (m : F ⟶ G)
    (T : C) (x : F.obj.obj (op T)) :
    degreeDeltaBetaClassify J T G (m.hom.app (op T) x) =
      degreeDeltaBetaClassify J T F x ≫ m := by
  apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T) G).injective
  simp only [degreeDeltaBetaClassify, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    ← yonedaEquiv_symm_naturality_right]
  rfl

/-- Classification commutes with restriction along a chart morphism. -/
theorem degreeDeltaBetaClassify_map {C : Type (u + 1)} [Category.{u + 1} C]
    (J : GrothendieckTopology C) (F : Sheaf J (Type (u + 1)))
    {S T : C} (m : T ⟶ S) (s : F.obj.obj (op S)) :
    degreeDeltaBetaClassify J T F (F.obj.map m.op s) =
      (presheafToSheaf J (Type (u + 1))).map (yoneda.map m) ≫
        degreeDeltaBetaClassify J S F s := by
  apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T) F).injective
  simp only [degreeDeltaBetaClassify, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    yonedaEquiv_symm_naturality_left]
  rfl

/-- The canonical section pair for the degreewise pullback chart. -/
def degreeDeltaBetaCanonicalPair
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).obj W).obj.obj
      (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) :=
  (sectionPairPresheafIsoPullbackYoneda a n W).inv.app
    (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The classifying map of the canonical section pair is the inverse sheafified
pullback identification. -/
theorem degreeDeltaBetaClassifyCanonical
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    degreeDeltaBetaClassify
        (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
        ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)
        ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
            (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).obj W)
        (degreeDeltaBetaCanonicalPair (X := X) (Y := Y) a n W) =
      (degreeDeltaBetaSheafIso a n W).inv := by
  have hE : (sheafificationAdjunction
        (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))
        ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).obj W)
        (degreeDeltaBetaSheafIso a n W).inv =
      (sectionPairPresheafIsoPullbackYoneda a n W).inv :=
    degreeDeltaBetaSheafIso_inv_unit a n W
  have hclass : (sheafificationAdjunction
        (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))
        ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
            (algebraicSpace_isDeligneMumford (Y.obj n))
            (algebraicSpace_isDeligneMumford (X.obj n))).obj W)
        (degreeDeltaBetaClassify
          (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
          ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)
          ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
              (algebraicSpace_isDeligneMumford (Y.obj n))
              (algebraicSpace_isDeligneMumford (X.obj n))).obj W)
          (degreeDeltaBetaCanonicalPair (X := X) (Y := Y) a n W)) =
      (sectionPairPresheafIsoPullbackYoneda a n W).inv := by
    have hid : yonedaEquiv.symm (𝟙 ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) =
        𝟙 (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp only [degreeDeltaBetaClassify, Equiv.apply_symm_apply]
    show yonedaEquiv.symm ((sectionPairPresheafIsoPullbackYoneda a n W).inv.app
        (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) (𝟙 _)) = _
    rw [← yonedaEquiv_symm_naturality_right, hid]
    simp
  exact ((sheafificationAdjunction
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))).homEquiv
      (yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))
      ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n)) (SpaceMap (a.app n))
          (algebraicSpace_isDeligneMumford (Y.obj n))
          (algebraicSpace_isDeligneMumford (X.obj n))).obj W)).injective
    (hclass.trans hE.symm)

/-- The first component of the canonical section pair is the second pullback
projection. -/
theorem degreeDeltaBetaCanonicalPair_fst
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    (degreeDeltaBetaCanonicalPair (X := X) (Y := Y) a n W).1 =
      eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n W) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj W).obj.hom).hom) := by
  have h1 : (sectionPairPresheafIsoPullbackYoneda a n W).hom.app
        (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W))
        (degreeDeltaBetaCanonicalPair (X := X) (Y := Y) a n W) =
      𝟙 ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W) := by
    apply yonedaEquiv.symm.injective
    simp [degreeDeltaBetaCanonicalPair, ← yonedaEquiv_symm_naturality_right]
  have h2 := sectionPairPresheafIsoPullbackYoneda_hom_app_snd a n W
    ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)
    (degreeDeltaBetaCanonicalPair (X := X) (Y := Y) a n W)
  rw [h1] at h2
  simp only [show EtaleSiteHom.φ (𝟙 ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj W)) =
      𝟙 _ from rfl, Category.id_comp] at h2
  exact h2.symm

/-- The classifying map of an element classified by a map is that map. -/
theorem degreeDeltaBetaClassify_of_element
    {C : Type (u + 1)} [Category.{u + 1} C] (J : GrothendieckTopology C) (T : C)
    (F : Sheaf J (Type (u + 1)))
    (μ : (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj T) ⟶ F) :
    degreeDeltaBetaClassify J T F
        (yonedaEquiv ((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj T) F μ)) = μ := by
  simp [degreeDeltaBetaClassify]

/-- The classifying map is the sheafification-adjunction transpose of the
Yoneda classification. -/
theorem degreeDeltaBetaClassify_eq {C : Type (u + 1)} [Category.{u + 1} C]
    (J : GrothendieckTopology C) (T : C) (F : Sheaf J (Type (u + 1)))
    (s : F.obj.obj (op T)) :
    degreeDeltaBetaClassify J T F s =
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T) F).symm
        (yonedaEquiv.symm s) := by
  simp [degreeDeltaBetaClassify]

/-- A classifying map evaluated at the canonical section is the original
section. -/
theorem degreeDeltaBetaClassify_apply_canonical {C : Type (u + 1)} [Category.{u + 1} C]
    (J : GrothendieckTopology C) (T : C) (F : Sheaf J (Type (u + 1)))
    (s : F.obj.obj (op T)) :
    (degreeDeltaBetaClassify J T F s).hom.app (op T)
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T)).app
          (op T) (𝟙 T)) = s := by
  have h1 : (degreeDeltaBetaClassify J T F s).hom.app (op T)
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T)).app
          (op T) (𝟙 T)) =
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T) F
        (degreeDeltaBetaClassify J T F s)).app (op T) (𝟙 T) := rfl
  rw [h1]
  simp only [degreeDeltaBetaClassify, Equiv.apply_symm_apply]
  show yonedaEquiv (yonedaEquiv.symm s) = s
  simp

/-- The sheafification transpose of the canonical Yoneda section is the
identity of the sheafified representable. -/
theorem degreeDeltaBetaHomEquivSymm_canonical {C : Type (u + 1)} [Category.{u + 1} C]
    (J : GrothendieckTopology C) (T : C) :
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T)
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj T))).symm
        (yonedaEquiv.symm
          (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T)).app
            (op T) (𝟙 T))) =
      𝟙 ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj T)) := by
  apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj T)
    ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj T))).injective
  rw [Equiv.apply_symm_apply]
  have h1 : yonedaEquiv.symm
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T)).app
          (op T) (𝟙 T)) =
      (sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T) :=
    (Equiv.symm_apply_eq yonedaEquiv).mpr rfl
  rw [h1]
  show (sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T) =
    (sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj T) ≫
      (sheafToPresheaf J (Type (u + 1))).map
        (𝟙 ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj T)))
  simp

end HodgeAtoms.Stack
