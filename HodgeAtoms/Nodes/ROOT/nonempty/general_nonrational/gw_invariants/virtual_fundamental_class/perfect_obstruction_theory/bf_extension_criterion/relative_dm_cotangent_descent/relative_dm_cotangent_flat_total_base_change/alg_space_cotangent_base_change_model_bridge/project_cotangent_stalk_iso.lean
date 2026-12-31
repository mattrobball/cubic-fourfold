module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import StacksFrontier.Cotangent.SheavesOfRings.PointStalkCotangentComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.same_site_cotangent_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.polynomial_resolution_map_standardTower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial_public.PolyG
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentModuleComplex
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentModules
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf (sectionsAlgebra sectionsRestrictionSquare pointStalkAlgebra
  pointGermSquare pointStalkCotangentTerm sectionwiseCotangentTerm
  sectionwiseCotangentPresheafComplex sectionwiseCotangentModuleComplex
  sectionwiseDifferential sectionwiseDifferential_add sectionwiseDifferential_mul
  sectionwiseDifferential_algebraMap sectionwiseDifferential_map
  sectionwiseCotangentModules_hom_ext toPresheafFiber_pointStalkCotangentTerm
  commRingSheafFiberIso_inv_toPresheafFiber cotangentComplexAbMap_pointGermSquare_smul
  exists_common_neighbourhood)

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  {A B : Sheaf J CommRingCat.{w}}

/-- `stageToStandardEquiv` intertwines the transported `TauCeti.PolynomialResolution.map` of any
commutative square of section rings with `Stacks.CommAlgCat.squareFunctoriality`. -/
theorem stageResEquiv_tauCetiMap {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    {A' B' : Sheaf K CommRingCat.{w}} (φ : A ⟶ B) (φ' : A' ⟶ B')
    (V : C) (U : D)
    (sq : Stacks.CommAlgCat.AlgebraSquare.{w, w, w} (A.obj.obj (op V)) (A'.obj.obj (op U))
      (sectionsAlgebra J φ (op V)) (sectionsAlgebra K φ' (op U)))
    (n : ℕ)
    (x : ((presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))).left.right.obj
      (op V)) :
    stageToStandardEquiv φ' (op U) n
        ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
          (TauCeti.PolynomialResolution.map
            (B := sectionsAlgebra J φ (op V)) (C := sectionsAlgebra K φ' (op U))
            sq.base sq.map (n + 1)
            (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x))) =
      (Stacks.CommAlgCat.squareFunctoriality.{w, w, w} sq).resolution
        (op (SimplexCategory.mk n)) (stageToStandardEquiv φ (op V) n x) := by
  obtain ⟨hV, hU, hmap⟩ := polynomialResolution_map_standardTower sq (n + 1)
  let x' := PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x
  let hV' := Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
    (A.obj.obj (op V)) (sectionsAlgebra J φ (op V)) n
  let hU' := Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{w, w}
    (A'.obj.obj (op U)) (sectionsAlgebra K φ' (op U)) n
  have hL : stageToStandardEquiv φ' (op U) n
        ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
          (TauCeti.PolynomialResolution.map
            (B := sectionsAlgebra J φ (op V)) (C := sectionsAlgebra K φ' (op U))
            sq.base sq.map (n + 1) x')) =
      eqToHom hU'.symm (eqToHom hU
        (TauCeti.PolynomialResolution.map
          (B := sectionsAlgebra J φ (op V)) (C := sectionsAlgebra K φ' (op U))
          sq.base sq.map (n + 1) x')) := by
    rw [stageToStandardEquiv_apply φ' (op U) n hU, RingEquiv.apply_symm_apply]
  have hR : (Stacks.CommAlgCat.squareFunctoriality.{w, w, w} sq).resolution
        (op (SimplexCategory.mk n)) (stageToStandardEquiv φ (op V) n x) =
      eqToHom hU'.symm (Stacks.CommAlgCat.standardTowerMap.{w, w, w} sq (n + 1)
        (eqToHom hV' (eqToHom hV'.symm (eqToHom hV x')))) := by
    rw [stageToStandardEquiv_apply φ (op V) n hV x]
    exact Stacks.CommAlgCat.standardResolutionSquareMap_apply.{w, w, w} sq n _
  rw [hL, hR, hmap x']
  have ht : (eqToHom hV'.symm ≫ eqToHom hV') = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_refl]
  have hcancel : eqToHom hV' (eqToHom hV'.symm (eqToHom hV x')) = eqToHom hV x' :=
    ConcreteCategory.congr_hom ht (eqToHom hV x')
  rw [hcancel]

private theorem commAlg_cotangentComplex_d_differential
    (A₀ : Type w) [CommRing A₀] (B₀ : CommAlgCat.{w} A₀) (n : ℕ)
    (p : (Stacks.CommAlgCat.standardResolution.{w, w} A₀ B₀).left.obj
      (op (SimplexCategory.mk (n + 1)))) :
    (Stacks.CommAlgCat.cotangentComplex.{w, w} A₀ B₀).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
        ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} A₀ B₀ (n + 1)).inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{w, w} A₀ B₀
            (op (SimplexCategory.mk (n + 1))) p)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} A₀ B₀ n).inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{w, w} A₀ B₀
            (op (SimplexCategory.mk n))
            ((Stacks.CommAlgCat.standardResolution.{w, w} A₀ B₀).left.δ i p)) := by
  rw [Stacks.CommAlgCat.cotangentComplex_d]
  let dIso1 := Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} A₀ B₀ (n + 1)
  let dIso0 := Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} A₀ B₀ n
  let x := Stacks.CommAlgCat.cotangentTermDifferential.{w, w} A₀ B₀
    (op (SimplexCategory.mk (n + 1))) p
  have h1 : dIso1.hom (dIso1.inv x) = x := ModuleCat.hom_inv_apply dIso1 x
  change dIso0.inv
    ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (Stacks.CommAlgCat.cotangentSimplicialModule.{w, w} A₀ B₀).object n)
      (dIso1.hom (dIso1.inv x))) = _
  rw [h1, AlgebraicTopology.AlternatingFaceMapComplex.objD]
  have hsum : (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Stacks.CommAlgCat.cotangentSimplicialModule.{w, w} A₀ B₀).object.δ i) x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((Stacks.CommAlgCat.cotangentSimplicialModule.{w, w} A₀ B₀).object.δ i x) := by
    change ((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (Stacks.CommAlgCat.cotangentSimplicialModule.{w, w} A₀ B₀).object.δ i).hom) x = _
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rw [hsum]
  refine (map_sum dIso0.inv.hom.toAddMonoidHom _ Finset.univ).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (map_zsmul dIso0.inv.hom.toAddMonoidHom _ _).trans ?_
  congr 1
  exact congrArg dIso0.inv.hom
    (Stacks.CommAlgCat.cotangentSimplicialModule_map_differential.{w, w} A₀ B₀
      (SimplexCategory.δ i).op p)

private theorem projectSectionwiseDegreeIso_d (φ : A ⟶ B) (n : ℕ) :
    AlgebraicTopology.AlternatingFaceMapComplex.objD
        (presheafCotangentSimplicialModule φ.hom) n ≫ (augmentedModuleIsoSectionwiseTerm φ n).hom =
      (augmentedModuleIsoSectionwiseTerm φ (n + 1)).hom ≫
        (sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) := by
  let Poly := fun k =>
    (presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk k))
  refine PresheafCotangent.augmentedModule_hom_ext (Poly (n + 1)) fun U x => ?_
  have hL : ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (presheafCotangentSimplicialModule φ.hom) n ≫ (augmentedModuleIsoSectionwiseTerm φ n).hom).app U)
        (PresheafCotangent.generator (Poly (n + 1)) U x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        sectionwiseDifferential J φ n U
          ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U)
            (sectionsAlgebra J φ U)).left.δ i (stageToStandardEquiv φ U (n + 1) x)) := by
    change (augmentedModuleIsoSectionwiseTerm φ n).hom.app U
      ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (presheafCotangentSimplicialModule φ.hom) n).app U
        (PresheafCotangent.generator (Poly (n + 1)) U x)) = _
    rw [AlgebraicTopology.AlternatingFaceMapComplex.objD]
    have happ : (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (presheafCotangentSimplicialModule φ.hom).δ i).app U =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((presheafCotangentSimplicialModule φ.hom).δ i).app U :=
      (map_sum (PresheafOfModules.evaluation (B.obj ⋙ forget₂ CommRingCat RingCat.{w}) U).mapAddHom
        _ Finset.univ).trans (Finset.sum_congr rfl fun i _ =>
          map_zsmul (PresheafOfModules.evaluation
            (B.obj ⋙ forget₂ CommRingCat RingCat.{w}) U).mapAddHom _ _)
    have hsumL : ((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((presheafCotangentSimplicialModule φ.hom).δ i).app U).hom)
          (PresheafCotangent.generator (Poly (n + 1)) U x) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (((presheafCotangentSimplicialModule φ.hom).δ i).app U)
            (PresheafCotangent.generator (Poly (n + 1)) U x) := by
      rw [ModuleCat.hom_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
    rw [happ]
    change ((augmentedModuleIsoSectionwiseTerm φ n).hom.app U).hom
      (((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((presheafCotangentSimplicialModule φ.hom).δ i).app U).hom)
        (PresheafCotangent.generator (Poly (n + 1)) U x)) = _
    rw [hsumL, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    change (augmentedModuleIsoSectionwiseTerm φ n).hom.app U
      ((PresheafCotangent.augmentedModuleMap
        ((presheafCotangentAugmentedStages φ.hom).map (SimplexCategory.δ i).op)).app U
        (PresheafCotangent.generator (Poly (n + 1)) U x)) = _
    rw [PresheafCotangent.augmentedModuleMap_generator,
      augmentedModuleIsoSectionwiseTerm_hom_generator φ n U]
    erw [stageToStandardEquiv_delta φ U n i x]
  have hR : (((augmentedModuleIsoSectionwiseTerm φ (n + 1)).hom ≫
        (sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app U)
        (PresheafCotangent.generator (Poly (n + 1)) U x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        sectionwiseDifferential J φ n U
          ((Stacks.CommAlgCat.standardResolution.{w, w} (A.obj.obj U)
            (sectionsAlgebra J φ U)).left.δ i (stageToStandardEquiv φ U (n + 1) x)) := by
    change ((sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app U
      ((augmentedModuleIsoSectionwiseTerm φ (n + 1)).hom.app U
        (PresheafCotangent.generator (Poly (n + 1)) U x)) = _
    rw [augmentedModuleIsoSectionwiseTerm_hom_generator φ (n + 1) U x]
    exact commAlg_cotangentComplex_d_differential (A.obj.obj U) (sectionsAlgebra J φ U) n
      (stageToStandardEquiv φ U (n + 1) x)
  exact hL.trans hR.symm

end

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  {A B : Sheaf J CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency true

/-- The generator of `cotangentCochainComplexOfSheafMap φ` in cohomological degree `-n` over `V`
corresponding to a polynomial section `x`. -/
def cotangentComplexSheafGenerator (φ : A ⟶ B) (n : ℕ) (V : C)
    (x : ((presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))).left.right.obj
      (op V)) :
    ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val.obj (op V) :=
  (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f n)).inv.val.app (op V)
    (cotangentSheafGenerator φ n V x)

/-- Unfolding of `cotangentComplexSheafGenerator`. -/
theorem cotangentComplexSheafGenerator_eq (φ : A ⟶ B) (n : ℕ) (V : C)
    (x : ((presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))).left.right.obj
      (op V)) :
    cotangentComplexSheafGenerator φ n V x =
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f n)).inv.val.app (op V)
        (cotangentSheafGenerator φ n V x) := by
  first
    | (unfold cotangentComplexSheafGenerator; rfl)
    | (rw [cotangentComplexSheafGenerator])
    | (simp only [cotangentComplexSheafGenerator])
    | (delta cotangentComplexSheafGenerator; rfl)

/-- Underlying additive isomorphism identifying the presheaf module stalk of
`sectionwiseCotangentTerm` with the degree-`k` term of `Stacks.CommAlgCat.cotangentComplexAb`
at `Φ`. -/
private def sectionwiseStalkAddIso (Φ : J.Point.{w}) (φ : A ⟶ B) (k : ℤ) :
    (forget₂ (ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj B.obj))
      AddCommGrpCat.{w}).obj
      ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).obj
        ((Stacks.presheafModuleFiber Φ (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).obj
          (sectionwiseCotangentTerm J φ k))) ≅
      (Stacks.CommAlgCat.cotangentComplexAb.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X k :=
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  haveI : IsIso (pointStalkCotangentTerm J Φ φ k) :=
    Stacks.CategoryTheory.Sheaf.isIso_pointStalkCotangentTerm J Φ φ k
  let ePre : (PresheafOfModules.toPresheaf R₀).obj (sectionwiseCotangentTerm J φ k) ≅
      (sectionwiseCotangentPresheafComplex J φ).X k :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl)
  ((Φ.presheafFiber (A := AddCommGrpCat.{w})).mapIso ePre) ≪≫
    asIso (pointStalkCotangentTerm J Φ φ k)

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem sectionwiseStalkAddIso_germ (Φ : J.Point.{w}) (φ : A ⟶ B) (k : ℤ)
    (W : C) (z : Φ.fiber.obj W) (s : (sectionwiseCotangentTerm J φ k).obj (op W)) :
    (sectionwiseStalkAddIso Φ φ k).hom
        (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ k) W z s) =
      (Stacks.CommAlgCat.cotangentComplexAbMap (pointGermSquare J Φ φ W z)).f k s := by
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  let ePre : (PresheafOfModules.toPresheaf R₀).obj (sectionwiseCotangentTerm J φ k) ≅
      (sectionwiseCotangentPresheafComplex J φ).X k :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl)
  change pointStalkCotangentTerm J Φ φ k
    ((Φ.presheafFiber (A := AddCommGrpCat.{w})).map ePre.hom
      (Φ.toPresheafFiber W z ((PresheafOfModules.toPresheaf R₀).obj
        (sectionwiseCotangentTerm J φ k)) s)) = _
  rw [Φ.toPresheafFiber_naturality_apply ePre.hom W z s]
  exact ConcreteCategory.congr_hom (toPresheafFiber_pointStalkCotangentTerm J Φ φ k W z) s

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem sectionwiseStalkAddIso_smul (Φ : J.Point.{w}) (φ : A ⟶ B) (k : ℤ)
    (b : (Φ.presheafFiber (A := CommRingCat.{w})).obj B.obj)
    (m : (ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).obj
      ((Stacks.presheafModuleFiber Φ (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).obj
        (sectionwiseCotangentTerm J φ k))) :
    (sectionwiseStalkAddIso Φ φ k).hom (b • m) =
      (show (Stacks.CommAlgCat.cotangentComplex.{w, w}
          ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
          (pointStalkAlgebra J Φ φ)).X k from
        (show pointStalkAlgebra J Φ φ from b) •
          (show (Stacks.CommAlgCat.cotangentComplex.{w, w}
              ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
              (pointStalkAlgebra J Φ φ)).X k from
            (sectionwiseStalkAddIso Φ φ k).hom m)) := by
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  obtain ⟨U, y, s, hs⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := (PresheafOfModules.toPresheaf R₀).obj (sectionwiseCotangentTerm J φ k)) m
  obtain ⟨U', y', β, hβ⟩ := Φ.toPresheafFiber_jointly_surjective (P := B.obj) b
  obtain ⟨W, z, g, g', rfl, rfl⟩ := exists_common_neighbourhood J Φ y y'
  have hm : m = Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ k) W z
      ((sectionwiseCotangentTerm J φ k).map g.op s) := by
    rw [← hs]
    exact (Φ.toPresheafFiber_w_apply g z
      ((PresheafOfModules.toPresheaf R₀).obj (sectionwiseCotangentTerm J φ k)) s).symm
  have hb : b = (Φ.toPresheafFiber W z B.obj).hom ((B.obj.map g'.op).hom β) := by
    rw [← hβ]
    exact (Φ.toPresheafFiber_w_apply g' z B.obj β).symm
  rw [hm, hb]
  let βW : B.obj.obj (op W) := (B.obj.map g'.op).hom β
  let sW : (sectionwiseCotangentTerm J φ k).obj (op W) :=
    (sectionwiseCotangentTerm J φ k).map g.op s
  have hsmul : (Φ.toPresheafFiber W z B.obj).hom βW •
      (show ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).obj
          ((Stacks.presheafModuleFiber Φ R₀).obj (sectionwiseCotangentTerm J φ k))) from
        Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ k) W z sW) =
      Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ k) W z (βW • sW) := by
    refine Eq.trans ?_
      (Stacks.toPresheafModuleFiber_smul Φ (sectionwiseCotangentTerm J φ k) W z βW sW).symm
    refine Eq.trans ?_
      (congrArg (fun r : (Φ.presheafFiber (A := RingCat.{w})).obj R₀ =>
          r • Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ k) W z sW)
        (commRingSheafFiberIso_inv_toPresheafFiber J Φ B W z βW))
    rfl
  rw [hsmul, sectionwiseStalkAddIso_germ Φ φ k W z (βW • sW),
    sectionwiseStalkAddIso_germ Φ φ k W z sW]
  exact cotangentComplexAbMap_pointGermSquare_smul J Φ φ k W z βW sW

/-- `B_Φ`-linear equivalence identifying the presheaf module stalk of `sectionwiseCotangentTerm`
with the degree-`k` term of `Stacks.CommAlgCat.cotangentComplex` at `Φ`. -/
private def sectionwiseStalkTermEquiv (Φ : J.Point.{w}) (φ : A ⟶ B) (k : ℤ) :
    ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).obj
      ((Stacks.presheafModuleFiber Φ (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).obj
        (sectionwiseCotangentTerm J φ k))) ≃ₗ[
        (Φ.presheafFiber (A := CommRingCat.{w})).obj B.obj]
      (Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X k :=
  { (sectionwiseStalkAddIso Φ φ k).addCommGroupIsoToAddEquiv with
    map_smul' := sectionwiseStalkAddIso_smul Φ φ k }

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem sectionwiseStalkTermEquiv_germ (Φ : J.Point.{w}) (φ : A ⟶ B) (k : ℤ)
    (W : C) (z : Φ.fiber.obj W) (s : (sectionwiseCotangentTerm J φ k).obj (op W)) :
    sectionwiseStalkTermEquiv Φ φ k
        (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ k) W z s) =
      (Stacks.CommAlgCat.cotangentComplexAbMap (pointGermSquare J Φ φ W z)).f k s :=
  sectionwiseStalkAddIso_germ Φ φ k W z s

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem sectionwiseStalkTermEquiv_d (Φ : J.Point.{w}) (φ : A ⟶ B) (n : ℕ) :
    (sectionwiseStalkTermEquiv Φ φ (-((n + 1 : ℕ) : ℤ))).toModuleIso.hom ≫
        (Stacks.CommAlgCat.cotangentComplex.{w, w}
          ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
          (pointStalkAlgebra J Φ φ)).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
        ((Stacks.presheafModuleFiber Φ (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).map
          ((sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)))) ≫
        (sectionwiseStalkTermEquiv Φ φ (-(n : ℤ))).toModuleIso.hom := by
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  obtain ⟨U, y, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := (PresheafOfModules.toPresheaf R₀).obj
      (sectionwiseCotangentTerm J φ (-((n + 1 : ℕ) : ℤ)))) m
  change (Stacks.CommAlgCat.cotangentComplex.{w, w} _ (pointStalkAlgebra J Φ φ)).d _ _
      (sectionwiseStalkTermEquiv Φ φ (-((n + 1 : ℕ) : ℤ))
        (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-((n + 1 : ℕ) : ℤ)))
          U y s)) =
    sectionwiseStalkTermEquiv Φ φ (-(n : ℤ))
      ((Stacks.presheafModuleFiber Φ R₀).map
        ((sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)))
        (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-((n + 1 : ℕ) : ℤ)))
          U y s))
  have hnat := Stacks.toPresheafModuleFiber_naturality Φ
    ((sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))) U y s
  rw [sectionwiseStalkTermEquiv_germ Φ φ (-((n + 1 : ℕ) : ℤ)) U y s]
  refine (ConcreteCategory.congr_hom
    ((Stacks.CommAlgCat.cotangentComplexAbMap (pointGermSquare J Φ φ U y)).comm
      (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))) s).trans ?_
  exact (sectionwiseStalkTermEquiv_germ Φ φ (-(n : ℤ)) U y _).symm.trans
    (congrArg (sectionwiseStalkTermEquiv Φ φ (-(n : ℤ))) hnat.symm)

private def projectPointStalkDegIsoNeg (Φ : J.Point.{w}) (φ : A ⟶ B) (n : ℕ) :
    (Stacks.sheafModuleFiberOfCommRing Φ B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))) ≅
      (Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X (-(n : ℤ)) :=
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  let Poly := (presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))
  let eExt := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f n)
  let u := (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.app
    (PresheafCotangent.augmentedModule Poly)
  let hu : IsIso ((Stacks.presheafModuleFiber Φ R₀).map u) :=
    Stacks.isIso_presheafModuleFiber_map_sheafificationAdjunction_unit Φ
      (Stacks.SheafOfModules.Tensor.ringSheaf B)
      (PresheafCotangent.augmentedModule Poly)
  ((Stacks.sheafModuleFiberOfCommRing Φ B).mapIso eExt) ≪≫
    ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
      (@asIso _ _ _ _ ((Stacks.presheafModuleFiber Φ R₀).map u) hu)).symm ≪≫
    ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
      ((Stacks.presheafModuleFiber Φ R₀).mapIso (augmentedModuleIsoSectionwiseTerm φ n))) ≪≫
    (sectionwiseStalkTermEquiv Φ φ (-(n : ℤ))).toModuleIso

private def projectPointStalkDegIso (Φ : J.Point.{w}) (φ : A ⟶ B) (k : ℤ) :
    (Stacks.sheafModuleFiberOfCommRing Φ B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X k) ≅
      (Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X k :=
  if hk : 0 < k then
    have hZ1 : IsZero ((cotangentCochainComplexOfSheafMap.{w} φ).X k) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingDownNat k fun n hn => by
        simp only [ComplexShape.embeddingDownNat_f] at hn
        omega
    have hZ2 : IsZero ((Stacks.sheafModuleFiberOfCommRing Φ B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X k)) :=
      (Stacks.sheafModuleFiberOfCommRing Φ B).map_isZero hZ1
    have hZ3 : IsZero ((Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X k) :=
      Stacks.CommAlgCat.cotangentComplex_isZero_pos.{w, w} _ _ k hk
    hZ2.iso hZ3
  else
    have hkeq : -((-k).toNat : ℤ) = k := by omega
    eqToIso (congrArg (fun t =>
      (Stacks.sheafModuleFiberOfCommRing Φ B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X t)) hkeq.symm) ≪≫
    projectPointStalkDegIsoNeg Φ φ (-k).toNat ≪≫
    eqToIso (congrArg (fun t =>
      (Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X t) hkeq)

private theorem projectPointStalkDegIso_neg (Φ : J.Point.{w}) (φ : A ⟶ B) (n : ℕ) :
    projectPointStalkDegIso Φ φ (-(n : ℤ)) = projectPointStalkDegIsoNeg Φ φ n := by
  dsimp only [projectPointStalkDegIso]
  rw [dite_eq_right fun hk => by omega]
  have haux : ∀ (m : ℕ) (h : -(m : ℤ) = -(n : ℤ)),
      eqToIso (congrArg (fun t =>
        (Stacks.sheafModuleFiberOfCommRing Φ B).obj
          ((cotangentCochainComplexOfSheafMap.{w} φ).X t)) h.symm) ≪≫
      projectPointStalkDegIsoNeg Φ φ m ≪≫
      eqToIso (congrArg (fun t =>
        (Stacks.CommAlgCat.cotangentComplex.{w, w}
          ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
          (pointStalkAlgebra J Φ φ)).X t) h) = projectPointStalkDegIsoNeg Φ φ n := by
    intro m h
    obtain rfl : m = n := by omega
    simp
  exact haux (-(-(n : ℤ))).toNat (by omega)

private theorem comm_aux_iso {𝒞 : Type*} [Category 𝒞] {S1 S0 P1 P0 D1 D0 T : 𝒞}
    (e1 : P1 ≅ S1) (e0 : P0 ≅ S0) (dP : P1 ⟶ P0) (dS : S1 ⟶ S0) (g1 : P1 ⟶ D1)
    (g0 : P0 ⟶ D0) (ds : D1 ⟶ D0) (t : D0 ⟶ T)
    (h1 : e1.hom ≫ dS = dP ≫ e0.hom) (h2 : dP ≫ g0 = g1 ≫ ds) :
    e1.inv ≫ g1 ≫ ds ≫ t = dS ≫ e0.inv ≫ g0 ≫ t := by
  rw [Iso.inv_comp_eq, ← Category.assoc e1.hom, h1, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc dP g0, h2, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem projectPointStalkDegIso_comm (Φ : J.Point.{w}) (φ : A ⟶ B)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    (projectPointStalkDegIso Φ φ i).hom ≫
        (Stacks.CommAlgCat.cotangentComplex.{w, w}
          ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
          (pointStalkAlgebra J Φ φ)).d i j =
      (Stacks.sheafModuleFiberOfCommRing Φ B).map
          ((cotangentCochainComplexOfSheafMap.{w} φ).d i j) ≫
        (projectPointStalkDegIso Φ φ j).hom := by
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  let Poly := fun n =>
    (presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))
  change i + 1 = j at hij
  by_cases hj : 0 < j
  · have hZ : IsZero ((Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ)).X j) :=
      Stacks.CommAlgCat.cotangentComplex_isZero_pos.{w, w} _ _ j hj
    exact hZ.eq_of_tgt _ _
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    have hi : i = -((n + 1 : ℕ) : ℤ) := by omega
    subst hi
    rw [projectPointStalkDegIso_neg Φ φ (n + 1), projectPointStalkDegIso_neg Φ φ n]
    let eExt1 := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f (n + 1))
    let eExt0 := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f n)
    let u1 := (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.app
      (PresheafCotangent.augmentedModule (Poly (n + 1)))
    let u0 := (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.app
      (PresheafCotangent.augmentedModule (Poly n))
    have hu1 : IsIso ((Stacks.presheafModuleFiber Φ R₀).map u1) :=
      Stacks.isIso_presheafModuleFiber_map_sheafificationAdjunction_unit Φ
        (Stacks.SheafOfModules.Tensor.ringSheaf B) _
    have hu0 : IsIso ((Stacks.presheafModuleFiber Φ R₀).map u0) :=
      Stacks.isIso_presheafModuleFiber_map_sheafificationAdjunction_unit Φ
        (Stacks.SheafOfModules.Tensor.ringSheaf B) _
    have hd_eq : (cotangentCochainComplexOfSheafMap.{w} φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
        eExt1.hom ≫
          AlgebraicTopology.AlternatingFaceMapComplex.objD
            (cotangentSimplicialModuleOfSheafMap.{w} φ) n ≫ eExt0.inv := by
      dsimp only [cotangentCochainComplexOfSheafMap]
      rw [HomologicalComplex.extend_d_eq (i := n + 1) (j := n)
          (hi := ComplexShape.embeddingDownNat_f (n + 1))
          (hj := ComplexShape.embeddingDownNat_f n),
        AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    have hu_nat : u1 ≫ (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (cotangentSimplicialModuleOfSheafMap.{w} φ) n).val =
        AlgebraicTopology.AlternatingFaceMapComplex.objD
          (presheafCotangentSimplicialModule φ.hom) n ≫ u0 := by
      simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD]
      have hval_sum : (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (cotangentSimplicialModuleOfSheafMap.{w} φ).δ i).val =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            ((cotangentSimplicialModuleOfSheafMap.{w} φ).δ i).val := by
        exact map_sum (SheafOfModules.forget (ringCatSheaf B)).mapAddHom _ Finset.univ
          |>.trans (Finset.sum_congr rfl fun i _ =>
            map_zsmul (SheafOfModules.forget (ringCatSheaf B)).mapAddHom _ _)
      rw [hval_sum, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      congr 1
      exact ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.naturality
        ((presheafCotangentSimplicialModule φ.hom).δ i)).symm
    have hstalk_d := sectionwiseStalkTermEquiv_d Φ φ n
    rw [hd_eq]
    dsimp only [projectPointStalkDegIsoNeg, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (Stacks.sheafModuleFiberOfCommRing Φ B) eExt0.inv,
      eExt0.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    congr 1
    rw [hstalk_d]
    let G := Stacks.presheafModuleFiber Φ R₀ ⋙
      ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom
    have h1 : G.map u1 ≫ G.map (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (cotangentSimplicialModuleOfSheafMap.{w} φ) n).val =
        G.map (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (presheafCotangentSimplicialModule φ.hom) n) ≫ G.map u0 := by
      rw [← G.map_comp, ← G.map_comp, hu_nat]
    have h2 : G.map (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (presheafCotangentSimplicialModule φ.hom) n) ≫
          G.map (augmentedModuleIsoSectionwiseTerm φ n).hom =
        G.map (augmentedModuleIsoSectionwiseTerm φ (n + 1)).hom ≫
          G.map ((sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))) := by
      rw [← G.map_comp, ← G.map_comp, projectSectionwiseDegreeIso_d φ n]
    exact comm_aux_iso
      ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
        (@asIso _ _ _ _ ((Stacks.presheafModuleFiber Φ R₀).map u1) hu1))
      ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
        (@asIso _ _ _ _ ((Stacks.presheafModuleFiber Φ R₀).map u0) hu0))
      (G.map (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (presheafCotangentSimplicialModule φ.hom) n))
      ((Stacks.sheafModuleFiberOfCommRing Φ B).map
        (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (cotangentSimplicialModuleOfSheafMap.{w} φ) n))
      (G.map (augmentedModuleIsoSectionwiseTerm φ (n + 1)).hom)
      (G.map (augmentedModuleIsoSectionwiseTerm φ n).hom)
      (G.map ((sectionwiseCotangentModuleComplex J φ).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))))
      (sectionwiseStalkTermEquiv Φ φ (-(n : ℤ))).toModuleIso.hom h1 h2

private theorem ext_of_germ_aux {R S : Type w} [CommRing R] [CommRing S] (ρ : R →+* S)
    {M : ModuleCat.{w} R} {ι : Type*} (d : ι → M)
    (hG : ∀ (N' : ModuleCat.{w} R) (α β : M ⟶ N'), (∀ i, α (d i) = β (d i)) → α = β)
    {P N : Type w} [AddCommGroup P] [Module S P] [AddCommGroup N] [Module S N]
    (γ : M →+ P) (hγ : ∀ (r : R) (m : M), γ (r • m) = ρ r • γ m)
    (h₁ h₂ : P →ₗ[S] N) (h : ∀ i, h₁ (γ (d i)) = h₂ (γ (d i))) (m : M) :
    h₁ (γ m) = h₂ (γ m) := by
  letI : Module R N := Module.compHom N ρ
  let mk : (P →ₗ[S] N) → (M ⟶ ModuleCat.of R N) := fun f =>
    ModuleCat.ofHom
      { toFun := fun t => f (γ t)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun r t => by
          show f (γ (r • t)) = ρ r • f (γ t)
          rw [hγ, map_smul] }
  exact ConcreteCategory.congr_hom (hG (ModuleCat.of R N) (mk h₁) (mk h₂) fun i => h i) m

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem projectPointStalk_germ_diff (Φ : J.Point.{w}) (φ : A ⟶ B) (n : ℕ) (V : C)
    (y : Φ.fiber.obj V)
    (x : ((presheafCotangentAugmentedStages φ.hom).obj
      (op (SimplexCategory.mk n))).left.right.obj (op V)) :
    sectionwiseStalkTermEquiv Φ φ (-(n : ℤ))
        (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
          (sectionwiseDifferential J φ n (op V) (stageToStandardEquiv φ (op V) n x))) =
      (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ) n).inv
        (Stacks.CommAlgCat.cotangentTermDifferential.{w, w}
          ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
          (pointStalkAlgebra J Φ φ) (op (SimplexCategory.mk n))
          ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
            (pointGermSquare J Φ φ V y)).resolution (op (SimplexCategory.mk n))
            (stageToStandardEquiv φ (op V) n x))) := by
  refine (sectionwiseStalkTermEquiv_germ Φ φ (-(n : ℤ)) V y _).trans ?_
  have hdiff := (Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
    (pointGermSquare J Φ φ V y)).complexMap_differential n (stageToStandardEquiv φ (op V) n x)
  refine Stacks.CategoryTheory.Sheaf.eq_inv_apply_of_hom_apply_eq'
    (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w}
      ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
      (pointStalkAlgebra J Φ φ) n) ?_
  refine Eq.trans ?_ hdiff
  have hAb : ∀ (z : ((Stacks.CommAlgCat.cotangentComplex.{w, w}
        (A.obj.obj (op V)) (sectionsAlgebra J φ (op V))).X (-(n : ℤ)))),
      (Stacks.CommAlgCat.cotangentComplexAbMap.{w, w, w} (pointGermSquare J Φ φ V y)).f
          (-(n : ℤ)) z =
        ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
          (pointGermSquare J Φ φ V y)).complexMap.f (-(n : ℤ))) z := fun z => rfl
  rw [hAb]
  rfl

private theorem projectPointStalk_gen (Φ : J.Point.{w}) (φ : A ⟶ B) (n : ℕ) (V : C)
    (y : Φ.fiber.obj V)
    (x : ((presheafCotangentAugmentedStages φ.hom).obj
      (op (SimplexCategory.mk n))).left.right.obj (op V)) :
    (projectPointStalkDegIso Φ φ (-(n : ℤ))).hom
        (Stacks.toPresheafModuleFiber Φ
          ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
          (cotangentComplexSheafGenerator φ n V x)) =
      (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ) n).inv
        (Stacks.CommAlgCat.cotangentTermDifferential.{w, w}
          ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
          (pointStalkAlgebra J Φ φ) (op (SimplexCategory.mk n))
          ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
            (pointGermSquare J Φ φ V y)).resolution (op (SimplexCategory.mk n))
            (stageToStandardEquiv φ (op V) n x))) := by
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  let Poly := fun n =>
    (presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))
  let eDeg := fun n => augmentedModuleIsoSectionwiseTerm φ n
  have heDegHom_gen := augmentedModuleIsoSectionwiseTerm_hom_generator φ
  let stalkTermEquiv := sectionwiseStalkTermEquiv Φ φ
  change (projectPointStalkDegIso Φ φ (-(n : ℤ))).hom _ = _
  rw [projectPointStalkDegIso_neg Φ φ n]
  dsimp only [projectPointStalkDegIsoNeg, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    cotangentComplexSheafGenerator]
  let eExt := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f n)
  let u := (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.app
    (PresheafCotangent.augmentedModule (Poly n))
  have : IsIso ((Stacks.presheafModuleFiber Φ R₀).map u) :=
    Stacks.isIso_presheafModuleFiber_map_sheafificationAdjunction_unit Φ
      (Stacks.SheafOfModules.Tensor.ringSheaf B) _
  -- Step A: `eExt.hom` cancels `eExt.inv` on `cotangentSheafGenerator φ n V x`.
  have hA : (Stacks.sheafModuleFiberOfCommRing Φ B).map eExt.hom
      (Stacks.toPresheafModuleFiber Φ
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
        (eExt.inv.val.app (op V) (cotangentSheafGenerator φ n V x))) =
      Stacks.toPresheafModuleFiber Φ
        ((cotangentSimplicialModuleOfSheafMap.{w} φ).obj (op (SimplexCategory.mk n))).val V y
        (cotangentSheafGenerator φ n V x) := by
    refine (Stacks.toPresheafModuleFiber_naturality Φ eExt.hom.val V y _).trans ?_
    congr 1
    have hcancel := congrArg (fun f => f.val.app (op V) (cotangentSheafGenerator φ n V x))
      eExt.inv_hom_id
    exact hcancel
  -- Step B: `cotangentSheafGenerator φ n V x = u.app (op V) (PresheafCotangent.generator (Poly n) (op V) x)`.
  have hB : Stacks.toPresheafModuleFiber Φ
        ((cotangentSimplicialModuleOfSheafMap.{w} φ).obj (op (SimplexCategory.mk n))).val V y
        (cotangentSheafGenerator φ n V x) =
      ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
        ((Stacks.presheafModuleFiber Φ R₀).map u))
        (Stacks.toPresheafModuleFiber Φ (PresheafCotangent.augmentedModule (Poly n)) V y
          (PresheafCotangent.generator (Poly n) (op V) x)) := by
    rw [cotangentSheafGenerator_eq φ n V x]
    exact (Stacks.toPresheafModuleFiber_naturality Φ u V y _).symm
  -- Step C: `inv (F u)` cancels `F u`, then `eDeg n` sends `generator` to `sectionwiseDifferential`,
  -- then `stalkTermEquiv` sends it to `cotangentComplexAbMap (pointGermSquare)`!
  let eU := (ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
    (@asIso _ _ _ _ ((Stacks.presheafModuleFiber Φ R₀).map u) this)
  have hcancel : ∀ z, eU.inv (eU.hom z) = z := fun z => by
    simpa using ConcreteCategory.congr_hom eU.hom_inv_id z
  change (stalkTermEquiv (-(n : ℤ)))
    (((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
      ((Stacks.presheafModuleFiber Φ R₀).map (eDeg n).hom))
      (eU.inv
        ((Stacks.sheafModuleFiberOfCommRing Φ B).map eExt.hom
          (Stacks.toPresheafModuleFiber Φ
            ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
            (eExt.inv.val.app (op V) (cotangentSheafGenerator φ n V x)))))) = _
  rw [hA, hB]
  change (stalkTermEquiv (-(n : ℤ)))
    (((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
      ((Stacks.presheafModuleFiber Φ R₀).map (eDeg n).hom))
      (eU.inv
        (eU.hom
          (Stacks.toPresheafModuleFiber Φ (PresheafCotangent.augmentedModule (Poly n)) V y
            (PresheafCotangent.generator (Poly n) (op V) x))))) = _
  erw [hcancel]
  have hC : ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
        ((Stacks.presheafModuleFiber Φ R₀).map (eDeg n).hom))
        (Stacks.toPresheafModuleFiber Φ (PresheafCotangent.augmentedModule (Poly n)) V y
          (PresheafCotangent.generator (Poly n) (op V) x)) =
      Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
        (sectionwiseDifferential J φ n (op V) (stageToStandardEquiv φ (op V) n x)) := by
    refine (Stacks.toPresheafModuleFiber_naturality Φ (eDeg n).hom V y _).trans ?_
    congr 1
    exact heDegHom_gen n (op V) x
  rw [hC]
  exact projectPointStalk_germ_diff Φ φ n V y x

private theorem projectPointStalk_ext (Φ : J.Point.{w}) (φ : A ⟶ B) (n : ℕ)
    {N : ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj B.obj)}
    (h₁ h₂ : (Stacks.sheafModuleFiberOfCommRing Φ B).obj
      ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))) ⟶ N)
    (hgen : ∀ (V : C) (y : Φ.fiber.obj V)
      (x : ((presheafCotangentAugmentedStages φ.hom).obj
        (op (SimplexCategory.mk n))).left.right.obj (op V)),
      h₁ (Stacks.toPresheafModuleFiber Φ
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
        (cotangentComplexSheafGenerator φ n V x)) =
      h₂ (Stacks.toPresheafModuleFiber Φ
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
        (cotangentComplexSheafGenerator φ n V x))) :
    h₁ = h₂ := by
  let R₀ := (Stacks.SheafOfModules.Tensor.ringSheaf B).obj
  let Poly := fun n =>
    (presheafCotangentAugmentedStages φ.hom).obj (op (SimplexCategory.mk n))
  let eDeg := fun n => augmentedModuleIsoSectionwiseTerm φ n
  have heDegHom_gen := augmentedModuleIsoSectionwiseTerm_hom_generator φ
  let stalkTermEquiv := sectionwiseStalkTermEquiv Φ φ
  let eExt := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (cotangentSimplicialModuleOfSheafMap.{w} φ)).extendXIso ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f n)
  let u := (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.app
    (PresheafCotangent.augmentedModule (Poly n))
  let hu : IsIso ((Stacks.presheafModuleFiber Φ R₀).map u) :=
    Stacks.isIso_presheafModuleFiber_map_sheafificationAdjunction_unit Φ
      (Stacks.SheafOfModules.Tensor.ringSheaf B) _
  let eMid : ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).obj
        ((Stacks.presheafModuleFiber Φ R₀).obj (sectionwiseCotangentTerm J φ (-(n : ℤ))))) ≅
      (Stacks.sheafModuleFiberOfCommRing Φ B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))) :=
    ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
      ((Stacks.presheafModuleFiber Φ R₀).mapIso (eDeg n).symm)) ≪≫
    ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).mapIso
      (@asIso _ _ _ _ ((Stacks.presheafModuleFiber Φ R₀).map u) hu)) ≪≫
    ((Stacks.sheafModuleFiberOfCommRing Φ B).mapIso eExt.symm)
  suffices hmid : eMid.hom ≫ h₁ = eMid.hom ≫ h₂ from (cancel_epi eMid.hom).mp hmid
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  obtain ⟨V, y, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := (PresheafOfModules.toPresheaf R₀).obj (sectionwiseCotangentTerm J φ (-(n : ℤ)))) m
  let ρ : sectionsAlgebra J φ (op V) →+* (Φ.presheafFiber (A := CommRingCat.{w})).obj B.obj :=
    (Φ.toPresheafFiber V y B.obj).hom
  let γ : ((sectionwiseCotangentTerm J φ (-(n : ℤ))).obj (op V)) →+
      ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).obj
        ((Stacks.presheafModuleFiber Φ R₀).obj
          (sectionwiseCotangentTerm J φ (-(n : ℤ))))) :=
    Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
  have hγ : ∀ (r : sectionsAlgebra J φ (op V))
      (t : ((sectionwiseCotangentTerm J φ (-(n : ℤ))).obj (op V))),
      γ (r • t) = ρ r • γ t := fun r t => by
    refine (Stacks.toPresheafModuleFiber_smul Φ
      (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y r t).trans ?_
    exact (congrArg (fun c : (Φ.presheafFiber (A := RingCat.{w})).obj R₀ =>
        c • Stacks.toPresheafModuleFiber Φ
          (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y t)
      (commRingSheafFiberIso_inv_toPresheafFiber J Φ B V y r).symm)
  have hgenV : ∀ p, (eMid.hom ≫ h₁) (Stacks.toPresheafModuleFiber Φ
        (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
        (sectionwiseDifferential J φ n (op V) p)) =
      (eMid.hom ≫ h₂) (Stacks.toPresheafModuleFiber Φ
        (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
        (sectionwiseDifferential J φ n (op V) p)) := fun p => by
      have heMid_diff : eMid.hom (Stacks.toPresheafModuleFiber Φ
            (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
            (sectionwiseDifferential J φ n (op V) p)) =
          Stacks.toPresheafModuleFiber Φ
            ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
            (cotangentComplexSheafGenerator φ n V ((stageToStandardEquiv φ (op V) n).symm p)) := by
        dsimp only [eMid, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ModuleCat.comp_apply,
          cotangentComplexSheafGenerator]
        have h1 : ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
              ((Stacks.presheafModuleFiber Φ R₀).map (eDeg n).inv))
              (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
                (sectionwiseDifferential J φ n (op V) p)) =
            Stacks.toPresheafModuleFiber Φ (PresheafCotangent.augmentedModule (Poly n)) V y
              (PresheafCotangent.generator (Poly n) (op V) ((stageToStandardEquiv φ (op V) n).symm p)) := by
          refine (Stacks.toPresheafModuleFiber_naturality Φ (eDeg n).inv V y _).trans ?_
          congr 1
          have hgen := heDegHom_gen n (op V) ((stageToStandardEquiv φ (op V) n).symm p)
          rw [RingEquiv.apply_symm_apply] at hgen
          rw [← hgen]
          exact ConcreteCategory.congr_hom
            (congrArg (fun f => f.app (op V)) (eDeg n).hom_inv_id) _
        have h2 : ((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
              ((Stacks.presheafModuleFiber Φ R₀).map u))
              (Stacks.toPresheafModuleFiber Φ (PresheafCotangent.augmentedModule (Poly n)) V y
                (PresheafCotangent.generator (Poly n) (op V) ((stageToStandardEquiv φ (op V) n).symm p))) =
            Stacks.toPresheafModuleFiber Φ
              ((cotangentSimplicialModuleOfSheafMap.{w} φ).obj (op (SimplexCategory.mk n))).val V y
              (cotangentSheafGenerator φ n V ((stageToStandardEquiv φ (op V) n).symm p)) := by
          refine (Stacks.toPresheafModuleFiber_naturality Φ u V y _).trans ?_
          congr 1
          exact (cotangentSheafGenerator_eq φ n V ((stageToStandardEquiv φ (op V) n).symm p)).symm
        have h3 : (Stacks.sheafModuleFiberOfCommRing Φ B).map eExt.inv
              (Stacks.toPresheafModuleFiber Φ
                ((cotangentSimplicialModuleOfSheafMap.{w} φ).obj (op (SimplexCategory.mk n))).val V y
                (cotangentSheafGenerator φ n V ((stageToStandardEquiv φ (op V) n).symm p))) =
            Stacks.toPresheafModuleFiber Φ
              ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
              (eExt.inv.val.app (op V)
                (cotangentSheafGenerator φ n V ((stageToStandardEquiv φ (op V) n).symm p))) :=
          Stacks.toPresheafModuleFiber_naturality Φ eExt.inv.val V y _
        change (Stacks.sheafModuleFiberOfCommRing Φ B).map eExt.inv
          (((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
            ((Stacks.presheafModuleFiber Φ R₀).map u))
            (((ModuleCat.restrictScalars.{w} (Stacks.commRingSheafFiberIso Φ B).inv.hom).map
              ((Stacks.presheafModuleFiber Φ R₀).map (eDeg n).inv))
              (Stacks.toPresheafModuleFiber Φ (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
                (sectionwiseDifferential J φ n (op V) p)))) = _
        rw [h1, h2, h3]
      show h₁ (eMid.hom (Stacks.toPresheafModuleFiber Φ
          (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
          (sectionwiseDifferential J φ n (op V) p))) =
        h₂ (eMid.hom (Stacks.toPresheafModuleFiber Φ
          (sectionwiseCotangentTerm J φ (-(n : ℤ))) V y
          (sectionwiseDifferential J φ n (op V) p)))
      rw [heMid_diff]
      exact hgen V y ((stageToStandardEquiv φ (op V) n).symm p)
  exact ext_of_germ_aux ρ (fun p => sectionwiseDifferential J φ n (op V) p)
    (fun N' α β h => sectionwiseCotangentModules_hom_ext J φ n (op V) α β h)
    γ hγ
    (eMid.hom ≫ h₁).hom (eMid.hom ≫ h₂).hom hgenV s

/-- The stalk at any site point `Φ` of `cotangentCochainComplexOfSheafMap φ` is canonically
isomorphic as a cochain complex of `B_Φ`-modules to `Stacks.CommAlgCat.cotangentComplex` of the
stalk ring map `A_Φ → B_Φ`, sending every generator `cotangentComplexSheafGenerator φ n V x` at
`(V, y)` to the pure differential of its image in the stalk standard resolution. -/
theorem exists_projectPointStalkCotangentComplexIso (Φ : J.Point.{w}) (φ : A ⟶ B) :
    ∃ e : ((Stacks.sheafModuleFiberOfCommRing Φ B).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap.{w} φ) ≅
      Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J Φ φ),
      (∀ (n : ℕ) (V : C) (y : Φ.fiber.obj V)
        (x : ((presheafCotangentAugmentedStages φ.hom).obj
          (op (SimplexCategory.mk n))).left.right.obj (op V)),
        e.hom.f (-(n : ℤ))
            (Stacks.toPresheafModuleFiber Φ
              ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
              (cotangentComplexSheafGenerator φ n V x)) =
          (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w}
            ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
            (pointStalkAlgebra J Φ φ) n).inv
            (Stacks.CommAlgCat.cotangentTermDifferential.{w, w}
              ((Φ.presheafFiber (A := CommRingCat.{w})).obj A.obj)
              (pointStalkAlgebra J Φ φ) (op (SimplexCategory.mk n))
              ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
                (pointGermSquare J Φ φ V y)).resolution (op (SimplexCategory.mk n))
                (stageToStandardEquiv φ (op V) n x)))) ∧
      (∀ (n : ℕ) {N : ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj B.obj)}
        (h₁ h₂ : (Stacks.sheafModuleFiberOfCommRing Φ B).obj
          ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))) ⟶ N),
        (∀ (V : C) (y : Φ.fiber.obj V)
          (x : ((presheafCotangentAugmentedStages φ.hom).obj
            (op (SimplexCategory.mk n))).left.right.obj (op V)),
          h₁ (Stacks.toPresheafModuleFiber Φ
            ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
            (cotangentComplexSheafGenerator φ n V x)) =
          h₂ (Stacks.toPresheafModuleFiber Φ
            ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(n : ℤ))).val V y
            (cotangentComplexSheafGenerator φ n V x))) →
        h₁ = h₂) := by
  exact ⟨HomologicalComplex.Hom.isoOfComponents (projectPointStalkDegIso Φ φ)
      (projectPointStalkDegIso_comm Φ φ),
    fun n V y x => projectPointStalk_gen Φ φ n V y x,
    fun n N h₁ h₂ hgen => projectPointStalk_ext Φ φ n h₁ h₂ hgen⟩

end

end HodgeAtoms.Stack
