module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projection_summand
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_group_algebra_coproduct
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_unit_family_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.adjoint_coefficients
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_cofan
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_monomial_coefficient
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.SheafTensorColimits
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

open scoped Classical in
/-- Taking cohomology carries a derived coefficient to the module coefficient, for any morphism
whose projection formula matches a family of functions. -/
theorem ProjectionFormulaMatches.homology_coefficient {U M : StackInGroupoids.{u}} {r : ℕ}
    {p : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hM hU pf m)
    {pf' : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)} (hpf : pf = pf')
    (K : DerivedCategory.{u + 1} (DifferentialStackModules M)) (n : ℤ)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (q : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj
      ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K) ⟶ K)
    (hcof : Nonempty (IsColimit (Cofan.mk _
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _
          (derivedUnitAction (Z := U) (m i.down) ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K))))))
    (hq : ∀ i, (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _
        (derivedUnitAction (Z := U) (m i) ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K)) ≫ q =
      if i = χ then 𝟙 K else 0)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (DifferentialStackModules M) n).obj K))
    (c : DerivedCategory.homologyFunctor (DifferentialStackModules M) n ⋙ dmModulePullback p hM hU ≅
      (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)) ⋙ DerivedCategory.homologyFunctor (DifferentialStackModules U) n)
    (β : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K ⟶ (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K) :
    (DerivedCategory.homologyFunctor (DifferentialStackModules M) n).map
        ((Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _ β ≫ q) =
      dmModuleWeightProjectorOfProjFormula r p hM hU pf'
        ((DerivedCategory.homologyFunctor (DifferentialStackModules M) n).obj K) hH
        (c.hom.app K ≫ (DerivedCategory.homologyFunctor (DifferentialStackModules U) n).map β ≫
          c.inv.app K) χ := by
  subst hpf
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  have : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q (C := DifferentialStackModules M)) :=
    Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (DifferentialStackModules M) I
  have : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.homologyFunctor (DifferentialStackModules M) n) :=
    Stacks.CategoryTheory.Limits.preservesColimitsOfShape_of_comp_localization
      DerivedCategory.Q _ (HomologicalComplex.homologyFunctor (DifferentialStackModules M)
        (ComplexShape.up ℤ) n) (𝟭 _) (DerivedCategory.homologyFunctorFactors _ n ≪≫
          (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).rightUnitor.symm)
  rw [dmModuleWeightProjectorOfProjFormula_eq_coefficient]
  refine adjoint_coefficient_transfer (I := I) (ULift.up χ) _ (dmModulePullbackAdj p hM hU)
    _ _ c K _ hcof.some _ _ ?_ ?_ β
  · rintro ⟨i⟩
    refine (hq i).trans ?_
    by_cases hi : i = χ
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (congrArg ULift.down h))]
  · rintro ⟨i⟩
    refine (congrArg (fun f => (dmModulePullbackAdj p hM hU).homEquiv _ _ f ≫ _) ?_).trans
      ((h.coefficient _ hH i χ).trans ?_)
    · rw [homologyFunctor_map_derivedUnitAction (Z := U) (m i) _ n,
        unit_action_naturality
          (X := (DerivedCategory.homologyFunctor (DifferentialStackModules U) n).obj
            ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
              (structureSheafCommRing U.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism p hM hU)).obj K))
          (Y := (dmModulePullback p hM hU).obj
            ((DerivedCategory.homologyFunctor (DifferentialStackModules M) n).obj K))
          (m i) (c.inv.app K), ← Category.assoc,
        show c.hom.app K ≫ c.inv.app K = 𝟙 _ from (c.app K).hom_inv_id]
      exact Category.id_comp _
    · by_cases hi : i = χ
      · subst i
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hi, ite_eq_right (fun h => hi (congrArg ULift.down h))]

/-- Taking cohomology carries a derived coefficient to the module coefficient
of the endomorphism transported along the pullback comparison. -/
theorem homology_splitTorus_coefficient {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (hK : IsDmSmallQcoh hY K) (n : ℤ) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    let Y := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Y.X) n
    let G := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
    let L := dmModulePullback p hY hP
    ∀ (hH : SheafOfModules.isQuasicoherent (ringCatSheaf RX) (H.obj K))
      (c : H ⋙ L ≅ Ld ⋙ G) (β : Ld.obj K ⟶ Ld.obj K)
      (f : L.obj (H.obj K) ⟶ L.obj (H.obj K)), f = c.hom.app K ≫ G.map β ≫ c.inv.app K →
      H.map (da.homEquiv K (Ld.obj K) β ≫
        (splitTorusDerivedProjectionIso r Y hY K hK).hom ≫
        (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
            (groupAlgebraCoordProj Y.X r χ) ≫
          (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X).inv)) ≫ (ρ_ K).hom) =
      dmModuleWeightProjectorOfProjFormula r p hY hP (splitTorusProjectionFormula r Y hY)
        (H.obj K) hH f χ := by
  classical
  refine fun hH c β f hf => ?_
  subst hf
  exact (splitTorusStackProjectionFormula_matches r (StackOver.ofSlice Y.val Y.property.1 Y.property.2)
    hY).homology_coefficient (splitTorusStackProjectionFormula_eq r _ hY) K n χ _
      (derivedMonomialCofan r Y hY K hK)
      (fun i => derivedMonomial_coefficient r _ hY K hK i χ) hH c β

end HodgeAtoms
