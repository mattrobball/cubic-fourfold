module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable (X : Scheme.{u})
  (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))

/-- Restriction in the direct image is restriction along the identity chart. -/
theorem etaleZariskiDirectImage_map {U V : (AsSmall.{u+1} X.Opens)ᵒᵖ} (i : U ⟶ V) :
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    ∀ t : M.val.obj (op (G.obj (AsSmall.equiv.inverse.obj U.unop))),
      ((moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj M).val.map i t =
        M.val.map (G.map (AsSmall.equiv.inverse.map i.unop)).op t := by
  intro chart G t
  have h := congrArg (fun F => (F.obj M).obj)
    (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism X))
  exact NatTrans.naturality_apply (eqToHom h) i t

/-- Direct-image addition evaluated on the identity chart. -/
theorem etaleZariskiDirectImage_add (U : (AsSmall.{u+1} X.Opens)ᵒᵖ) :
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    ∀ x y : M.val.obj (op (G.obj (AsSmall.equiv.inverse.obj U.unop))),
      (@Add.add (((moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj M).val.obj U) _ x y) = x + y := by
  intro chart G x y
  let φ := etaleZariskiRingedToposMorphism X
  let : PreservesLimitsOfSize.{0,0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts φ.geometric.R := inferInstance
  let hF := @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _ φ.geometric.R inferInstance
  let S := structureSheafCommRing (schemeStack X).toSchPseudofunctor
  let T := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M
  have hμ : (Functor.LaxMonoidal.μ φ.geometric.R T T).hom.app U (x, y) = (x, y) := by
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst φ.geometric.R T T)) U) (x, y)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd φ.geometric.R T T)) U) (x, y)
    exact Prod.ext h₁ h₂
  exact (moduleDirectImage_add_app φ M U inferInstance x y).trans
    (congrArg (fun p => (φ.geometric.R.map
      (moduleSheafAdditiveObject S M).toAddMonObj.add).hom.app U p) hμ)

/-- Scalar action in the direct image is via the sheafification of the function on the open. -/
theorem etaleZariskiDirectImage_smul (U : (AsSmall.{u+1} X.Opens)ᵒᵖ)
    (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj.obj U) :
    let Y := (schemeStack X).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
    let V := AsSmall.equiv.inverse.obj U.unop
    ∀ t : M.val.obj (op (G.obj V)),
      @SMul.smul ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj.obj U)
        (((moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj M).val.obj U) _ r t =
      @SMul.smul ((ringCatSheaf (structureSheafCommRing Y)).obj.obj (op (G.obj V)))
        (M.val.obj (op (G.obj V))) _
        ((toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj V))
          ((representedGlobalSectionsEvaluation V.toScheme).symm
            (X.restrictFunctorΓ.inv.app (op V) r.down))) t := by
  intro Y chart G V t
  let φ := etaleZariskiRingedToposMorphism X
  let : PreservesLimitsOfSize.{0,0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts φ.geometric.R := inferInstance
  let hF := @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _ φ.geometric.R inferInstance
  let S := structureSheafCommRing Y
  let T := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M
  let SR := (sheafCompose (etaleTopology Y) (forget CommRingCat.{u+1})).obj S
  let s := (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj V))
    ((representedGlobalSectionsEvaluation V.toScheme).symm (X.restrictFunctorΓ.inv.app (op V) r.down))
  have hμ : (Functor.LaxMonoidal.μ φ.geometric.R SR T).hom.app U (s, t) = (s, t) := by
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst φ.geometric.R SR T)) U) (s, t)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd φ.geometric.R SR T)) U) (s, t)
    exact Prod.ext h₁ h₂
  refine (moduleDirectImage_smul_app φ M U r t).trans ?_
  let A := (zariskiLiftedCommRingSheaf.{u,u+1} X).1
  have hring : (RingCat.Hom.hom (((sheafCompose _ (forget₂ CommRingCat RingCat.{u+1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv A S
        φ.structureMap)).hom.app U) r) = s :=
    etaleZariskiStructureMapOnOpens X V r.down
  rw [hring]
  exact (moduleDirectImageOverDirectImageRing_smul_app φ M U s t).trans
    (congrArg (fun p => (φ.geometric.R.map (moduleSheafScalarAction S M)).hom.app U p) hμ)

end HodgeAtoms.SchemeEtaleZariski
