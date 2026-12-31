module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.global_coproduct_epimorphism
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The section-pair comparison is natural in the target chart. The induced
étale structure map evaluates a function at a section pair by
pulling the function back along its space component. -/
theorem sectionPairRingEvaluation {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    (∀ {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ V'),
      (sectionPairFunctor g hX hX').map k ≫ sectionPairsToEtaleInverseImage hX hX' g V' =
        sectionPairsToEtaleInverseImage hX hX' g V ≫
          (inducedEtaleRingedToposMorphism g hX hX').geometric.L.map
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map k))) ∧
    (∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (q : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
      (s : globalFunctions V.V.obj),
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hX hX').geometric
        (inducedEtaleRingedToposMorphism g hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W) q)
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
      (toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor)).app (op W) (globalFunctionsMap q.1.hom s)) := by
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let E := AlgebraicSpaceEtaleObject X.toSchPseudofunctor
  let P := sectionPairFunctor g hX hX'
  let η := inducedEtaleRingedToposMorphism g hX hX'
  let G := (sheafCompose K (forget CommRingCat.{u + 1})).obj
    (structureSheafCommRing X'.toSchPseudofunctor)
  have : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  have : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  have : HasBinaryProducts E := etaleSite_hasBinaryProducts X hX
  have : HasPullbacks E := etaleSite_hasPullbacks X.toSchPseudofunctor
  have : PreservesLimitsOfShape (Discrete WalkingPair) P :=
    sectionPairFunctor_preservesBinaryProducts g hX hX'
  have : PreservesLimitsOfShape WalkingCospan P := sectionPairFunctor_preservesPullbacks g hX hX'
  have : Epi (Sigma.desc fun c : E => terminal.from (P.obj c)) :=
    sectionPair_globalCoproductEpi g hX hX'
  have hsieve : ∀ (c : E) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : E, {a : d ⟶ c // S.arrows a}) => P.map i.2.1) := by
    intro c S hS
    have hcov := sectionPair_coveringSieve_epi g hX hX' c S hS
    let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      Sigma.ι (fun j : Σ d : E, {a : d ⟶ c // S.arrows a} => P.obj j.1)
        ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
    apply epi_of_epi_fac (f := reindex) (h := Sigma.desc
      (fun i : (S.arrows.uncurry : Type _) => P.map i.1.2))
    apply Sigma.hom_ext
    intro i
    simp [reindex]
  have hspi (V : E) : sectionPairsToEtaleInverseImage hX hX' g V =
      (inverse_image_sheafified_representable J K P hsieve V).inv := by
    rw [inverse_image_sheafified_representable_inv, sectionPairsToEtaleInverseImage_eq]
    rfl
  constructor
  · intro V V' k
    rw [hspi V', hspi V]
    apply (Iso.comp_inv_eq (inverse_image_sheafified_representable J K P hsieve V')).mpr
    rw [Category.assoc]
    exact ((f_u_representable_eval J K P hsieve).1 k).symm
  intro V W q s
  let spi := sectionPairsToEtaleInverseImage hX hX' g V
  let β := (RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing X'.toSchPseudofunctor) η.structureMap
  have hβ : β = structureSheafRingMap g hX hX' := Equiv.apply_symm_apply _ _
  have hvalue : ((sheafCompose J (forget CommRingCat.{u + 1})).map β).hom.app (op V)
      ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
      (show (η.geometric.R.obj G).obj.obj (op V) from sectionwiseValue g hX hX' V s) := by
    change β.hom.app (op V) _ = _
    rw [hβ]
    exact structureSheafRingMap_toSheafify_app g hX hX' V s
  let τ := (η.geometric.adj.homEquiv _ _).symm
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (show (η.geometric.R.obj G).obj.obj (op V) from
        sectionwiseValue g hX hX' V s)))
  have hstep : spi ≫ τ = sectionwiseValue g hX hX' V s := by
    dsimp only [spi]
    rw [hspi V]
    exact (f_u_representable_eval J K P hsieve).2 G V (sectionwiseValue g hX hX' V s)
  have happ := congrArg (fun (m : P.obj V ⟶ G) => m.hom.app (op W) q) hstep
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at happ
  rw [← pulledBackRingSections_eval, pulledBackRingSections_eval_map_public]
  change ((η.geometric.adj.homEquiv _ _).symm
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (((sheafCompose J (forget CommRingCat.{u + 1})).map β).hom.app (op V)
        ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s))))).hom.app
          (op W) (spi.hom.app (op W) q) = _
  rw [hvalue]
  exact happ.trans (sectionwiseValue_hom_app_apply g hX hX' V s (op W) q)

end HodgeAtoms.Stack
