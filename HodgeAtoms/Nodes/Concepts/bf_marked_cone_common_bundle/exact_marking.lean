module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.direct_epi
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_kernel
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.affine_lift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The canonical direct image from the big flat to the small étale site of a
Deligne–Mumford slice preserves short exact sequences whose kernel admits an
additive marking by the lifted sections of a finite locally free bundle on
an equivalent stack of points. -/
theorem shortExact_of_marked_kernel
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism
      (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    [GrothendieckTopology.HasSheafCompose
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      AddCommGrpCat.{1}]
    [(Sheaf.moduleDirectImage v).PreservesZeroMorphisms]
    (Z : ShortComplex (SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})))
    (hZ : Z.ShortExact) {X : StackInGroupoids.{0}}
    (g : X.toSchPseudofunctor ⟶ sliceExtension F)
    (hg : (Pseudofunctor.CoGrothendieck.map g).IsEquivalence)
    (E : StackFiniteLocallyFreeModule X)
    (c : E.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
      (Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
        (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙ Z.X₁.val.presheaf) :
    (Z.map (Sheaf.moduleDirectImage v)).ShortExact := by
  have : (Sheaf.moduleDirectImage v).IsRightAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction _ _ v).isRightAdjoint
  have : (Sheaf.moduleDirectImage v).Additive :=
    Functor.additive_of_preserves_binary_products _
  suffices Epi ((Sheaf.moduleDirectImage v).map Z.g) from
    hZ.map_of_epi (Sheaf.moduleDirectImage v)
  apply moduleDirectImage_epi_of_affine F hF hStk site hDM v hv
  intro A
  let b := Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
    (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
  let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  have : b.IsEquivalence := pointsToBigFlat_isEquivalence F g hg
  have : b.IsDenseSubsite ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) K := pointsToBigFlat_isDenseSubsite F hF site g hg
  let Y := (schemeChartToBigFlat F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
    A.toSchemeChartEtaleObjectData
  let x := b.objPreimage Y
  let i : b.obj x ≅ Y := b.objObjPreimageIso Y
  let j : b ⋙ AsSmall.down ⋙ totalProj F ≅
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor :=
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map g)
      (sliceExtensionTotalComparisonProjection F)
  obtain ⟨h, -⟩ := schemeChartToBigFlat_base_map F
  let a : x.base ≅ Spec A.A := (j.app x).symm ≪≫
    (AsSmall.down ⋙ totalProj F).mapIso i ≪≫
      eqToIso (h A.toSchemeChartEtaleObjectData) ≪≫ A.specIso
  have : IsAffine x.base := (IsAffine.iff_of_isIso a.hom).mpr inferInstance
  let P := SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})
  have hs := hZ.map_of_exact P
  obtain ⟨e, he, ⟨α⟩⟩ := exists_qc_kernel_comparison_of_marking K b (P.obj Z.X₁) E c x
  have sur := affine_sections_surjective_of_qc_kernel hs (b.obj x) e he (E.pullback x).obj α
  change Function.Surjective ((P.map Z.g).hom.app (op Y))
  intro y
  obtain ⟨z, hz⟩ := sur ((P.obj Z.X₃).obj.map i.hom.op y)
  refine ⟨(P.obj Z.X₂).obj.map i.inv.op z, ?_⟩
  rw [NatTrans.naturality_apply (P.map Z.g).hom i.inv.op z,
    show (P.map Z.g).hom.app (op (b.obj x)) z = (P.obj Z.X₃).obj.map i.hom.op y from hz,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, i.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

end HodgeAtoms.Stack
