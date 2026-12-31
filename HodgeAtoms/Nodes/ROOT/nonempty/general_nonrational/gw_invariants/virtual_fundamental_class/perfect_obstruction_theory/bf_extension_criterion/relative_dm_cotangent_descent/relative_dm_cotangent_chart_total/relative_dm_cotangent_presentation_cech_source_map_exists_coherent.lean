module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_source_map_exists_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_repr_etale_canonical
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The source Čech level admits an étale map to the product with the target Čech level,
whose first projection is the source Čech augmentation and whose second projection is
the level map, with the two projection identifications coherent with the fixed
canonical geometric 2-cell between the two composites into `S` (the Čech square
augmentation cell induced by `A.chartComm`, fixed before `r` is chosen). -/
@[blueprint "relative_dm_cotangent_presentation_cech_source_map_exists_coherent"]
theorem relativeDmCotangentPresentation_cechSourceMap_exists_coherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let geom := relativeCechSquareSourceAugmentationCell hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n
    ∃ r : (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
      (twoFibreProductStack f π).toSchPseudofunctor,
      ∃ (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π ≅
          relativeCechSourceAugmentation hX idX hIdX A.source n)
        (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅
          HodgeAtoms.Stack.ofPresheafHom (d.app n).hom),
        IsRepresentableWith (HoldsViaSome @Etale) r ∧
        Bicategory.whiskerRightIso ex f ≪≫ geom.symm =
          Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) f ≪≫
            Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} f π) ≪≫
              (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π)
                π).symm ≪≫
                Bicategory.whiskerRightIso es π := by
  intro idX idS hIdX hIdS cellF d π geom
  let augX := relativeCechSourceAugmentation hX idX hIdX A.source n
  let dn := HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
  let e : augX ≫ f ≅ dn ≫ π := geom.symm
  let r := twoFibreProductLift.{u, u + 1} f π augX dn e
  let ex := twoFibreProductLift_fstIso.{u, u + 1} f π augX dn e
  let es := twoFibreProductLift_sndIso.{u, u + 1} f π augX dn e
  have hcell := twoFibreProductLift_comm.{u, u + 1} f π augX dn e
  exact ⟨r, ex, es,
    relativeDmCotangentPresentation_cechSourceMap_reprEtale hX hS A n r ex es hcell,
    Iso.ext hcell⟩

end HodgeAtoms.Stack
