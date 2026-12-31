module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import StacksFrontier.CategoryTheory.Functor.NatIsoMonoEpi
import Mathlib.CategoryTheory.Types.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- For the canonical big flat to small étale comparison on a Deligne–Mumford
slice, a map of modules surjective on sections at the big flat images of all
affine étale charts has epimorphic module direct image. -/
theorem moduleDirectImage_epi_of_affine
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
    {M N : SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})}
    (f : M ⟶ N)
    (hf : ∀ A : AffineEtaleChart (StackOver.ofSlice F hF hStk).X,
      Function.Surjective (f.val.app (op ((schemeChartToBigFlat F ⋙
        (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj A.toSchemeChartEtaleObjectData)))) :
    Epi ((Sheaf.moduleDirectImage v).map f) := by
  obtain ⟨d, -⟩ := isCanonicalBigFlatToSmallEtaleRingedTopos_chartComparison F hF hStk site hDM v hv
  let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  let forgetM := SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1}) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{1})
  apply epi_of_forall_affineEtaleChart hDM
  intro A
  let ev := sheafToPresheaf (etaleTopology (sliceExtension F)) (Type 1) ⋙
    (evaluation _ _).obj (op A.object)
  let e₁ := Functor.isoWhiskerRight (eqToIso (Sheaf.moduleDirectImage_comp_underlying v)) ev
  let e₂ := Functor.isoWhiskerLeft forgetM
    (Functor.isoWhiskerRight d ((evaluation _ _).obj (op A.toSchemeChartEtaleObjectData)))
  exact (CategoryTheory.epi_iff_surjective _).mp
    ((Stacks.CategoryTheory.NatIso.epi_map_iff e₁ f).mpr
      ((Stacks.CategoryTheory.NatIso.epi_map_iff e₂ f).mpr
        ((CategoryTheory.epi_iff_surjective _).mpr (hf A))))

end HodgeAtoms.Stack
