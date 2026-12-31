module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A canonical ringed-topos morphism has one direct-image comparison on scheme charts whose
associated chart comparisons are all isomorphisms and carry chart-slice packages. -/
theorem isCanonicalBigFlatToSmallEtaleRingedTopos_chartComparison
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism
      (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v) :
    let X := sliceExtension F
    let J := etaleTopology X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∃ d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op,
      ∀ (A : SchemeChartEtaleObjectData X),
        IsIso (geometricChartComparison p q v.geometric d A) ∧
          Nonempty (ChartSliceData (structureSheafCommRing X) Rfl v (p.obj A) (q.obj A)
            (geometricChartComparison p q v.geometric d A)) := by
  obtain ⟨d, r, -, h⟩ := hv
  exact ⟨d, h⟩

end HodgeAtoms.Stack
