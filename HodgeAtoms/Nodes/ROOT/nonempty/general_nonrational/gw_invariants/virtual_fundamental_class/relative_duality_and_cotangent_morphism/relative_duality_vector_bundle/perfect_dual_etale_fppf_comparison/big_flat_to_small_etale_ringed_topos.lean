module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_etale_geometric_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_etale_structure_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

open CategoryTheory.Limits
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism from the big fppf ringed topos to the small étale ringed
topos, characterized on scheme charts by restriction and by evaluation of
the structure map at the identity section of the stored chart. -/
@[blueprint "big_flat_to_small_etale_ringed_topos"]
theorem bigFlatToSmallEtaleRingedTopos_exists
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∃ (v : Sheaf.RingedToposMorphism R Rfl)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (r : Sheaf.ringedDirectImage v.geometric ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op),
      let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
        R Rfl v.structureMap
      let η := (sheafificationAdjunction J CommRingCat.{1}).unit.app (structurePresheaf X)
      (∀ (A : SchemeChartEtaleObjectData X),
        ∃ hΓ : Rfl.obj.obj (op (q.obj A)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
          ∀ s : globalFunctions A.object.V.obj,
            (eqToHom hΓ)
              ((r.hom.app Rfl).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
            ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
              (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) ∧
      ∀ (A : SchemeChartEtaleObjectData X),
        let U := p.obj A
        let V := q.obj A
        let chartMap := geometricChartComparison p q v.geometric d A
        IsIso chartMap ∧ Nonempty (ChartSliceData R Rfl v U V chartMap) := by
  intro X J R Rfl K p q
  obtain ⟨g, ⟨d⟩⟩ := bigFlatSmallEtaleGeometricMorphism_exists F hF hStk site _hDM
  obtain ⟨sm, r, hr⟩ := bigFlatSmallEtaleStructureMap_exists F hF hStk site _hDM g d
  let v : Sheaf.RingedToposMorphism R Rfl := ⟨g, sm⟩
  refine ⟨v, d, r, hr, fun A => ?_⟩
  intro U V chartMap
  have hiso : IsIso chartMap := geometricChartComparison_isIso p q g d A
  exact ⟨hiso, chartSliceData_nonempty R Rfl v U V chartMap⟩

end HodgeAtoms.Stack
