module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_etale_geometric_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_ring_direct_image_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_chart_sections_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_map_from_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.compatible_comparison

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- The sealed choice of the ringed-topos morphism from the supplied big flat site to the
small étale site, built explicitly from the chart Kan-extension geometric morphism, the
ring comparison, and the chartwise structure map (no classical pick of a non-unique
existence witness). -/
noncomputable def bigFlatToSmallEtaleRingedTopos
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    Sheaf.RingedToposMorphism R Rfl := by
  intro X R Rfl
  let pack := bigFlatSmallEtaleGeometricMorphism F hF hStk site _hDM
  let g := pack.1
  let d := pack.2
  let r := bigFlatRingDirectImageIso F hF hStk site _hDM g d
  let hΓ := bigFlatChartSectionsIdentification F hF hStk site
  exact ⟨g, (bigFlatStructureMapFromChartDataPack F hF hStk site _hDM g d r hΓ).1⟩

set_option backward.isDefEq.respectTransparency false in
/-- The chosen ringed-topos morphism has all the characteristic properties proved in
`bigFlatToSmallEtaleRingedTopos_exists`, with a comparison of sheaves of commutative rings
which on underlying elements is the comparison of sheaves of sets. -/
theorem bigFlatToSmallEtaleRingedTopos_spec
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
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site _hDM
    ∃ (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (r : Sheaf.ringedDirectImage v.geometric ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op),
      let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
        R Rfl v.structureMap
      let η := (sheafificationAdjunction J CommRingCat.{1}).unit.app (structurePresheaf X)
      ((∀ (A : SchemeChartEtaleObjectData X),
        ∃ hΓ : Rfl.obj.obj (op (q.obj A)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
          ∀ s : globalFunctions A.object.V.obj,
            (eqToHom hΓ)
              ((r.hom.app Rfl).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
            ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
              (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) ∧
        ∀ (T : Sheaf K CommRingCat.{1}) (A : InducedCategory (AlgebraicSpaceEtaleObject X)
            (fun A : SchemeChartEtaleObjectData X => A.object))
          (x : ((Sheaf.ringedDirectImage v.geometric).obj T).obj.obj (op (p.obj A))),
          ((r.hom.app T).app (op A)).hom x =
            (d.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)).app (op A) x) ∧
      ∀ (A : SchemeChartEtaleObjectData X),
        let U := p.obj A
        let V := q.obj A
        let chartMap := geometricChartComparison p q v.geometric d A
        IsIso chartMap ∧ Nonempty (ChartSliceData R Rfl v U V chartMap) := by
  intro X J R Rfl K p q v
  let pack := bigFlatSmallEtaleGeometricMorphism F hF hStk site _hDM
  let g := pack.1
  let d₀ := pack.2
  let r := bigFlatRingDirectImageIso F hF hStk site _hDM g d₀
  let hΓAll := bigFlatChartSectionsIdentification F hF hStk site
  let smPack := bigFlatStructureMapFromChartDataPack F hF hStk site _hDM g d₀ r hΓAll
  -- Adjust the comparison of sheaves of sets to the comparison of sheaves of rings.
  obtain ⟨d, hd⟩ := exists_compatible_setComparison g p q d₀ r
  -- The sealed choice unfolds in this file to the same pack witnesses.
  have hv : v = ⟨g, smPack.1⟩ := by
    dsimp [v, bigFlatToSmallEtaleRingedTopos]
  rw [hv]
  refine ⟨d, r, ⟨?_, hd⟩, fun A => ?_⟩
  · intro A
    exact ⟨hΓAll A, smPack.2 A⟩
  · intro U V chartMap
    have hiso : IsIso chartMap := geometricChartComparison_isIso p q g d A
    exact ⟨hiso, chartSliceData_nonempty R Rfl ⟨g, smPack.1⟩ U V chartMap⟩

end HodgeAtoms.Stack
